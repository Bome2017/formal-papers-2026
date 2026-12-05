module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Parity of parts and
   excludant statistics in partitions", arXiv:2603.13915v1, https://arxiv.org/abs/2603.13915.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13915.AsymptoticsHelpers

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Formulas for Parity-Restricted Excludant Statistics

Formalizes Theorems `\label{asymp2}` and `\label{asymp}` of `arXiv:2603.13915v1` using the
finite-sum and uniform combinatorial tail-sandwich method from `AsymptoticsHelpers.lean`:

## Main declarations

- `pOd_asymp`: $p_{od}(n) \sim \frac{e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$.
- `sigmaOdMoex_asymp` (Theorem `\label{asymp}`):
  $\sigma_{od}\mathrm{moex}(n) \sim \frac{3 e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$.
- `aEvenOd_asymp` (Theorem `\label{asymp2}`, repaired Part 2):
  $a^e_{od}(n) \sim \frac{\pi e^{\pi \sqrt{n/2}}}{4 n^{3/2}}$.
- `aEvenOd_stated_asymp_false`: disproof of the stated asymptotic
  $a^e_{od}(n) \sim \frac{e^{(\pi/2)\sqrt{n}}}{\sqrt{2}\,n}$.
- `aOddOd_asymp` (Theorem `\label{asymp2}`, Part 1):
  $a^o_{od}(n) \sim \frac{e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$.

All proofs use standard Lean axioms.
-/

public section

open Filter Finset Multiset Complex
open scoped Topology Asymptotics

namespace Papers.arxiv_2603_13915

/-! ### 1. Asymptotic of $p_{od}(n)$ and Theorem `\label{asymp}` ($\sigma_{od}\mathrm{moex}(n)$) -/

/-- Asymptotic formula for $p_{od}(n)$:
$p_{od}(n) \sim \frac{e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$ as $n \to \infty$. -/
theorem pOd_asymp :
    (fun n : ℕ ↦ (pOd n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ)) := by
  have h := pOdFrom_asymp 0
  refine (EventuallyEq.isEquivalent ?_).trans (h.trans (EventuallyEq.isEquivalent ?_))
  · filter_upwards with n; simp
  · filter_upwards with n; simp

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hj] using h1.add h2

private lemma sum_Icc_inv_two_pow (K : ℕ) :
    ∑ j ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    simp only [div_pow, one_pow, pow_succ]
    have hne : (2 : ℝ) ^ K ≠ 0 := pow_ne_zero K two_ne_zero
    field_simp [hne]; ring

private lemma sum_Icc_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {K n : ℕ} (hKn : K ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, f j =
      (∑ j ∈ Finset.Icc 1 K, f j) + ∑ j ∈ Finset.Icc (K + 1) n, f j := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) n) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    rw [Finset.mem_Icc] at h1 h2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- **Theorem `\label{asymp}`**:
$\sigma_{od}\mathrm{moex}(n) \sim \frac{3 e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$ as $n \to \infty$. -/
theorem sigmaOdMoex_asymp :
    (fun n : ℕ ↦ (sigmaOdMoex n : ℝ)) ~[atTop]
      fun n : ℕ ↦
        3 * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ)) := by
  let M : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ))
  have hM : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos (Real.exp_pos _) (by positivity)
  have hpOd_lim : Tendsto (fun n ↦ (pOd n : ℝ) / M n) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one
      (by filter_upwards [hM] with n hMn; exact hMn.ne')).mp pOd_asymp
    exact h
  have hterm_lim (j : ℕ) :
      Tendsto (fun n ↦ (pOdFrom (n - j ^ 2) (2 * j) : ℝ) / M n) atTop (𝓝 (1 / (2 : ℝ) ^ j)) := by
    have h1 : (fun n : ℕ ↦ (pOdFrom (n - j ^ 2) (2 * j) : ℝ)) ~[atTop]
        (fun n : ℕ ↦ (1 / (2 : ℝ) ^ j) * M (n - j ^ 2)) :=
      (pOdFrom_asymp j).comp_tendsto (tendsto_sub_atTop_nat (j ^ 2))
    have h2 : (fun n : ℕ ↦ (1 / (2 : ℝ) ^ j) * M (n - j ^ 2)) ~[atTop]
        (fun n : ℕ ↦ (1 / (2 : ℝ) ^ j) * M n) :=
      (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (1 / (2 : ℝ) ^ j))).mul
        (isEquivalent_model1_sub (j ^ 2))
    have h3 := h1.trans h2
    have h4 := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [hM] with n hMn; exact (mul_pos (by positivity) hMn).ne')).mp h3
    have h5 := h4.mul_const (1 / (2 : ℝ) ^ j)
    rw [one_mul] at h5
    refine h5.congr' ?_
    filter_upwards [hM] with n hMn
    dsimp only [Pi.div_apply]
    have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
    field_simp [hMn.ne', h2j]
  have hmain : (fun n : ℕ ↦ (sigmaOdMoex n : ℝ)) ~[atTop] (fun n ↦ 3 * M n) := by
    refine isEquivalent_of_sandwich (L := 3) (by norm_num) hM fun ε hε ↦ ?_
    have ht1 : Tendsto (fun K : ℕ ↦ 2 * (1 / 2 : ℝ) ^ K) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa using h.const_mul 2
    have ht2 : Tendsto (fun K : ℕ ↦ (32 / 3 : ℝ) * (3 / 4 : ℝ) ^ (K + 1)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
      simpa using (h.comp (tendsto_add_atTop_nat 1)).const_mul (32 / 3 : ℝ)
    obtain ⟨K, hK1, hK2⟩ := ((ht1.eventually (Iio_mem_nhds hε)).and
      (ht2.eventually (Iio_mem_nhds hε))).exists
    set C : ℝ := (32 / 3 : ℝ) * (3 / 4 : ℝ) ^ (K + 1)
    let lo : ℕ → ℝ := fun n ↦
      (pOd n : ℝ) + 2 * ∑ j ∈ Finset.Icc 1 K, (pOdFrom (n - j ^ 2) (2 * j) : ℝ)
    let hi : ℕ → ℝ := fun n ↦ lo n + C * (pOd n : ℝ)
    have hlo_lim : Tendsto (fun n ↦ lo n / M n) atTop (𝓝 (3 - 2 * (1 / 2 : ℝ) ^ K)) := by
      have hsum_lim : Tendsto (fun n ↦
          ∑ j ∈ Finset.Icc 1 K, ((pOdFrom (n - j ^ 2) (2 * j) : ℝ) / M n))
          atTop (𝓝 (∑ j ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ j))) :=
        tendsto_sum_finset _ fun j _ ↦ hterm_lim j
      have h := hpOd_lim.add (hsum_lim.const_mul 2)
      rw [sum_Icc_inv_two_pow,
        show 1 + 2 * (1 - (1 / 2 : ℝ) ^ K) = 3 - 2 * (1 / 2 : ℝ) ^ K by ring] at h
      refine h.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [lo]; rw [add_div, mul_div_assoc, Finset.sum_div]
    refine ⟨3 - 2 * (1 / 2 : ℝ) ^ K, 3 - 2 * (1 / 2 : ℝ) ^ K + C, lo, hi,
      by linarith, by linarith [show 0 ≤ (1 / 2 : ℝ) ^ K by positivity], ?_, hlo_lim, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop (max K (K ^ 2))] with n hn
      have hKn : K ≤ n := (le_max_left _ _).trans hn
      have hK2n : K ^ 2 ≤ n := (le_max_right _ _).trans hn
      have hsig : (sigmaOdMoex n : ℝ) =
          (pOd n : ℝ) + 2 * ∑ j ∈ Finset.Icc 1 n, (countMoexGt n (2 * j - 1) : ℝ) := by
        exact_mod_cast sigmaOdMoex_eq_sum_countMoexGt n
      rw [hsig, sum_Icc_split _ hKn]
      have hhead : ∑ j ∈ Finset.Icc 1 K, (countMoexGt n (2 * j - 1) : ℝ) =
          ∑ j ∈ Finset.Icc 1 K, (pOdFrom (n - j ^ 2) (2 * j) : ℝ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj2 : j ^ 2 ≤ n := (Nat.pow_le_pow_left hj.2 2).trans hK2n
        rw [countMoexGt_two_mul_sub_one n j hj.1, ite_eq_left hj2, pOdFrom_two_mul_sub_one_eq]
      rw [hhead, mul_add, ← add_assoc]
      have htail0 : 0 ≤ 2 * ∑ j ∈ Finset.Icc (K + 1) n, (countMoexGt n (2 * j - 1) : ℝ) :=
        mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have htail_le : 2 * ∑ j ∈ Finset.Icc (K + 1) n, (countMoexGt n (2 * j - 1) : ℝ) ≤
          C * (pOd n : ℝ) := by
        have hpt : ∀ j ∈ Finset.Icc (K + 1) n,
            (countMoexGt n (2 * j - 1) : ℝ) ≤ (1 / 2 : ℝ) ^ (j / 2) * (pOd n : ℝ) := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          rw [countMoexGt_two_mul_sub_one n j (by omega)]
          split_ifs with hjn
          · rw [pOdFrom_two_mul_sub_one_eq]
            have hb : (2 ^ (j / 2) * pOdFrom (n - j ^ 2) (2 * j) : ℝ) ≤ (pOd n : ℝ) := by
              have hnat := pow_two_mul_pOdFrom_le (n - j ^ 2) j
              rw [Nat.sub_add_cancel hjn] at hnat
              exact_mod_cast hnat
            rw [one_div, inv_pow]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j / 2) := by positivity
            rw [inv_mul_eq_div, le_div_iff₀' h2pos]
            exact hb
          · simp only [Nat.cast_zero]; positivity
        calc 2 * ∑ j ∈ Finset.Icc (K + 1) n, (countMoexGt n (2 * j - 1) : ℝ)
            ≤ 2 * ∑ j ∈ Finset.Icc (K + 1) n, ((1 / 2 : ℝ) ^ (j / 2) * (pOd n : ℝ)) := by
              gcongr with j hj; exact hpt j hj
          _ = 2 * (∑ j ∈ Finset.Icc (K + 1) n, (1 / 2 : ℝ) ^ (j / 2)) * (pOd n : ℝ) := by
              rw [← Finset.sum_mul, mul_assoc]
          _ ≤ 2 * (∑ j ∈ Finset.Icc (K + 1) n, (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ j) * (pOd n : ℝ) := by
              gcongr with j _; exact inv_two_pow_div_two_le j
          _ = (8 / 3 : ℝ) * (∑ j ∈ Finset.Icc (K + 1) n, (3 / 4 : ℝ) ^ j) * (pOd n : ℝ) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (8 / 3 : ℝ) * ((3 / 4 : ℝ) ^ (K + 1) / (1 - 3 / 4)) * (pOd n : ℝ) := by
              gcongr; exact sum_Icc_pow_le (by norm_num) (by norm_num) K n
          _ = C * (pOd n : ℝ) := by dsimp [C]; ring
      exact ⟨by dsimp [lo]; linarith, by dsimp [hi, lo]; linarith⟩
    · have hhi_lim := hlo_lim.add (hpOd_lim.const_mul C)
      rw [mul_one] at hhi_lim
      refine hhi_lim.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [hi, lo]; ring
  refine hmain.trans (EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun n ↦ ?_))
  dsimp [M]; ring

/-! ### 2. Decomposition of $a^e_{od}(n)$ by Minimal Excludant and Generating Functions -/

/-- Number of partitions in $\mathcal{P}_{od}(n)$ with minimal excludant equal to $2k$. -/
noncomputable def aEvenOdK (n k : ℕ) : ℕ :=
  ((oddDistinct n).filter fun p ↦ p.mex = 2 * k).card

lemma aEvenOdK_def (n k : ℕ) :
    aEvenOdK n k = ((oddDistinct n).filter fun p ↦ p.mex = 2 * k).card := by rfl

private lemma aEvenOd_eq_sum_aEvenOdK (n : ℕ) :
    aEvenOd n = ∑ k ∈ Finset.Icc 1 n, aEvenOdK n k := by
  classical
  rw [aEvenOd_def]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (oddDistinct n).filter fun p ↦ Even p.mex)
    (t := Finset.Icc 1 n) (f := fun p ↦ p.mex / 2) fun p hp ↦ by
      have ⟨_, hev⟩ := Finset.mem_filter.mp hp
      rcases hev with ⟨k, hk⟩
      have hpos : 0 < p.mex := (mex_eq_iff_mem.mp rfl).1
      have hk1 : 1 ≤ k := by omega
      have h1in : 2 * k - 1 ∈ p.parts :=
        (mex_eq_iff_mem.mp rfl).2.2 (2 * k - 1) (by omega) (by omega)
      have hle : 2 * k - 1 ≤ n := Nat.Partition.le_of_mem_parts h1in
      rw [Finset.mem_coe, Finset.mem_Icc]
      dsimp only; omega
  rw [hfib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [aEvenOdK_def]
  congr 1; ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, hev⟩, hdiv⟩
    rcases hev with ⟨m, hm⟩
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, hm⟩
    exact ⟨⟨hp, ⟨k, by omega⟩⟩, by omega⟩

private lemma card_oddDistinctFrom_filter_notMem_even (m k e : ℕ) (he : Even e) (hpos : 0 < e) :
    ((oddDistinctFrom m (2 * k)).filter fun p ↦ e ∉ p.parts).card +
      (if e ≤ m then pOdFrom (m - e) (2 * k) else 0) = pOdFrom m (2 * k) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := oddDistinctFrom m (2 * k))
    (p := fun p : m.Partition ↦ e ∉ p.parts)
  simp only [not_not] at hpart
  rw [show pOdFrom m (2 * k) = (oddDistinctFrom m (2 * k)).card from pOdFrom_def _ _, ← hpart]
  congr 1
  split_ifs with hle
  · rw [pOdFrom_def]
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.parts.erase e, fun {x} hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
        have hmem : e ∈ p.parts := (Finset.mem_filter.mp hp).2
        have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
        simp only [Multiset.sum_cons, p.parts_sum] at hs; omega⟩ : (m - e).Partition))
      ?_ ?_ ?_ |>.symm
    · intro p hp
      have ⟨hp1, _⟩ := Finset.mem_filter.mp hp
      have ⟨hpod, hgt⟩ := mem_oddDistinctFrom.mp hp1
      rw [mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
      refine ⟨fun i hi ↦ ?_, fun i hi hodd ↦ hgt i (Multiset.mem_of_mem_erase hi) hodd⟩
      exact (Multiset.count_le_of_le i (Multiset.erase_le e p.parts)).trans
        (mem_oddDistinct_iff_forall.mp hpod i hi)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : e ∈ p₁.parts := (Finset.mem_filter.mp hp₁).2
      have h2 : e ∈ p₂.parts := (Finset.mem_filter.mp hp₂).2
      have hparts : p₁.parts.erase e = p₂.parts.erase e := congrArg Nat.Partition.parts heq
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts])
    · intro q hq
      have ⟨hq1, hgt⟩ := mem_oddDistinctFrom.mp hq
      refine ⟨⟨e ::ₘ q.parts, fun {x} hx ↦
          (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ hpos) q.parts_pos,
          by simp [q.parts_sum]; omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter, mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
        refine ⟨⟨fun i hi ↦ ?_, fun i hi hodd ↦ ?_⟩, Multiset.mem_cons_self _ _⟩
        · change (e ::ₘ q.parts).count i ≤ 1
          have hne : i ≠ e := fun h ↦ by subst h; exact Nat.not_odd_iff_even.mpr he hi
          rw [Multiset.count_cons_of_ne hne]
          exact mem_oddDistinct_iff_forall.mp hq1 i hi
        · rcases Multiset.mem_cons.mp hi with rfl | hiq
          · exact absurd he (Nat.not_even_iff_odd.mpr hodd)
          · exact hgt i hiq hodd
      · exact Nat.Partition.ext (Multiset.erase_cons_head e q.parts)
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hmem
    exact hle (Nat.Partition.le_of_mem_parts hmem)

private lemma aEvenOdK_eq_filter_card (n k : ℕ) (hk : 1 ≤ k) :
    aEvenOdK n k = if 2 * k ^ 2 - k ≤ n then
      ((oddDistinctFrom (n - (2 * k ^ 2 - k)) (2 * k)).filter fun p ↦ 2 * k ∉ p.parts).card
    else 0 := by
  classical
  let S : Multiset ℕ := (Finset.Icc 1 (2 * k - 1)).val
  have hS_nodup : S.Nodup := (Finset.Icc 1 (2 * k - 1)).nodup
  have hS_mem (x : ℕ) : x ∈ S ↔ 1 ≤ x ∧ x ≤ 2 * k - 1 := by
    simp [S]
  have hS_sum : S.sum = 2 * k ^ 2 - k := by
    rw [show S.sum = ∑ i ∈ Finset.Icc 1 (2 * k - 1), i by simp [S, Finset.sum_val]]
    have heq : ∑ i ∈ Finset.Icc 1 (2 * k - 1), i = ∑ i ∈ Finset.range (2 * k), i := by
      rw [show Finset.range (2 * k) = insert 0 (Finset.Icc 1 (2 * k - 1)) by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), zero_add]
    rw [heq, Finset.sum_range_id]
    have hmul : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
      rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [hmul, Nat.mul_sub, show k * (2 * k) = 2 * k ^ 2 by ring, mul_one]
  rw [aEvenOdK_def]
  split_ifs with hle
  · refine Finset.card_bij
      (fun p hp ↦ (⟨p.parts - S, fun {x} hx ↦
          p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), by
        have hm := (Finset.mem_filter.mp hp).2
        have hS_le : S ≤ p.parts := (Multiset.le_iff_subset hS_nodup).mpr fun x hx ↦ by
          have ⟨h1, h2⟩ := (hS_mem x).mp hx
          exact (mex_eq_iff_mem.mp hm).2.2 x (by omega) (by omega)
        have hs := congrArg Multiset.sum (Multiset.sub_add_cancel hS_le)
        rw [Multiset.sum_add, hS_sum, p.parts_sum] at hs; omega⟩ : (n - (2 * k ^ 2 - k)).Partition))
      ?_ ?_ ?_
    · intro p hp
      have ⟨hpod, hmex⟩ := Finset.mem_filter.mp hp
      have hspec := mex_eq_iff_mem.mp hmex
      rw [Finset.mem_filter, mem_oddDistinctFrom, mem_oddDistinct_iff_forall]
      refine ⟨⟨fun i hi ↦ (Multiset.count_le_of_le i (Multiset.sub_le_self _ _)).trans
          (mem_oddDistinct_iff_forall.mp hpod i hi), fun i hi hodd ↦ ?_⟩,
        fun h2k ↦ hspec.2.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) h2k)⟩
      by_contra hnot
      have hiS : i ∈ S := (hS_mem i).mpr ⟨by rcases hodd with ⟨m, rfl⟩; omega,
        by rcases hodd with ⟨m, rfl⟩; omega⟩
      have hc1 : 1 ≤ S.count i := Multiset.count_pos.mpr hiS
      have hc2 : p.parts.count i ≤ 1 := mem_oddDistinct_iff_forall.mp hpod i hodd
      have hc3 : 0 < (p.parts - S).count i := Multiset.count_pos.mpr hi
      rw [Multiset.count_sub] at hc3; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have hle1 : S ≤ p₁.parts := (Multiset.le_iff_subset hS_nodup).mpr fun x hx ↦
        (mex_eq_iff_mem.mp (Finset.mem_filter.mp hp₁).2).2.2 x
          (by have := (hS_mem x).mp hx; omega) (by have := (hS_mem x).mp hx; omega)
      have hle2 : S ≤ p₂.parts := (Multiset.le_iff_subset hS_nodup).mpr fun x hx ↦
        (mex_eq_iff_mem.mp (Finset.mem_filter.mp hp₂).2).2.2 x
          (by have := (hS_mem x).mp hx; omega) (by have := (hS_mem x).mp hx; omega)
      exact Nat.Partition.ext (by
        rw [← Multiset.sub_add_cancel hle1, ← Multiset.sub_add_cancel hle2,
          show p₁.parts - S = p₂.parts - S from congrArg Nat.Partition.parts heq])
    · intro q hq
      have ⟨hq1, h2k⟩ := Finset.mem_filter.mp hq
      have ⟨hqod, hgt⟩ := mem_oddDistinctFrom.mp hq1
      refine ⟨⟨q.parts + S, fun {x} hx ↦ (Multiset.mem_add.mp hx).elim q.parts_pos fun hxS ↦ by
          have := (hS_mem x).mp hxS; omega,
          by rw [Multiset.sum_add, q.parts_sum, hS_sum]; omega⟩, ?_,
        Nat.Partition.ext Multiset.add_sub_cancel_right⟩
      rw [Finset.mem_filter, mem_oddDistinct_iff_forall, mex_eq_iff_mem]
      refine ⟨fun i hi ↦ ?_, by omega, fun hm ↦ (Multiset.mem_add.mp hm).elim h2k fun hS2 ↦ by
          have := (hS_mem (2 * k)).mp hS2; omega,
        fun t ht1 ht2 ↦ Multiset.mem_add.mpr (Or.inr ((hS_mem t).mpr ⟨by omega, by omega⟩))⟩
      change (q.parts + S).count i ≤ 1
      rw [Multiset.count_add]
      by_cases hilt : i ≤ 2 * k - 1
      · rw [Multiset.count_eq_zero_of_notMem fun hm ↦ by have := hgt i hm hi; omega, zero_add]
        exact Multiset.nodup_iff_count_le_one.mp hS_nodup i
      · rw [Multiset.count_eq_zero_of_notMem (s := S) fun hm ↦ by
            have := (hS_mem i).mp hm; omega, add_zero]
        exact mem_oddDistinct_iff_forall.mp hqod i hi
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hmex
    have hS_le : S ≤ p.parts := (Multiset.le_iff_subset hS_nodup).mpr fun x hx ↦
      (mex_eq_iff_mem.mp hmex).2.2 x (by have := (hS_mem x).mp hx; omega)
        (by have := (hS_mem x).mp hx; omega)
    rcases Multiset.le_iff_exists_add.mp hS_le with ⟨u, hu⟩
    have hs := congrArg Multiset.sum hu
    rw [p.parts_sum, Multiset.sum_add, hS_sum] at hs
    omega

private lemma aEvenOdK_add_pOdFrom_eq (n k : ℕ) (hk : 1 ≤ k) :
    aEvenOdK n k + (if 2 * k ^ 2 + k ≤ n then pOdFrom (n - (2 * k ^ 2 + k)) (2 * k) else 0) =
      if 2 * k ^ 2 - k ≤ n then pOdFrom (n - (2 * k ^ 2 - k)) (2 * k) else 0 := by
  have hck : k ≤ 2 * k ^ 2 := by nlinarith
  rw [aEvenOdK_eq_filter_card n k hk]
  split_ifs with h1 h2 h2
  · have h3 := card_oddDistinctFrom_filter_notMem_even (n - (2 * k ^ 2 - k)) k (2 * k)
      ⟨k, by omega⟩ (by omega)
    have hle : 2 * k ≤ n - (2 * k ^ 2 - k) := by omega
    rw [ite_eq_left hle, show n - (2 * k ^ 2 - k) - 2 * k = n - (2 * k ^ 2 + k) by omega] at h3
    exact h3
  · have h3 := card_oddDistinctFrom_filter_notMem_even (n - (2 * k ^ 2 - k)) k (2 * k)
      ⟨k, by omega⟩ (by omega)
    have hlt : ¬ (2 * k ≤ n - (2 * k ^ 2 - k)) := by omega
    rw [ite_eq_right hlt] at h3; exact h3
  · omega
  · rfl

private lemma hasSum_shift_right {f : ℕ → ℂ} {q S : ℂ} (c : ℕ)
    (hf : HasSum (fun n : ℕ ↦ f n * q ^ n) S) :
    HasSum (fun n : ℕ ↦ (if c ≤ n then f (n - c) else 0) * q ^ n) (q ^ c * S) := by
  have h1 := hf.mul_left (q ^ c)
  have hinj : Function.Injective (fun m : ℕ ↦ m + c) := fun a b h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff (f := fun n : ℕ ↦ (if c ≤ n then f (n - c) else 0) * q ^ n)
    fun n hn ↦ ?_).mp ?_
  · have hlt : ¬ (c ≤ n) := fun h ↦ hn ⟨n - c, by dsimp only; omega⟩
    simp [hlt]
  · refine h1.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]
    simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel, pow_add]
    ring

private lemma hasSum_aEvenOdK (k : ℕ) (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (aEvenOdK n k : ℂ) * q ^ n)
      (q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) *
        ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
          TauCeti.qPochhammer (-q) (q ^ 2) k)) := by
  have hG := hasSum_pOdFrom_div k hq
  have h1 := hasSum_shift_right (2 * k ^ 2 - k) hG
  have h2 := hasSum_shift_right (2 * k ^ 2 + k) hG
  have hsub := h1.sub h2
  have hck : k ≤ 2 * k ^ 2 := by nlinarith
  have hval : q ^ (2 * k ^ 2 - k) * ((TauCeti.qPochhammerInf (-q) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) / TauCeti.qPochhammer (-q) (q ^ 2) k) -
      q ^ (2 * k ^ 2 + k) * ((TauCeti.qPochhammerInf (-q) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) / TauCeti.qPochhammer (-q) (q ^ 2) k) =
      q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) *
        ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
          TauCeti.qPochhammer (-q) (q ^ 2) k) := by
    have hpow : q ^ (2 * k ^ 2 + k) = q ^ (2 * k ^ 2 - k) * q ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  rw [hval] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hnat := aEvenOdK_add_pOdFrom_eq n k hk
  have hcast : (aEvenOdK n k : ℂ) +
      (if 2 * k ^ 2 + k ≤ n then (pOdFrom (n - (2 * k ^ 2 + k)) (2 * k) : ℂ) else 0) =
      if 2 * k ^ 2 - k ≤ n then (pOdFrom (n - (2 * k ^ 2 - k)) (2 * k) : ℂ) else 0 := by
    have := congrArg (Nat.cast (R := ℂ)) hnat
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using this
  have : (aEvenOdK n k : ℂ) =
      (if 2 * k ^ 2 - k ≤ n then (pOdFrom (n - (2 * k ^ 2 - k)) (2 * k) : ℂ) else 0) -
      (if 2 * k ^ 2 + k ≤ n then (pOdFrom (n - (2 * k ^ 2 + k)) (2 * k) : ℂ) else 0) :=
    eq_sub_of_add_eq hcast
  rw [this, sub_mul]

private lemma aEvenOdK_one_le_succ {n : ℕ} (hn : 2 ≤ n) : aEvenOdK n 1 ≤ aEvenOdK (n + 1) 1 := by
  classical
  rw [aEvenOdK_def, aEvenOdK_def]
  let inc : n.Partition → (n + 1).Partition := fun p ↦
    ⟨(largestPart p + 1) ::ₘ p.parts.erase (largestPart p), fun {x} hx ↦
      (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) fun h ↦
        p.parts_pos (Multiset.mem_of_mem_erase h), by
      have hne : p.parts ≠ 0 := fun h0 ↦ by
        have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
      have hmem : largestPart p ∈ p.parts := largestPart_mem hne
      have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
      simp only [Multiset.sum_cons, p.parts_sum] at hs ⊢; omega⟩
  have hL_inc (p : n.Partition) : largestPart (inc p) = largestPart p + 1 := by
    refine le_antisymm (largestPart_le_iff.mpr fun x hx ↦ ?_)
      (le_largestPart (Multiset.mem_cons_self _ _))
    exact (Multiset.mem_cons.mp hx).elim (fun h ↦ h.le) fun h ↦
      Nat.le_succ_of_le (le_largestPart (Multiset.mem_of_mem_erase h))
  refine Finset.card_le_card_of_injOn inc ?_ ?_
  · intro p hp
    have ⟨hpod, hmex⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hspec := mex_eq_iff_mem.mp hmex
    have h1 : 1 ∈ p.parts := hspec.2.2 1 (by omega) (by omega)
    have h2 : 2 ∉ p.parts := hspec.2.1
    have h3le : 3 ≤ largestPart p := by
      have hc1 : p.parts.count 1 = 1 := le_antisymm
        (mem_oddDistinct_iff_forall.mp hpod 1 ⟨0, rfl⟩) (Multiset.count_pos.mpr h1)
      have her_ne : p.parts.erase 1 ≠ 0 := fun h0 ↦ by
        have hs := congrArg Multiset.sum (Multiset.cons_erase h1)
        rw [h0, Multiset.sum_cons, Multiset.sum_zero, p.parts_sum] at hs; omega
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero her_ne
      have hx_ne1 : x ≠ 1 := fun h ↦ by
        subst h; have := Multiset.count_pos.mpr hx
        rw [Multiset.count_erase_self, hc1] at this; omega
      have hx_p : x ∈ p.parts := Multiset.mem_of_mem_erase hx
      have hx_pos : 0 < x := p.parts_pos hx_p
      have hx_ne2 : x ≠ 2 := fun h ↦ h2 (h ▸ hx_p)
      exact le_trans (by omega : 3 ≤ x) (le_largestPart hx_p)
    rw [Finset.mem_coe, Finset.mem_filter, mem_oddDistinct_iff_forall, mex_eq_iff_mem]
    refine ⟨fun i hi ↦ ?_, by omega, ?_, fun t ht0 ht2 ↦ ?_⟩
    · change ((largestPart p + 1) ::ₘ p.parts.erase (largestPart p)).count i ≤ 1
      by_cases hiL : i = largestPart p + 1
      · subst hiL
        rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem fun hm ↦ by
          have := le_largestPart (Multiset.mem_of_mem_erase hm); omega]
      · rw [Multiset.count_cons_of_ne hiL]
        exact (Multiset.count_le_of_le i (Multiset.erase_le _ _)).trans
          (mem_oddDistinct_iff_forall.mp hpod i hi)
    · intro hm
      rcases Multiset.mem_cons.mp hm with h | h
      · omega
      · exact h2 (Multiset.mem_of_mem_erase h)
    · have ht1 : t = 1 := by omega
      subst ht1
      exact Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne (by omega)).mpr h1)
  · intro p₁ _ p₂ _ heq
    have hL : largestPart p₁ = largestPart p₂ := by
      have := congrArg largestPart heq; rw [hL_inc, hL_inc] at this; omega
    have hparts := Multiset.cons_inj_right (largestPart p₁ + 1) |>.mp
      (by simpa [inc, hL] using congrArg Nat.Partition.parts heq)
    have hne1 : p₁.parts ≠ 0 := fun h0 ↦ by
      have := p₁.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    have hne2 : p₂.parts ≠ 0 := fun h0 ↦ by
      have := p₂.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
    exact Nat.Partition.ext (by
      rw [← Multiset.cons_erase (largestPart_mem hne1),
        ← Multiset.cons_erase (largestPart_mem hne2), hL, hparts])

private lemma aEvenOdK_le_add_two (n k : ℕ) (hk : 2 ≤ k) :
    aEvenOdK n k ≤ aEvenOdK (n + 2) k := by
  classical
  rw [aEvenOdK_def, aEvenOdK_def]
  refine Finset.card_le_card_of_injOn
    (fun p : n.Partition ↦ (⟨2 ::ₘ p.parts, fun {x} hx ↦
        (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) p.parts_pos,
        by simp [p.parts_sum, add_comm]⟩ : (n + 2).Partition)) ?_ ?_
  · intro p hp
    have ⟨hpod, hmex⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hspec := mex_eq_iff_mem.mp hmex
    rw [Finset.mem_coe, Finset.mem_filter, mem_oddDistinct_iff_forall, mex_eq_iff_mem]
    refine ⟨fun i hi ↦ ?_, by omega, fun hm ↦ (Multiset.mem_cons.mp hm).elim (by omega) hspec.2.1,
      fun t ht0 htk ↦ Multiset.mem_cons_of_mem (hspec.2.2 t ht0 htk)⟩
    change (2 ::ₘ p.parts).count i ≤ 1
    have hne : i ≠ 2 := by rcases hi with ⟨m, rfl⟩; omega
    rw [Multiset.count_cons_of_ne hne]
    exact mem_oddDistinct_iff_forall.mp hpod i hi
  · intro p₁ _ p₂ _ h
    exact Nat.Partition.ext (Multiset.cons_inj_right 2 |>.mp (congrArg Nat.Partition.parts h))

private lemma ingham_model2_simpl (c : ℝ) (hc : 0 < c) :
    (fun n : ℕ ↦
      (c / Real.sqrt Real.pi) * (Real.pi ^ 2 / 8) ^ ((2 * (3 / 2 : ℝ) + 1) / 4) /
        (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (3 / 2 : ℝ) + 3) / 4)) *
        Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 8 * (n : ℝ))))
      =ᶠ[atTop]
    (fun n : ℕ ↦
      (c * Real.pi / 16) *
        (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ) ^ ((3 : ℝ) / 2))) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have h2t1 : (2 * (3 / 2 : ℝ) + 1) / 4 = 1 := by norm_num
  have h2t3 : (2 * (3 / 2 : ℝ) + 3) / 4 = (3 : ℝ) / 2 := by norm_num
  have hsq2 : 2 * Real.sqrt (Real.pi ^ 2 / 8 * (n : ℝ)) = Real.pi * Real.sqrt ((n : ℝ) / 2) := by
    rw [show Real.pi ^ 2 / 8 * (n : ℝ) = (Real.pi / 2) ^ 2 * ((n : ℝ) / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [h2t1, h2t3, Real.rpow_one, hsq2]
  have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hnp : (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _).ne'
  field_simp [hsp, hnp]
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma aEvenOdK_stolz_pos (k : ℕ) (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    (fun z : ℂ ↦
      Complex.exp (-z) ^ (2 * k ^ 2 - k) * (1 - Complex.exp (-z) ^ (2 * k)) *
        ((TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
          TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2)) /
        TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k))
    ~[𝓝[Asymptotics.stolzSector Δ] 0]
    (fun z : ℂ ↦
      (((k : ℝ) / (2 : ℝ) ^ (k - 1) / Real.sqrt Real.pi : ℝ) : ℂ) *
        z ^ ((3 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
  have hle : 𝓝[Asymptotics.stolzSector Δ] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_mono 0 fun z hz h0 ↦ by
      have hre := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
      rw [Set.mem_singleton_iff] at h0; subst h0; simp at hre
  have hpow : (fun z : ℂ ↦ Complex.exp (-z) ^ (2 * k ^ 2 - k))
      ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ ↦ (1 : ℂ)) := by
    refine (Asymptotics.isEquivalent_const_iff_tendsto (c := (1 : ℂ)) one_ne_zero).mpr ?_
    have hc : Continuous (fun z : ℂ ↦ Complex.exp (-z) ^ (2 * k ^ 2 - k)) := by fun_prop
    simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  have hsub : (fun z : ℂ ↦ 1 - Complex.exp (-z) ^ (2 * k))
      ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun z : ℂ ↦ ((2 * k : ℕ) : ℂ) * z) := by
    have h1 := (one_sub_cexp_neg_mul_isEquivalent (a := ((2 * k : ℕ) : ℝ))
      (by positivity)).mono hle
    refine (h1.congr_left ?_).trans (EventuallyEq.isEquivalent ?_)
    · filter_upwards with z
      congr 1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    · filter_upwards with z; simp
  have hqp : (fun z : ℂ ↦ TauCeti.qPochhammer (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) k)
      ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ ↦ ((2 : ℂ) ^ k)) := by
    refine (Asymptotics.isEquivalent_const_iff_tendsto (c := ((2 : ℂ) ^ k))
      (pow_ne_zero k two_ne_zero)).mpr ?_
    exact (tendsto_qPochhammer_neg_cexp_neg k).mono_left nhdsWithin_le_nhds
  have hcomb := (hpow.mul hsub).mul ((a1_stolz_asymp hΔ).div hqp)
  refine hcomb.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
  have hzne : z ≠ 0 := fun h ↦ by simp [h] at hre
  have hz32 : z * z ^ ((1 / 2 : ℝ) : ℂ) = z ^ ((3 / 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Complex.ofReal_add, Complex.ofReal_one,
      Complex.cpow_add _ _ hzne, Complex.cpow_one]
  dsimp only [Pi.mul_apply, Pi.div_apply]
  have h2k : (2 : ℂ) ^ k = 2 * (2 : ℂ) ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  have h2ne : (2 : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  rw [h2k]
  calc 1 * (2 * (k : ℂ) * z) *
        ((1 / (Real.sqrt Real.pi : ℂ)) * z ^ ((1 : ℂ) / 2) *
          Complex.exp (((Real.pi : ℂ) ^ 2 / 8) / z) / (2 * (2 : ℂ) ^ (k - 1)))
      = ((k : ℂ) / (2 : ℂ) ^ (k - 1) / (Real.sqrt Real.pi : ℂ)) *
          (z * z ^ ((1 / 2 : ℝ) : ℂ)) * Complex.exp (((Real.pi : ℂ) ^ 2 / 8) / z) := by
        push_cast; field_simp [h2ne]
    _ = ((k : ℂ) / (2 : ℂ) ^ (k - 1) / (Real.sqrt Real.pi : ℂ)) *
          z ^ ((3 : ℂ) / 2) * Complex.exp (((Real.pi : ℂ) ^ 2 / 8) / z) := by
        rw [hz32]; push_cast; rfl

private lemma aEvenOdK_asymp (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (aEvenOdK n k : ℝ)) ~[atTop]
      fun n : ℕ ↦
        ((k : ℝ) / (2 : ℝ) ^ (k - 1) * (Real.pi / 16)) *
          (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let F : ℂ → ℂ := fun q ↦
    q ^ (2 * k ^ 2 - k) * (1 - q ^ (2 * k)) *
      ((TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
        TauCeti.qPochhammer (-q) (q ^ 2) k)
  set c : ℝ := (k : ℝ) / (2 : ℝ) ^ (k - 1)
  have hc : 0 < c := by positivity
  have hρ : 0 < c / Real.sqrt Real.pi := by positivity
  have hξ : (0 : ℝ) < Real.pi ^ 2 / 8 := by positivity
  have hF : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ ((aEvenOdK n k : ℝ) : ℂ) * q ^ n) (F q) := by
    intro q hq; simpa only [Complex.ofReal_natCast] using hasSum_aEvenOdK k hk hq
  have hres : (fun n : ℕ ↦ (aEvenOdK n k : ℝ)) ~[atTop]
      fun n : ℕ ↦
        (c / Real.sqrt Real.pi) * (Real.pi ^ 2 / 8) ^ ((2 * (3 / 2 : ℝ) + 1) / 4) /
          (2 * Real.sqrt Real.pi * (n : ℝ) ^ ((2 * (3 / 2 : ℝ) + 3) / 4)) *
          Real.exp (2 * Real.sqrt (Real.pi ^ 2 / 8 * (n : ℝ))) := by
    by_cases hk1 : k = 1
    · subst hk1
      refine ingham_tauberian_eventually_monotone 2 (fun n ↦ Nat.cast_nonneg _)
        (fun m n hm hmn ↦ ?_) (fun r hr ↦ ?_) hρ hξ (fun Δ hΔ ↦ ?_)
      · induction hmn with
        | refl => exact le_rfl
        | step hmd ih =>
          rename_i d
          exact ih.trans (by exact_mod_cast aEvenOdK_one_le_succ (hm.trans hmd))
      · have hsr := (hF (r : ℂ) (by
          rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)).summable.norm
        refine hsr.congr fun n ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      · refine (EventuallyEq.isEquivalent ?_).trans (aEvenOdK_stolz_pos 1 le_rfl hΔ)
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
        have hq : ‖Complex.exp (-z)‖ < 1 := by
          rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
        exact (hF _ hq).tsum_eq
    · refine ingham_tauberian_step2 (f := fun n ↦ (aEvenOdK n k : ℝ)) (F := F)
        (fun n ↦ Nat.cast_nonneg _)
        (fun n ↦ by exact_mod_cast aEvenOdK_le_add_two n k (by omega))
        hF hρ hξ (fun Δ hΔ ↦ aEvenOdK_stolz_pos k hk hΔ) (fun Δ hΔ ↦ ?_)
      have ho := a1_neg_div_qPochhammer_isLittleO hΔ hξ k (3 / 2)
      have hbd : (fun z : ℂ ↦ (-Complex.exp (-z)) ^ (2 * k ^ 2 - k) *
          (1 - (-Complex.exp (-z)) ^ (2 * k))) =O[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun _ : ℂ ↦ (1 : ℂ)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz
        have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
        have hq : ‖-Complex.exp (-z)‖ ≤ 1 := by
          rw [norm_neg, Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]; linarith
        rw [norm_mul, norm_pow, norm_one, mul_one]
        have h1 : ‖-Complex.exp (-z)‖ ^ (2 * k ^ 2 - k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
        have hq2 : ‖-Complex.exp (-z)‖ ^ (2 * k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq
        have h2 : ‖1 - (-Complex.exp (-z)) ^ (2 * k)‖ ≤ 2 := by
          calc ‖1 - (-Complex.exp (-z)) ^ (2 * k)‖
              ≤ ‖(1 : ℂ)‖ + ‖(-Complex.exp (-z)) ^ (2 * k)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := by rw [norm_one, norm_pow]; linarith
            _ = 2 := by norm_num
        calc ‖-Complex.exp (-z)‖ ^ (2 * k ^ 2 - k) * ‖1 - (-Complex.exp (-z)) ^ (2 * k)‖
            ≤ 1 * 2 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      have hmul := hbd.mul_isLittleO ho
      refine hmul.congr_left (fun z ↦ ?_) |>.trans_isBigO (Asymptotics.isBigO_of_le _ fun z ↦ ?_)
      · dsimp only [F, Pi.mul_apply]; rw [neg_neg, neg_sq]
      · simp
  refine hres.trans ((ingham_model2_simpl c hc).isEquivalent.trans (EventuallyEq.isEquivalent ?_))
  filter_upwards with n; dsimp [c]; ring

/-! ### 3. Uniform Bound via `E(s)` and Theorem `\label{asymp2}` -/

private def noTwoWindow (s : ℕ) : ℕ :=
  noTwoFrom s 0 + noTwoFrom (s + 1) 0 + noTwoFrom (s + 2) 0 + noTwoFrom (s + 3) 0

private lemma noTwoFrom_le_add_four (s : ℕ) : noTwoFrom s 0 ≤ noTwoFrom (s + 4) 0 := by
  rw [noTwoFrom_def, noTwoFrom_def]
  refine Finset.card_le_card_of_injOn
    (fun p : s.Partition ↦ (⟨4 ::ₘ p.parts, fun {x} hx ↦
        (Multiset.mem_cons.mp hx).elim (fun h ↦ by omega) p.parts_pos,
        by simp [p.parts_sum, add_comm]⟩ : (s + 4).Partition)) ?_ ?_
  · intro p hp
    have ⟨hp1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    rw [oddDistinctFrom_zero] at hp1
    rw [Finset.mem_coe, Finset.mem_filter, oddDistinctFrom_zero, mem_oddDistinct_iff_forall]
    refine ⟨fun i hi ↦ ?_, fun hm ↦ (Multiset.mem_cons.mp hm).elim (by omega) h2⟩
    change (4 ::ₘ p.parts).count i ≤ 1
    have hne : i ≠ 4 := by rcases hi with ⟨m, rfl⟩; omega
    rw [Multiset.count_cons_of_ne hne]
    exact mem_oddDistinct_iff_forall.mp hp1 i hi
  · intro p₁ _ p₂ _ h
    exact Nat.Partition.ext (Multiset.cons_inj_right 4 |>.mp (congrArg Nat.Partition.parts h))

private lemma monotone_noTwoWindow : Monotone noTwoWindow :=
  monotone_nat_of_le_succ fun s ↦ by
    dsimp [noTwoWindow]; linarith [noTwoFrom_le_add_four s]

private lemma hasSum_noTwoFrom_zero {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun s : ℕ ↦ (noTwoFrom s 0 : ℂ) * q ^ s)
      ((1 - q ^ 2) *
        (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))) := by
  have h1 := hasSum_pOd hq
  have h2 := hasSum_shift_right 2 h1
  have hsub := h1.sub h2
  have hval : (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) -
      q ^ 2 * (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) =
      (1 - q ^ 2) * (TauCeti.qPochhammerInf (-q) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
  rw [hval] at hsub
  refine hsub.congr_fun fun s ↦ ?_
  have hnat := card_oddDistinctFrom_filter_notMem_even s 0 2 ⟨1, rfl⟩ two_pos
  simp only [mul_zero, pOdFrom_zero, ← noTwoFrom_def] at hnat
  have hcast : (noTwoFrom s 0 : ℂ) + (if 2 ≤ s then (pOd (s - 2) : ℂ) else 0) = (pOd s : ℂ) := by
    have := congrArg (Nat.cast (R := ℂ)) hnat
    simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero] using this
  have : (noTwoFrom s 0 : ℂ) = (pOd s : ℂ) - (if 2 ≤ s then (pOd (s - 2) : ℂ) else 0) :=
    eq_sub_of_add_eq hcast
  rw [this, sub_mul]

private lemma hasSum_shift_left {f : ℕ → ℂ} {q S : ℂ} (hq0 : q ≠ 0) (c : ℕ)
    (hf : HasSum (fun n : ℕ ↦ f n * q ^ n) S) :
    HasSum (fun n : ℕ ↦ f (n + c) * q ^ n)
      (q⁻¹ ^ c * (S - ∑ j ∈ Finset.range c, f j * q ^ j)) := by
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ f n * q ^ n) c).mpr hf
  have h2 := h1.mul_left (q⁻¹ ^ c)
  refine h2.congr_fun fun n ↦ ?_
  rw [pow_add, inv_pow]
  field_simp [pow_ne_zero c hq0]

private lemma noTwoWindow_asymp :
    (fun s : ℕ ↦ (noTwoWindow s : ℝ)) ~[atTop]
      fun s : ℕ ↦
        (Real.pi / 2) *
          (Real.exp (Real.pi * Real.sqrt ((s : ℝ) / 2)) / (s : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hξ : (0 : ℝ) < Real.pi ^ 2 / 8 := by positivity
  have hρ : (0 : ℝ) < 8 / Real.sqrt Real.pi := by positivity
  have hsum_all (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
      HasSum (fun s : ℕ ↦ (noTwoWindow s : ℂ) * q ^ s)
        ((1 + q⁻¹ + q⁻¹ ^ 2 + q⁻¹ ^ 3) * (1 - q ^ 2) *
            (TauCeti.qPochhammerInf (-q) (q ^ 2) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) -
          (q⁻¹ * ∑ j ∈ Finset.range 1, (noTwoFrom j 0 : ℂ) * q ^ j +
            q⁻¹ ^ 2 * ∑ j ∈ Finset.range 2, (noTwoFrom j 0 : ℂ) * q ^ j +
            q⁻¹ ^ 3 * ∑ j ∈ Finset.range 3, (noTwoFrom j 0 : ℂ) * q ^ j)) := by
    have h0 := hasSum_noTwoFrom_zero hq
    have h1 := hasSum_shift_left hq0 1 h0
    have h2 := hasSum_shift_left hq0 2 h0
    have h3 := hasSum_shift_left hq0 3 h0
    have hall := ((h0.add h1).add h2).add h3
    refine (hall.congr_fun fun s ↦ ?_).trans_eq ?_
    · dsimp [noTwoWindow]; push_cast; ring
    · simp only [pow_one]; ring
  have hres := ingham_tauberian (R := fun s ↦ (noTwoWindow s : ℝ))
    (fun s ↦ Nat.cast_nonneg _)
    (fun a b hab ↦ Nat.cast_le.mpr (monotone_noTwoWindow hab))
    (fun r hr ↦ by
      have hr' : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
      have h := (hsum_all (r : ℂ) hr' (Complex.ofReal_ne_zero.mpr hr.1.ne')).summable.norm
      refine h.congr fun s ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le])
    hρ hξ (τ := 3 / 2) fun Δ hΔ ↦ ?_
  · refine hres.trans ((ingham_model2_simpl 8 (by norm_num)).isEquivalent.trans
      (EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun s ↦ by ring)))
  · have hle : 𝓝[Asymptotics.stolzSector Δ] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_mono 0 fun z hz h0 ↦ by
        have hre := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
        rw [Set.mem_singleton_iff] at h0; subst h0; simp at hre
    have h4 : (fun z : ℂ ↦ 1 + (Complex.exp (-z))⁻¹ + (Complex.exp (-z))⁻¹ ^ 2 +
        (Complex.exp (-z))⁻¹ ^ 3) ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ ↦ (4 : ℂ)) := by
      refine (Asymptotics.isEquivalent_const_iff_tendsto (c := (4 : ℂ)) (by norm_num)).mpr ?_
      have hc : Continuous (fun z : ℂ ↦ 1 + (Complex.exp (-z))⁻¹ + (Complex.exp (-z))⁻¹ ^ 2 +
          (Complex.exp (-z))⁻¹ ^ 3) := by fun_prop (disch := intro z; exact Complex.exp_ne_zero _)
      have ht := (hc.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := Asymptotics.stolzSector Δ))
      have hv : (1 : ℂ) + (Complex.exp (-(0 : ℂ)))⁻¹ + (Complex.exp (-(0 : ℂ)))⁻¹ ^ 2 +
          (Complex.exp (-(0 : ℂ)))⁻¹ ^ 3 = 4 := by norm_num
      rwa [hv] at ht
    have hsub2 : (fun z : ℂ ↦ 1 - Complex.exp (-z) ^ 2)
        ~[𝓝[Asymptotics.stolzSector Δ] 0] (fun z : ℂ ↦ (2 : ℂ) * z) := by
      have h1 := (one_sub_cexp_neg_mul_isEquivalent (a := (2 : ℝ)) two_pos).mono hle
      refine (h1.congr_left ?_).trans (EventuallyEq.isEquivalent ?_)
      · filter_upwards with z
        congr 1; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      · filter_upwards with z; simp
    have hlead : (fun z : ℂ ↦
        (1 + (Complex.exp (-z))⁻¹ + (Complex.exp (-z))⁻¹ ^ 2 + (Complex.exp (-z))⁻¹ ^ 3) *
          (1 - Complex.exp (-z) ^ 2) *
          (TauCeti.qPochhammerInf (-Complex.exp (-z)) (Complex.exp (-z) ^ 2) /
            TauCeti.qPochhammerInf (Complex.exp (-z) ^ 2) (Complex.exp (-z) ^ 2)))
        ~[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
      refine ((h4.mul hsub2).mul (a1_stolz_asymp hΔ)).trans (EventuallyEq.isEquivalent ?_)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
      have hzne : z ≠ 0 := fun h ↦ by simp [h] at hre
      have hz32 : z * z ^ ((1 / 2 : ℝ) : ℂ) = z ^ ((3 / 2 : ℝ) : ℂ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Complex.ofReal_add, Complex.ofReal_one,
          Complex.cpow_add _ _ hzne, Complex.cpow_one]
      dsimp only [Pi.mul_apply]
      calc 4 * (2 * z) *
            (((1 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((1 / 2 : ℝ) : ℂ) *
              Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z))
          = ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * (z * z ^ ((1 / 2 : ℝ) : ℂ)) *
              Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z) := by push_cast; ring
        _ = ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) *
              Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z) := by rw [hz32]
    let P : ℂ → ℂ := fun z ↦
      -((Complex.exp (-z))⁻¹ * ∑ j ∈ Finset.range 1, (noTwoFrom j 0 : ℂ) * Complex.exp (-z) ^ j +
        (Complex.exp (-z))⁻¹ ^ 2 *
          ∑ j ∈ Finset.range 2, (noTwoFrom j 0 : ℂ) * Complex.exp (-z) ^ j +
        (Complex.exp (-z))⁻¹ ^ 3 *
          ∑ j ∈ Finset.range 3, (noTwoFrom j 0 : ℂ) * Complex.exp (-z) ^ j)
    have hPo : P =o[𝓝[Asymptotics.stolzSector Δ] 0]
        (fun z : ℂ ↦ ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) *
          Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
      have hPcont : Continuous P := by
        dsimp [P]; fun_prop (disch := intro z; exact Complex.exp_ne_zero _)
      have hPbd : P =O[𝓝[Asymptotics.stolzSector Δ] 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
        ((hPcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      have ho1 : (fun _ : ℂ ↦ (1 : ℂ)) =o[𝓝[Asymptotics.stolzSector Δ] 0]
          (fun z : ℂ ↦ ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) *
            Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
        have ho := isLittleO_stolz_cpow_mul_exp_inv hΔ hξ 0 (3 / 2)
        have h0 : (fun z : ℂ ↦ z ^ ((0 : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by ext z; simp
        rw [h0] at ho
        have hrew : (fun z : ℂ ↦ ((8 / Real.sqrt Real.pi : ℝ) : ℂ) * z ^ ((3 / 2 : ℝ) : ℂ) *
            Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) =
            fun z : ℂ ↦ ((8 / Real.sqrt Real.pi : ℝ) : ℂ) *
              (z ^ ((3 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi ^ 2 / 8 : ℝ) : ℂ) / z)) := by
          ext z; ring
        rw [hrew]
        exact ho.const_mul_right (Complex.ofReal_ne_zero.mpr hρ.ne')
      exact hPbd.trans_isLittleO ho1
    refine (EventuallyEq.isEquivalent ?_).trans (hlead.add_isLittleO hPo)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hre : 0 < z.re := (Asymptotics.mem_stolzSector_iff Δ z).mp hz |>.1
    have hq : ‖Complex.exp (-z)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]; linarith
    have hs := hsum_all (Complex.exp (-z)) hq (Complex.exp_ne_zero _)
    have hts := hs.tsum_eq
    simpa only [Complex.ofReal_natCast, Pi.add_apply, P, sub_eq_add_neg] using hts

private lemma aEvenOdK_le_tail (n k : ℕ) (hk : 1 ≤ k) :
    (aEvenOdK n k : ℝ) ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (k / 2) * (noTwoWindow n : ℝ) := by
  by_cases hle : 2 * k ^ 2 - k ≤ n
  · have htel (m : ℕ) :
        (pOdFrom m (2 * k) : ℕ) =
          (∑ j ∈ Finset.range k, if 2 * j ≤ m then noTwoFrom (m - 2 * j) (2 * k) else 0) +
          (if 2 * k ≤ m then pOdFrom (m - 2 * k) (2 * k) else 0) := by
      suffices ∀ t : ℕ, (pOdFrom m (2 * k) : ℕ) =
          (∑ j ∈ Finset.range t, if 2 * j ≤ m then noTwoFrom (m - 2 * j) (2 * k) else 0) +
          (if 2 * t ≤ m then pOdFrom (m - 2 * t) (2 * k) else 0) from this k
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ih, add_assoc]
        congr 1
        split_ifs with h1 h2 h2
        · have hstep := card_oddDistinctFrom_filter_notMem_even (m - 2 * t) k 2 ⟨1, rfl⟩ two_pos
          simp only [← noTwoFrom_def] at hstep
          have h2le : 2 ≤ m - 2 * t := by omega
          rw [ite_eq_left h2le, show m - 2 * t - 2 = m - 2 * (t + 1) by omega] at hstep
          exact hstep.symm
        · have hstep := card_oddDistinctFrom_filter_notMem_even (m - 2 * t) k 2 ⟨1, rfl⟩ two_pos
          simp only [← noTwoFrom_def] at hstep
          have h2lt : ¬ (2 ≤ m - 2 * t) := by omega
          rw [ite_eq_right h2lt] at hstep; exact hstep.symm
        · omega
        · rfl
    have hnat := aEvenOdK_add_pOdFrom_eq n k hk
    have hck : k ≤ 2 * k ^ 2 := by nlinarith
    rw [ite_eq_left hle] at hnat
    have htel' := htel (n - (2 * k ^ 2 - k))
    have hae : aEvenOdK n k =
        ∑ j ∈ Finset.range k,
          if 2 * j ≤ n - (2 * k ^ 2 - k) then noTwoFrom (n - (2 * k ^ 2 - k) - 2 * j) (2 * k)
          else 0 := by
      by_cases h2 : 2 * k ^ 2 + k ≤ n
      · rw [ite_eq_left h2] at hnat
        rw [ite_eq_left (by omega : 2 * k ≤ n - (2 * k ^ 2 - k)),
          show n - (2 * k ^ 2 - k) - 2 * k = n - (2 * k ^ 2 + k) by omega] at htel'
        omega
      · rw [ite_eq_right h2] at hnat
        rw [ite_eq_right (by omega : ¬ (2 * k ≤ n - (2 * k ^ 2 - k)))] at htel'
        omega
    rw [hae, Nat.cast_sum]
    calc ∑ j ∈ Finset.range k,
          ((if 2 * j ≤ n - (2 * k ^ 2 - k) then noTwoFrom (n - (2 * k ^ 2 - k) - 2 * j) (2 * k)
            else 0 : ℕ) : ℝ)
        ≤ ∑ _j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (k / 2) * (noTwoWindow n : ℝ)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs with hj
          · set r := n - (2 * k ^ 2 - k) - 2 * j
            have hle_n : r + k ^ 2 ≤ n := by
              have : k ≤ k ^ 2 := by nlinarith
              omega
            have h1 := pow_two_mul_noTwoFrom_le r k
            have h2 : noTwoFrom (r + k ^ 2) 0 ≤ noTwoWindow (r + k ^ 2) := by
              dsimp [noTwoWindow]; omega
            have h3 : noTwoWindow (r + k ^ 2) ≤ noTwoWindow n := monotone_noTwoWindow hle_n
            have htot : (2 ^ (k / 2) * noTwoFrom r (2 * k) : ℝ) ≤ (noTwoWindow n : ℝ) := by
              exact_mod_cast h1.trans (h2.trans h3)
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k / 2) := by positivity
            rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀' h2pos]
            exact htot
          · simp only [Nat.cast_zero]; positivity
      _ = (k : ℝ) * (1 / 2 : ℝ) ^ (k / 2) * (noTwoWindow n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  · have h0 : aEvenOdK n k = 0 := by rw [aEvenOdK_eq_filter_card n k hk, ite_eq_right hle]
    rw [h0, Nat.cast_zero]; positivity

private lemma sum_Icc_k_div_two_pow (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) / (2 : ℝ) ^ (k - 1) =
      4 - ((K : ℝ) + 2) / (2 : ℝ) ^ (K - 1) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    rw [show Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    rw [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hK]
    have hne : (2 : ℝ) ^ (K - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [h2]; push_cast; field_simp [hne]; ring

/-- **Theorem `\label{asymp2}` (repaired Part 2)**:
$a^e_{od}(n) \sim \frac{\pi e^{\pi \sqrt{n/2}}}{4 n^{3/2}}$ as $n \to \infty$. -/
theorem aEvenOd_asymp :
    (fun n : ℕ ↦ (aEvenOd n : ℝ)) ~[atTop]
      fun n : ℕ ↦
        Real.pi * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let M : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hM : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  have hE_lim : Tendsto (fun n ↦ (noTwoWindow n : ℝ) / M n) atTop (𝓝 (Real.pi / 2)) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [hM] with n hMn; exact (mul_pos (by positivity) hMn).ne')).mp noTwoWindow_asymp
    have h1 := h.mul_const (Real.pi / 2)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hM] with n hMn
    dsimp only [M, Pi.div_apply]
    have hne : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 :=
      hMn.ne'
    field_simp [hne, Real.pi_pos.ne']
  have hk_lim (k : ℕ) (hk : 1 ≤ k) :
      Tendsto (fun n ↦ (aEvenOdK n k : ℝ) / M n) atTop
        (𝓝 ((k : ℝ) / (2 : ℝ) ^ (k - 1) * (Real.pi / 16))) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [hM] with n hMn; exact (mul_pos (by positivity) hMn).ne')).mp
      (aEvenOdK_asymp k hk)
    have h1 := h.mul_const ((k : ℝ) / (2 : ℝ) ^ (k - 1) * (Real.pi / 16))
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hM] with n hMn
    dsimp only [M, Pi.div_apply]
    have hc : (k : ℝ) / (2 : ℝ) ^ (k - 1) * (Real.pi / 16) ≠ 0 := by positivity
    have hne : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (n : ℝ) ^ ((3 : ℝ) / 2) ≠ 0 :=
      hMn.ne'
    field_simp [hne, hc]
  have hmain : (fun n : ℕ ↦ (aEvenOd n : ℝ)) ~[atTop] (fun n ↦ (Real.pi / 4) * M n) := by
    refine isEquivalent_of_sandwich (L := Real.pi / 4) (by positivity) hM fun ε hε ↦ ?_
    have ht1 : Tendsto (fun K : ℕ ↦ (Real.pi / 16) * (((K : ℝ) + 2) / (2 : ℝ) ^ (K - 1)))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun K : ℕ ↦ (Real.pi / 16) * (36 * (3 / 4 : ℝ) ^ K)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
          (by norm_num) (by norm_num)).const_mul 36).const_mul (Real.pi / 16)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      rw [Real.norm_of_nonneg (by positivity)]
      have hbern : 1 + (K : ℝ) * (1 / 2 : ℝ) ≤ (1 + 1 / 2 : ℝ) ^ K :=
        one_add_mul_le_pow (by norm_num) K
      have hK2 : (K : ℝ) + 2 ≤ 18 * (3 / 2 : ℝ) ^ K := by
        have h1 : (1 + 1 / 2 : ℝ) = 3 / 2 := by norm_num
        have hge : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        rw [h1] at hbern; linarith
      have hpow : (2 : ℝ) ^ (K - 1) = (2 : ℝ) ^ K / 2 := by
        rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel hK]
      rw [hpow, div_div_eq_mul_div]
      have hle' : ((K : ℝ) + 2) * 2 / (2 : ℝ) ^ K ≤ 36 * (3 / 4 : ℝ) ^ K := by
        calc ((K : ℝ) + 2) * 2 / (2 : ℝ) ^ K
            ≤ (18 * (3 / 2 : ℝ) ^ K) * 2 / (2 : ℝ) ^ K := by gcongr
          _ = 36 * ((3 / 2 : ℝ) ^ K / (2 : ℝ) ^ K) := by ring
          _ = 36 * (3 / 4 : ℝ) ^ K := by rw [← div_pow]; norm_num
      gcongr
    have ht2 : Tendsto (fun K : ℕ ↦ (72 * (5 / 6 : ℝ) ^ (K + 1)) * (Real.pi / 2)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (5 / 6 : ℝ)) (by norm_num) (by norm_num)
      simpa using ((h.comp (tendsto_add_atTop_nat 1)).const_mul 72).mul_const (Real.pi / 2)
    obtain ⟨K, ⟨hK1, hK2⟩, hKge⟩ := (((ht1.eventually (Iio_mem_nhds hε)).and
      (ht2.eventually (Iio_mem_nhds hε))).and (Filter.eventually_ge_atTop 1)).exists
    set C : ℝ := 72 * (5 / 6 : ℝ) ^ (K + 1)
    let lo : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 K, (aEvenOdK n k : ℝ)
    let hi : ℕ → ℝ := fun n ↦ lo n + C * (noTwoWindow n : ℝ)
    let L₁ : ℝ := Real.pi / 4 - (Real.pi / 16) * (((K : ℝ) + 2) / (2 : ℝ) ^ (K - 1))
    have hlo_lim : Tendsto (fun n ↦ lo n / M n) atTop (𝓝 L₁) := by
      have h := tendsto_sum_finset (Finset.Icc 1 K) fun k hk ↦ hk_lim k (Finset.mem_Icc.mp hk).1
      rw [← Finset.sum_mul, sum_Icc_k_div_two_pow K hKge] at h
      have hv : (4 - ((K : ℝ) + 2) / (2 : ℝ) ^ (K - 1)) * (Real.pi / 16) = L₁ := by
        dsimp [L₁]; ring
      rw [hv] at h
      refine h.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [lo]; rw [Finset.sum_div]
    have hpos : 0 ≤ (Real.pi / 16) * (((K : ℝ) + 2) / (2 : ℝ) ^ (K - 1)) := by positivity
    refine ⟨L₁, L₁ + C * (Real.pi / 2), lo, hi, by dsimp [L₁]; linarith,
      by dsimp [L₁]; linarith, ?_, hlo_lim, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop K] with n hKn
      have hsum : (aEvenOd n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (aEvenOdK n k : ℝ) := by
        exact_mod_cast aEvenOd_eq_sum_aEvenOdK n
      rw [hsum, sum_Icc_split _ hKn]
      have htail0 : 0 ≤ ∑ k ∈ Finset.Icc (K + 1) n, (aEvenOdK n k : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have htail_le : ∑ k ∈ Finset.Icc (K + 1) n, (aEvenOdK n k : ℝ) ≤ C * (noTwoWindow n : ℝ) :=
        calc ∑ k ∈ Finset.Icc (K + 1) n, (aEvenOdK n k : ℝ)
            ≤ ∑ k ∈ Finset.Icc (K + 1) n,
                ((k : ℝ) * (1 / 2 : ℝ) ^ (k / 2) * (noTwoWindow n : ℝ)) :=
              Finset.sum_le_sum fun k hk ↦
                aEvenOdK_le_tail n k (by rw [Finset.mem_Icc] at hk; omega)
          _ = (∑ k ∈ Finset.Icc (K + 1) n, (k : ℝ) * (1 / 2 : ℝ) ^ (k / 2)) * (noTwoWindow n : ℝ) :=
              (Finset.sum_mul ..).symm
          _ ≤ (∑ k ∈ Finset.Icc (K + 1) n, 12 * (5 / 6 : ℝ) ^ k) * (noTwoWindow n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Finset.sum_le_sum fun k _ ↦ nat_mul_inv_two_pow_div_two_le k) (Nat.cast_nonneg _)
          _ = 12 * (∑ k ∈ Finset.Icc (K + 1) n, (5 / 6 : ℝ) ^ k) * (noTwoWindow n : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ 12 * ((5 / 6 : ℝ) ^ (K + 1) / (1 - 5 / 6)) * (noTwoWindow n : ℝ) := by
              gcongr; exact sum_Icc_pow_le (by norm_num) (by norm_num) K n
          _ = C * (noTwoWindow n : ℝ) := by dsimp [C]; ring
      exact ⟨by dsimp [lo]; linarith, by dsimp [hi, lo]; linarith⟩
    · refine (hlo_lim.add (hE_lim.const_mul C)).congr' (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [hi]; rw [add_div, mul_div_assoc]
  refine hmain.trans (EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun n ↦ ?_))
  dsimp [M]; ring

/-- Disproof of the stated asymptotic $\frac{e^{(\pi/2)\sqrt{n}}}{\sqrt{2}\,n}$ for $a^e_{od}(n)$:
the true asymptotic $\frac{\pi e^{\pi \sqrt{n/2}}}{4 n^{3/2}}$ grows faster by a factor of
$\frac{\pi\sqrt{2}}{4\sqrt{n}} \exp((\frac{\pi}{\sqrt{2}} - \frac{\pi}{2})\sqrt{n}) \to \infty$. -/
theorem aEvenOd_stated_asymp_false :
    ¬ (fun n : ℕ ↦ (aEvenOd n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (Real.pi / 2 * Real.sqrt (n : ℝ)) / (Real.sqrt 2 * (n : ℝ)) := by
  intro hfalse
  have hrel := aEvenOd_asymp.symm.trans hfalse
  have h1 : Tendsto (fun n : ℕ ↦
      (Real.pi * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2))) /
        (Real.exp (Real.pi / 2 * Real.sqrt (n : ℝ)) / (Real.sqrt 2 * (n : ℝ))))
      atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_pos (Real.exp_pos _) (by positivity)).ne')).mp hrel
    exact h
  set α : ℝ := Real.pi / Real.sqrt 2 - Real.pi / 2
  have hα : 0 < α := by
    have hs2 : Real.sqrt 2 < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
      rw [h4]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hlt : Real.pi / 2 < Real.pi / Real.sqrt 2 :=
      div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.mpr two_pos) hs2
    dsimp [α]; linarith
  have hinf : Tendsto (fun n : ℕ ↦
      (Real.pi * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2))) /
        (Real.exp (Real.pi / 2 * Real.sqrt (n : ℝ)) / (Real.sqrt 2 * (n : ℝ))))
      atTop atTop := by
    have hquad : Tendsto (fun n : ℕ ↦ (Real.pi * Real.sqrt 2 / 4) * (α ^ 2 / 2 * Real.sqrt (n : ℝ)))
        atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (Tendsto.const_mul_atTop (by positivity)
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_atTop_mono' atTop ?_ hquad
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hsq2 : Real.pi * Real.sqrt ((n : ℝ) / 2) - Real.pi / 2 * Real.sqrt (n : ℝ) =
        α * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_div hn0.le]
      dsimp [α]; ring
    have hexp_ge : α ^ 2 / 2 * (n : ℝ) ≤ Real.exp (α * Real.sqrt (n : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le hsn.le) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, zero_add] at h2
      have hsq : (α * Real.sqrt (n : ℝ)) ^ 2 = α ^ 2 * (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hn0.le]
      have h1pos : 0 ≤ 1 + α * Real.sqrt (n : ℝ) := by positivity
      linarith [show (α * Real.sqrt (n : ℝ)) ^ 2 / 2 = α ^ 2 / 2 * (n : ℝ) by rw [hsq]; ring]
    have hratio : (Real.pi * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) /
          (4 * (n : ℝ) ^ ((3 : ℝ) / 2))) /
        (Real.exp (Real.pi / 2 * Real.sqrt (n : ℝ)) / (Real.sqrt 2 * (n : ℝ))) =
        (Real.pi * Real.sqrt 2 / 4) * (Real.exp (α * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)) := by
      rw [h32, ← hsq2, Real.exp_sub]
      field_simp [hn0.ne', hsn.ne', (Real.exp_pos _).ne']
    rw [hratio]
    have hdiv : α ^ 2 / 2 * Real.sqrt (n : ℝ) ≤
        Real.exp (α * Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) := by
      rw [le_div_iff₀ hsn]
      calc α ^ 2 / 2 * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)
          = α ^ 2 / 2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = α ^ 2 / 2 * (n : ℝ) := by rw [Real.mul_self_sqrt hn0.le]
        _ ≤ Real.exp (α * Real.sqrt (n : ℝ)) := hexp_ge
    gcongr
  exact not_tendsto_atTop_of_tendsto_nhds h1 hinf

/-- **Theorem `\label{asymp2}` (Part 1)**:
$a^o_{od}(n) \sim \frac{e^{\pi \sqrt{n/2}}}{4\sqrt{2}\,n}$ as $n \to \infty$. -/
theorem aOddOd_asymp :
    (fun n : ℕ ↦ (aOddOd n : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ)) := by
  let M : ℕ → ℝ := fun n ↦
    Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * Real.sqrt 2 * (n : ℝ))
  have ho : (fun n : ℕ ↦ -(aEvenOd n : ℝ)) =o[atTop] M := by
    have hM2 : (fun n : ℕ ↦
        Real.pi * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 2)) / (4 * (n : ℝ) ^ ((3 : ℝ) / 2)))
        =o[atTop] M := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have h0 : Tendsto (fun n : ℕ ↦ Real.pi * Real.sqrt 2 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        refine h0.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
        have h32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        dsimp [M]
        rw [h32]
        field_simp [hn0.ne', hsn.ne', (Real.exp_pos _).ne']
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
        have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        exact absurd h0 (div_pos (Real.exp_pos _) (by positivity)).ne'
    exact (aEvenOd_asymp.isBigO.trans_isLittleO hM2).neg_left
  have hadd := pOd_asymp.add_isLittleO ho
  refine hadd.congr_left ?_
  filter_upwards with n
  dsimp only [Pi.add_apply]
  have hsum : (aOddOd n : ℝ) + (aEvenOd n : ℝ) = (pOd n : ℝ) := by
    exact_mod_cast aOddOd_add_aEvenOd n
  linarith

end Papers.arxiv_2603_13915
