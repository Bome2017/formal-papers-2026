module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Min Tang,
"Minimal asymptotic g-adic bases from arbitrary partitions", arXiv:2610.23152v1,
https://arxiv.org/abs/2610.23152v1. Original paper copyright (c) 2026 Min Tang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.AsymptoticBasis.Basic
public import PaperLib.NumberTheory.AsymptoticBasis.Radix

/-!
# Asymptotic Density One of Unique-Representation Integers for Partitioned g-Adic Bases

For integers `g > h ≥ 2` and a partition `ℕ = W_1 ⊔ ⋯ ⊔ W_h` into infinite sets, let
`A = ⋃ i, A_g(W i)` be the associated `g`-adic digit-support union and let `U` denote the set of
natural numbers that attain the maximal base-`g` digit `g - 1` at least once in every part `W j`.
This module proves that every `n ∈ U` has a unique unordered `h`-fold additive representation in `A`
and that `U` has asymptotic natural density `1` (`U(x) / x → 1` as `x → ∞`).

## Main declarations

- `Papers.arxiv_2610_23152.gadicFullMaxDigitSet`,
  `Papers.arxiv_2610_23152.gadicFullMaxDigitSet_def`,
  `Papers.arxiv_2610_23152.mem_gadicFullMaxDigitSet_iff`,
  `Papers.arxiv_2610_23152.zero_notMem_gadicFullMaxDigitSet`:
  the full maximal-digit marker set
  `U = {n : ℕ | ∀ j, ∃ r ∈ W j, Nat.radixDigit g r n = g - 1}` and its basic membership properties.
- `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_of_mem_gadicFullMaxDigitSet`:
  for `1 ≤ h < g` and any partition `W : Fin h → Set ℕ` of `ℕ`, every
  `n ∈ gadicFullMaxDigitSet g W` satisfies
  `(⋃ i, Nat.gadicSet g (W i)).unorderedAddRepCount h n = 1`.
- `Papers.arxiv_2610_23152.tendsto_posRealCount_gadicFullMaxDigitSet_div`:
  for `g ≥ 2` and any family `W : Fin h → Set ℕ` of infinite sets,
  `((gadicFullMaxDigitSet g W).posRealCount x : ℝ) / x → 1` as `x → ∞`.
- `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_and_tendsto_gadicFullMaxDigitSet`:
  combined unique-representation and asymptotic-density-one theorem under `2 ≤ h < g` for a
  partition of `ℕ` into `h` infinite sets.

## Source correspondence

- `Tang261016.tex` (`arXiv:2610.23152v1`):
  - Corollary 1.3 and Section 4 (Eqs. (4.1)–(4.2)):
    `Papers.arxiv_2610_23152.gadicFullMaxDigitSet`,
    `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_of_mem_gadicFullMaxDigitSet`,
    `Papers.arxiv_2610_23152.tendsto_posRealCount_gadicFullMaxDigitSet_div`,
    `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_and_tendsto_gadicFullMaxDigitSet`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23152

open scoped Pointwise Topology

/-! ### 1. Full Maximal-Digit Marker Set -/

/-- The set `U` of natural numbers whose base-`g` expansion contains the maximal digit `g - 1` at
some position in `W j` for every part `j : Fin h`. -/
def gadicFullMaxDigitSet (g : ℕ) {h : ℕ} (W : Fin h → Set ℕ) : Set ℕ :=
  {n : ℕ | ∀ j, ∃ r ∈ W j, Nat.radixDigit g r n = g - 1}

/-- Definitional equality for `Papers.arxiv_2610_23152.gadicFullMaxDigitSet`. -/
theorem gadicFullMaxDigitSet_def (g : ℕ) {h : ℕ} (W : Fin h → Set ℕ) :
    gadicFullMaxDigitSet g W = {n : ℕ | ∀ j, ∃ r ∈ W j, Nat.radixDigit g r n = g - 1} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2610_23152.gadicFullMaxDigitSet`. -/
@[simp, grind =]
theorem mem_gadicFullMaxDigitSet_iff {g h : ℕ} {W : Fin h → Set ℕ} {n : ℕ} :
    n ∈ gadicFullMaxDigitSet g W ↔ ∀ j, ∃ r ∈ W j, Nat.radixDigit g r n = g - 1 :=
  Iff.rfl

/-- For `g ≥ 2` and `h ≥ 1`, `0` does not belong to `gadicFullMaxDigitSet g W`. -/
theorem zero_notMem_gadicFullMaxDigitSet {g h : ℕ} (hg : 2 ≤ g) (hh : 1 ≤ h)
    (W : Fin h → Set ℕ) : 0 ∉ gadicFullMaxDigitSet g W := by
  rw [mem_gadicFullMaxDigitSet_iff]
  intro h0
  obtain ⟨r, _, hr⟩ := h0 ⟨0, hh⟩
  rw [Nat.radixDigit_zero] at hr
  omega

/-! ### 2. Unique Additive Representation on `gadicFullMaxDigitSet` -/

/-- If `1 ≤ h < g` and `W : Fin h → Set ℕ` partitions `ℕ`, then every integer
`n ∈ gadicFullMaxDigitSet g W` has a unique unordered `h`-fold additive representation in
`⋃ i, Nat.gadicSet g (W i)`. -/
theorem unorderedAddRepCount_eq_one_of_mem_gadicFullMaxDigitSet {g h : ℕ} (hh : 1 ≤ h)
    (hgh : h < g) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ) {n : ℕ} (hn : n ∈ gadicFullMaxDigitSet g W) :
    (⋃ i, Nat.gadicSet g (W i)).unorderedAddRepCount h n = 1 := by
  classical
  have hg : 2 ≤ g := lt_of_le_of_lt hh hgh
  rw [mem_gadicFullMaxDigitSet_iff] at hn
  choose t htW htd using hn
  let F : Fin h → Finset ℕ := fun j ↦ (Finset.range (n + 1)).filter (· ∈ W j)
  let b : Fin h → ℕ := fun j ↦ ∑ r ∈ F j, Nat.radixDigit g r n * g ^ r
  have hb_digit : ∀ (j : Fin h) (r : ℕ),
      Nat.radixDigit g r (b j) = if r ∈ W j then Nat.radixDigit g r n else 0 := by
    intro j r
    have hd_lt : ∀ f ∈ F j, Nat.radixDigit g f n < g :=
      fun f _ ↦ Nat.radixDigit_lt (by omega) f n
    rw [Nat.radixDigit_sum_finset hg (F j) hd_lt r]
    by_cases hrW : r ∈ W j
    · rw [ite_eq_left hrW]
      by_cases hrn : r < n + 1
      · have hrF : r ∈ F j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, hrW⟩
        rw [ite_eq_left hrF]
      · have hrF : r ∉ F j :=
          fun hmem ↦ hrn (Finset.mem_range.mp (Finset.mem_of_mem_filter r hmem))
        rw [ite_eq_right hrF]
        have hn_lt : n < g ^ r := by
          have h1 : n < g ^ n := Nat.lt_pow_self (by omega)
          have h2 : g ^ n ≤ g ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          exact lt_of_lt_of_le h1 h2
        exact (Nat.radixDigit_of_lt_pow hn_lt).symm
    · have hrF : r ∉ F j := fun hmem ↦ hrW (Finset.mem_filter.mp hmem).2
      rw [ite_eq_right hrF, ite_eq_right hrW]
  have hb_mem : ∀ j, b j ∈ Nat.gadicSet g (W j) := by
    intro j
    rw [Nat.mem_gadicSet_iff hg]
    refine ⟨?_, fun r hr_ne ↦ ?_⟩
    · by_contra hb0
      have hb_zero : b j = 0 := Nat.eq_zero_of_not_pos hb0
      have hd0 : Nat.radixDigit g (t j) (b j) = 0 := by rw [hb_zero, Nat.radixDigit_zero]
      rw [hb_digit j (t j), ite_eq_left (htW j), htd j] at hd0
      omega
    · by_contra hrW
      rw [hb_digit j r, ite_eq_right hrW] at hr_ne
      exact hr_ne rfl
  have hpart : ∀ s : ℕ, ∃ j₀ : Fin h, s ∈ W j₀ := by
    intro s
    have hs : s ∈ ⋃ i, W i := hcov.symm ▸ Set.mem_univ s
    exact Set.mem_iUnion.mp hs
  have hb_col_sum : ∀ s : ℕ, ∑ j, Nat.radixDigit g s (b j) = Nat.radixDigit g s n := by
    intro s
    obtain ⟨j₀, hsW⟩ := hpart s
    rw [Finset.sum_eq_single j₀]
    · rw [hb_digit j₀ s, ite_eq_left hsW]
    · intro j _ hne
      have hsnot : s ∉ W j := Set.disjoint_left.mp (hdisj hne.symm) hsW
      rw [hb_digit j s, ite_eq_right hsnot]
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  have hb_sum : ∑ j, b j = n := by
    refine Nat.eq_of_forall_radixDigit_eq hg fun r ↦ ?_
    rw [Nat.radixDigit_fin_sum_of_sum_lt hg
      (fun s ↦ (hb_col_sum s).trans_lt (Nat.radixDigit_lt (by omega) s n)) r, hb_col_sum r]
  let A : Set ℕ := ⋃ i, Nat.gadicSet g (W i)
  have hbA : ∀ j, b j ∈ A := fun j ↦ Set.mem_iUnion.mpr ⟨j, hb_mem j⟩
  refine Set.unorderedAddRepCount_eq_one_of_perm_unique b hbA hb_sum ?_
  intro x hxA hxsum
  let idx : Fin h → Fin h :=
    fun p ↦ (Nat.existsUnique_mem_gadicSet_of_mem_iUnion hg hdisj (hxA p)).choose
  have hidx : ∀ p, x p ∈ Nat.gadicSet g (W (idx p)) :=
    fun p ↦ (Nat.existsUnique_mem_gadicSet_of_mem_iUnion hg hdisj (hxA p)).choose_spec.1
  have hsurj : Function.Surjective idx := by
    intro j
    by_contra hmiss
    push Not at hmiss
    have hd_zero : ∀ p, Nat.radixDigit g (t j) (x p) = 0 := by
      intro p
      have hnotW : t j ∉ W (idx p) :=
        Set.disjoint_left.mp (hdisj (hmiss p).symm) (htW j)
      exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hidx p) hnotW
    have hsum_zero : ∑ p, Nat.radixDigit g (t j) (x p) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ hd_zero p
    have hcarry_eq := Nat.sum_radixDigit_add_multiRadixCarry hg x (t j)
    rw [hsum_zero, zero_add, hxsum, htd j] at hcarry_eq
    have hcarry_le := Nat.multiRadixCarry_le hg hh x (t j)
    omega
  let σ : Equiv.Perm (Fin h) := Equiv.ofBijective idx (Finite.surjective_iff_bijective.mp hsurj)
  have hσ_mem : ∀ p, x p ∈ Nat.gadicSet g (W (σ p)) := hidx
  have hx_col_lt : ∀ s : ℕ, ∑ p, Nat.radixDigit g s (x p) < g := by
    intro s
    obtain ⟨j₀, hsW⟩ := hpart s
    rw [Finset.sum_eq_single (σ.symm j₀)]
    · exact Nat.radixDigit_lt (by omega) s _
    · intro p _ hne
      have hσ_ne : σ p ≠ j₀ := fun heq ↦ hne (σ.symm_apply_eq.mpr heq.symm).symm
      have hsnot : s ∉ W (σ p) := Set.disjoint_left.mp (hdisj hσ_ne.symm) hsW
      exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hσ_mem p) hsnot
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hx_sum_digit : ∀ r : ℕ, ∑ p, Nat.radixDigit g r (x p) = Nat.radixDigit g r n := by
    intro r
    rw [← hxsum, Nat.radixDigit_fin_sum_of_sum_lt hg hx_col_lt r]
  refine ⟨σ, ?_⟩
  funext p
  rw [Function.comp_apply]
  refine Nat.eq_of_forall_radixDigit_eq hg fun r ↦ ?_
  by_cases hrW : r ∈ W (σ p)
  · have hcol_p : ∑ q, Nat.radixDigit g r (x q) = Nat.radixDigit g r (x p) := by
      rw [Finset.sum_eq_single p]
      · intro q _ hqp
        have hσ_ne : σ q ≠ σ p := σ.injective.ne hqp
        have hrnot : r ∉ W (σ q) := Set.disjoint_left.mp (hdisj hσ_ne.symm) hrW
        exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hσ_mem q) hrnot
      · intro hnot
        exact absurd (Finset.mem_univ p) hnot
    rw [← hcol_p, hx_sum_digit r, hb_digit (σ p) r, ite_eq_left hrW]
  · rw [Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hσ_mem p) hrW, hb_digit (σ p) r,
      ite_eq_right hrW]

/-! ### 3. Asymptotic Density One of `gadicFullMaxDigitSet` -/

private lemma ncard_iUnion_le_sum {ι : Type*} [Fintype ι] {S : ι → Set ℕ}
    (hfin : ∀ i, (S i).Finite) : (⋃ i, S i).ncard ≤ ∑ i, (S i).ncard := by
  classical
  let F : ι → Finset ℕ := fun i ↦ (hfin i).toFinset
  have hcard : ∀ i, (F i).card = (S i).ncard :=
    fun i ↦ (Set.ncard_eq_toFinset_card (S i) (hfin i)).symm
  have hset : ⋃ i, S i = ((Finset.univ.biUnion F : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [F, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ,
      Set.Finite.coe_toFinset]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, trivial, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [hset, Set.ncard_coe_finset]
  exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun i _ ↦ hcard i)

private lemma sub_posNatCount_gadicFullMaxDigitSet_le {g h : ℕ} (hg : 2 ≤ g)
    (W : Fin h → Set ℕ) (m : ℕ) :
    (((g ^ m - 1) - (gadicFullMaxDigitSet g W).posNatCount (g ^ m - 1) : ℕ) : ℝ) ≤
      (g : ℝ) ^ m * ∑ j, (1 - 1 / (g : ℝ)) ^ (W j ∩ Set.Iio m).ncard := by
  let U : Set ℕ := gadicFullMaxDigitSet g W
  let C : Set ℕ := {k : ℕ | 1 ≤ k ∧ k ≤ g ^ m - 1 ∧ k ∉ U}
  let D : Fin h → Set ℕ :=
    fun j ↦ {k : ℕ | k < g ^ m ∧ ∀ r ∈ W j ∩ Set.Iio m, Nat.radixDigit g r k ≠ g - 1}
  have hD_fin : ∀ j, (D j).Finite :=
    fun j ↦ (Set.finite_Iio (g ^ m)).subset fun _ hk ↦ hk.1
  have hsub : C ⊆ ⋃ j, D j := by
    intro k hk
    obtain ⟨hk1, hkle, hkU⟩ := hk
    have hpow_pos : 0 < g ^ m := Nat.pow_pos (by omega)
    have hk_lt : k < g ^ m := by omega
    rw [mem_gadicFullMaxDigitSet_iff] at hkU
    push Not at hkU
    obtain ⟨j, hj⟩ := hkU
    exact Set.mem_iUnion.mpr ⟨j, hk_lt, fun r hr ↦ hj r hr.1⟩
  have hcompl_eq : (g ^ m - 1) - U.posNatCount (g ^ m - 1) = C.ncard := by
    have hadd := U.posNatCount_add_ncard_compl_Icc (g ^ m - 1)
    change U.posNatCount (g ^ m - 1) + C.ncard = g ^ m - 1 at hadd
    omega
  have hnat_le :
      (g ^ m - 1) - U.posNatCount (g ^ m - 1) ≤
        ∑ j, (g - 1) ^ (W j ∩ Set.Iio m).ncard * g ^ (m - (W j ∩ Set.Iio m).ncard) := by
    rw [hcompl_eq]
    calc
      C.ncard ≤ (⋃ j, D j).ncard := Set.ncard_le_ncard hsub (Set.finite_iUnion hD_fin)
      _ ≤ ∑ j, (D j).ncard := ncard_iUnion_le_sum hD_fin
      _ = ∑ j, (g - 1) ^ (W j ∩ Set.Iio m).ncard * g ^ (m - (W j ∩ Set.Iio m).ncard) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Nat.ncard_lt_pow_radixDigit_ne hg (by omega) (W j)
  have hcast_le :
      (((g ^ m - 1) - U.posNatCount (g ^ m - 1) : ℕ) : ℝ) ≤
        ∑ j, (((g - 1) ^ (W j ∩ Set.Iio m).ncard *
          g ^ (m - (W j ∩ Set.Iio m).ncard) : ℕ) : ℝ) := by
    exact_mod_cast hnat_le
  refine hcast_le.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let s : ℕ := (W j ∩ Set.Iio m).ncard
  have hs_le : s ≤ m := by
    have hsub_m : W j ∩ Set.Iio m ⊆ Set.Iio m := Set.inter_subset_right
    have hm_card : (Set.Iio m).ncard = m := by
      rw [← Finset.coe_range m, Set.ncard_coe_finset, Finset.card_range]
    exact (Set.ncard_le_ncard hsub_m (Set.finite_Iio m)).trans_eq hm_card
  have hg_ne : (g : ℝ) ≠ 0 := by positivity
  have hg_sub : ((g - 1 : ℕ) : ℝ) = (g : ℝ) * (1 - 1 / (g : ℝ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one, mul_sub, mul_one, mul_one_div_cancel hg_ne]
  push_cast
  rw [hg_sub, mul_pow]
  calc
    (g : ℝ) ^ s * (1 - 1 / (g : ℝ)) ^ s * (g : ℝ) ^ (m - s)
        = ((g : ℝ) ^ s * (g : ℝ) ^ (m - s)) * (1 - 1 / (g : ℝ)) ^ s := by ring
    _ = (g : ℝ) ^ (s + (m - s)) * (1 - 1 / (g : ℝ)) ^ s := by rw [← pow_add]
    _ = (g : ℝ) ^ m * (1 - 1 / (g : ℝ)) ^ s := by rw [Nat.add_sub_of_le hs_le]

private lemma tendsto_ncard_inter_Iio_atTop {S : Set ℕ} (hS : S.Infinite) :
    Filter.Tendsto (fun m : ℕ ↦ (S ∩ Set.Iio m).ncard) Filter.atTop Filter.atTop := by
  have hpos := Set.tendsto_posNatCount_atTop_of_infinite hS
  have hsub1 : Filter.Tendsto (fun m : ℕ ↦ m - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ by omega⟩
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (hpos.comp hsub1)
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  rw [Function.comp_apply, Set.posNatCount_def]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iio m).subset Set.inter_subset_right)
  intro k hk
  exact ⟨hk.1, Nat.lt_of_le_pred hm hk.2.2⟩

private lemma tendsto_natFloor_div_self :
    Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
  have hlo : Filter.Tendsto (fun x : ℝ ↦ 1 - x⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlt : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    calc
      1 - x⁻¹ = (x - 1) / x := by field_simp
      _ ≤ (⌊x⌋₊ : ℝ) / x := div_le_div_of_nonneg_right hlt.le hx0.le
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    calc
      (⌊x⌋₊ : ℝ) / x ≤ x / x := div_le_div_of_nonneg_right (Nat.floor_le hx0.le) hx0.le
      _ = 1 := div_self hx0.ne'

/-- For `g ≥ 2` and any family `W : Fin h → Set ℕ` of infinite sets, the full maximal-digit set
`gadicFullMaxDigitSet g W` has asymptotic density `1`. -/
theorem tendsto_posRealCount_gadicFullMaxDigitSet_div {g h : ℕ} (hg : 2 ≤ g) {W : Fin h → Set ℕ}
    (hinf : ∀ j, (W j).Infinite) :
    Filter.Tendsto (fun x : ℝ ↦ ((gadicFullMaxDigitSet g W).posRealCount x : ℝ) / x)
      Filter.atTop (nhds 1) := by
  let U : Set ℕ := gadicFullMaxDigitSet g W
  let m : ℝ → ℕ := fun x ↦ Nat.log g ⌊x⌋₊ + 1
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨((g ^ K : ℕ) : ℝ), fun x hx ↦ ?_⟩
    have hfloor : g ^ K ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hlog : K ≤ Nat.log g ⌊x⌋₊ := Nat.le_log_of_pow_le (by omega) hfloor
    dsimp [m]
    omega
  let r : ℝ := 1 - 1 / (g : ℝ)
  have hr0 : 0 ≤ r := by
    have hg2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    have hinv : 1 / (g : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hr1 : r < 1 := by
    have hpos : 0 < 1 / (g : ℝ) := by positivity
    linarith
  have hsum_zero :
      Filter.Tendsto (fun x : ℝ ↦ (g : ℝ) * ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard)
        Filter.atTop (nhds 0) := by
    have hterm : ∀ j : Fin h,
        Filter.Tendsto (fun x : ℝ ↦ r ^ (W j ∩ Set.Iio (m x)).ncard) Filter.atTop (nhds 0) :=
      fun j ↦ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
        ((tendsto_ncard_inter_Iio_atTop (hinf j)).comp hm_atTop)
    have hsum :
        Filter.Tendsto (fun x : ℝ ↦ ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard)
          Filter.atTop (nhds 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
    simpa using hsum.const_mul (g : ℝ)
  have herr_zero :
      Filter.Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) - (U.posRealCount x : ℝ)) / x)
        Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ))) hsum_zero ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have hle : (U.posRealCount x : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast U.posRealCount_le_natFloor hx0
      exact div_nonneg (sub_nonneg.mpr hle) hx0
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hfloor_lt : ⌊x⌋₊ < g ^ m x := Nat.lt_pow_succ_log_self (by omega) ⌊x⌋₊
      have hfloor_le : ⌊x⌋₊ ≤ g ^ m x - 1 := by omega
      have h1_le_floor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
      have hpow_le : ((g ^ Nat.log g ⌊x⌋₊ : ℕ) : ℝ) ≤ x := by
        have h1 : g ^ Nat.log g ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self g (by omega)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx0.le)
      have hgm_div : (g : ℝ) ^ m x / x ≤ (g : ℝ) := by
        rw [div_le_iff₀ hx0]
        dsimp [m]
        rw [pow_succ, mul_comm]
        have hcast : ((g ^ Nat.log g ⌊x⌋₊ : ℕ) : ℝ) = (g : ℝ) ^ Nat.log g ⌊x⌋₊ := by
          push_cast
          rfl
        rw [← hcast]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hcompl_mono :
          ⌊x⌋₊ - U.posRealCount x ≤ (g ^ m x - 1) - U.posNatCount (g ^ m x - 1) := by
        rw [U.posRealCount_eq_posNatCount_floor hx0.le]
        have h1 := U.posNatCount_add_ncard_compl_Icc ⌊x⌋₊
        have h2 := U.posNatCount_add_ncard_compl_Icc (g ^ m x - 1)
        have hncard_le :
            {k : ℕ | 1 ≤ k ∧ k ≤ ⌊x⌋₊ ∧ k ∉ U}.ncard ≤
              {k : ℕ | 1 ≤ k ∧ k ≤ g ^ m x - 1 ∧ k ∉ U}.ncard := by
          refine Set.ncard_le_ncard (fun k hk ↦ ⟨hk.1, hk.2.1.trans hfloor_le, hk.2.2⟩) ?_
          exact (Set.finite_Icc 1 (g ^ m x - 1)).subset fun k hk ↦ ⟨hk.1, hk.2.1⟩
        omega
      have hsub_cast :
          (⌊x⌋₊ : ℝ) - (U.posRealCount x : ℝ) = ((⌊x⌋₊ - U.posRealCount x : ℕ) : ℝ) :=
        (Nat.cast_sub (U.posRealCount_le_natFloor hx0.le)).symm
      have hstep1 :
          ((⌊x⌋₊ - U.posRealCount x : ℕ) : ℝ) ≤
            (g : ℝ) ^ m x * ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard :=
        (Nat.cast_le.mpr hcompl_mono).trans (sub_posNatCount_gadicFullMaxDigitSet_le hg W (m x))
      have hsum_nonneg : 0 ≤ ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr0 _
      calc
        ((⌊x⌋₊ : ℝ) - (U.posRealCount x : ℝ)) / x
            = ((⌊x⌋₊ - U.posRealCount x : ℕ) : ℝ) / x := by rw [hsub_cast]
        _ ≤ ((g : ℝ) ^ m x * ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard) / x :=
              div_le_div_of_nonneg_right hstep1 hx0.le
        _ = ((g : ℝ) ^ m x / x) * ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard :=
              mul_div_right_comm _ _ _
        _ ≤ (g : ℝ) * ∑ j, r ^ (W j ∩ Set.Iio (m x)).ncard :=
              mul_le_mul_of_nonneg_right hgm_div hsum_nonneg
  have hdiff :
      Filter.Tendsto
        (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x - ((⌊x⌋₊ : ℝ) - (U.posRealCount x : ℝ)) / x)
        Filter.atTop (nhds 1) := by
    simpa using tendsto_natFloor_div_self.sub herr_zero
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  ring

/-! ### 4. Combined Unique-Representation and Density-One Theorem -/

/-- For integers `2 ≤ h < g` and any partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets,
every `n ∈ gadicFullMaxDigitSet g W` has a unique unordered `h`-fold additive representation in
`⋃ i, Nat.gadicSet g (W i)`, and `gadicFullMaxDigitSet g W` has asymptotic density `1`. -/
theorem unorderedAddRepCount_eq_one_and_tendsto_gadicFullMaxDigitSet {g h : ℕ} (hh : 2 ≤ h)
    (hgh : h < g) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) :
    (∀ n ∈ gadicFullMaxDigitSet g W,
      (⋃ i, Nat.gadicSet g (W i)).unorderedAddRepCount h n = 1) ∧
      Filter.Tendsto (fun x : ℝ ↦ ((gadicFullMaxDigitSet g W).posRealCount x : ℝ) / x)
        Filter.atTop (nhds 1) := by
  have hh1 : 1 ≤ h := Nat.le_of_succ_le hh
  have hg : 2 ≤ g := Nat.le_of_lt (lt_of_le_of_lt hh hgh)
  exact ⟨fun _ hn ↦ unorderedAddRepCount_eq_one_of_mem_gadicFullMaxDigitSet hh1 hgh hdisj hcov hn,
    tendsto_posRealCount_gadicFullMaxDigitSet_div hg hinf⟩

end Papers.arxiv_2610_23152

end
