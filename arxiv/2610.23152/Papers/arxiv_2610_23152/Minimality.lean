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

import PaperLib.NumberTheory.AsymptoticBasis.Gadic

/-!
# Minimal Asymptotic g-Adic Bases from Arbitrary Partitions into Infinite Sets

For integers `g > h ≥ 2` and any partition `ℕ = W_1 ⊔ ⋯ ⊔ W_h` into infinite sets, let
`A = ⋃ i, A_g(W i)` be the associated `g`-adic digit-support union. This module develops a
reusable marker-summand uniqueness engine for base-`g` digit partitions, constructs the family of
high-marker summands associated with any `a ∈ A`, proves that `A` is a minimal asymptotic additive
basis of order `h` with infinitely many unique-representation elements in every essential sumset
`E_a`, and instantiates the main theorem on a concrete non-periodic lacunary 2-partition of `ℕ`.

## Main declarations

- `Papers.arxiv_2610_23152.radixDigit_fin_sum_eq_of_mem_gadicSet`:
  carry-free base-`g` digit additivity and componentwise digit projection for sums `∑ j, b j` with
  `b j ∈ Nat.gadicSet g (W j)` over pairwise disjoint digit-position sets `W`.
- `Papers.arxiv_2610_23152.exists_perm_eq_of_gadic_markers`,
  `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_of_gadic_markers`,
  `Papers.arxiv_2610_23152.mem_essentialSumset_of_gadic_markers`:
  coordinate-permutation uniqueness, unique unordered `h`-fold representation count, and essential
  sumset membership for any tuple `b : Fin h → ℕ` with `b j ∈ Nat.gadicSet g (W j)` carrying
  low-digit saturation below `k` and maximal-digit markers `t j ∈ W j` (`j ≠ i`) under `2 ≤ h < g`.
- `Papers.arxiv_2610_23152.gadicMarkerSummand`,
  `Papers.arxiv_2610_23152.gadicMarkerSummand_def`,
  `Papers.arxiv_2610_23152.radixDigit_gadicMarkerSummand`,
  `Papers.arxiv_2610_23152.gadicMarkerSummand_mem_gadicSet`,
  `Papers.arxiv_2610_23152.gadicMarkerSummand_strictMono`:
  the marker summand `(g - 1) * (g ^ t + ∑ r ∈ (Iio k ∩ S), g ^ r)`, its base-`g` digit evaluation,
  membership in `Nat.gadicSet g S`, and strict monotonicity in `t`.
- `Papers.arxiv_2610_23152.infinite_essentialSumset_inter_unorderedAddRepCount_eq_one`,
  `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet`,
  `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_and_infinite_unique_rep`:
  infinitely many `n ∈ E_a` with `R_h(n; A) = 1` for every `a ∈ A` and minimality of `A` as an
  asymptotic additive basis of order `h` whenever `2 ≤ h < g` and `W` partitions `ℕ` into `h`
  infinite sets.
- `Papers.arxiv_2610_23152.lacunaryTwoPartition`,
  `Papers.arxiv_2610_23152.lacunaryTwoPartition_def`,
  `Papers.arxiv_2610_23152.lacunaryTwoPartition_zero`,
  `Papers.arxiv_2610_23152.lacunaryTwoPartition_one`,
  `Papers.arxiv_2610_23152.pairwise_disjoint_lacunaryTwoPartition`,
  `Papers.arxiv_2610_23152.iUnion_lacunaryTwoPartition`,
  `Papers.arxiv_2610_23152.infinite_lacunaryTwoPartition`,
  `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_lacunaryTwoPartition`:
  concrete non-periodic witness partitioning `ℕ` into `{2 ^ r | r : ℕ}` and its
  complement, yielding a minimal asymptotic additive basis of order `2` for every `g ≥ 3`.

## Source correspondence

- `Tang261016.tex` (`arXiv:2610.23152v1`):
  - Section 3, Eqs. (3.2) and (3.5):
    `Papers.arxiv_2610_23152.radixDigit_fin_sum_eq_of_mem_gadicSet`.
  - Section 3, Eqs. (3.8) and (3.11):
    `Papers.arxiv_2610_23152.exists_perm_eq_of_gadic_markers`,
    `Papers.arxiv_2610_23152.unorderedAddRepCount_eq_one_of_gadic_markers`,
    `Papers.arxiv_2610_23152.mem_essentialSumset_of_gadic_markers`.
  - Section 3, Eq. (3.1):
    `Papers.arxiv_2610_23152.gadicMarkerSummand`,
    `Papers.arxiv_2610_23152.gadicMarkerSummand_def`,
    `Papers.arxiv_2610_23152.radixDigit_gadicMarkerSummand`,
    `Papers.arxiv_2610_23152.gadicMarkerSummand_mem_gadicSet`,
    `Papers.arxiv_2610_23152.gadicMarkerSummand_strictMono`.
  - Theorem 1.1:
    `Papers.arxiv_2610_23152.infinite_essentialSumset_inter_unorderedAddRepCount_eq_one`,
    `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet`,
    `Papers.arxiv_2610_23152.isMinimalAsymptoticAddBasisOfOrder_and_infinite_unique_rep`.
-/

@[expose] public section

namespace Papers.arxiv_2610_23152

/-! ### 1. Reusable Marker Uniqueness Engine -/

/-- If `W : Fin h → Set ℕ` is pairwise disjoint and each `b j` belongs to `Nat.gadicSet g (W j)`
(`g ≥ 2`), then every columnwise base-`g` digit sum `∑ j, Nat.radixDigit g r (b j)` is strictly
less than `g`, the base-`g` digits of `∑ j, b j` add without carries, and at every `r ∈ W j` the
`r`-th base-`g` digit of `∑ q, b q` coincides with that of `b j`. -/
theorem radixDigit_fin_sum_eq_of_mem_gadicSet {g h : ℕ} (hg : 2 ≤ g) {W : Fin h → Set ℕ}
    (hdisj : Pairwise (Function.onFun Disjoint W)) {b : Fin h → ℕ}
    (hb : ∀ j, b j ∈ Nat.gadicSet g (W j)) :
    (∀ r, ∑ j, Nat.radixDigit g r (b j) < g) ∧
      (∀ r, Nat.radixDigit g r (∑ j, b j) = ∑ j, Nat.radixDigit g r (b j)) ∧
      (∀ j, ∀ r ∈ W j, Nat.radixDigit g r (∑ q, b q) = Nat.radixDigit g r (b j)) := by
  have hcol_single : ∀ j, ∀ r ∈ W j, ∑ q, Nat.radixDigit g r (b q) = Nat.radixDigit g r (b j) := by
    intro j r hrW
    rw [Finset.sum_eq_single j]
    · intro q _ hqj
      have hrnot : r ∉ W q := Set.disjoint_left.mp (hdisj hqj.symm) hrW
      exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hb q) hrnot
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hcol_lt : ∀ r, ∑ j, Nat.radixDigit g r (b j) < g := by
    intro r
    by_cases hex : ∃ j, r ∈ W j
    · obtain ⟨j, hrW⟩ := hex
      rw [hcol_single j r hrW]
      exact Nat.radixDigit_lt (by omega) r (b j)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hb j) (hex j)]
      omega
  have hsum_dig : ∀ r, Nat.radixDigit g r (∑ j, b j) = ∑ j, Nat.radixDigit g r (b j) :=
    Nat.radixDigit_fin_sum_of_sum_lt hg hcol_lt
  exact ⟨hcol_lt, hsum_dig, fun j r hrW ↦ (hsum_dig r).trans (hcol_single j r hrW)⟩

/-- Coordinate-permutation uniqueness for partitioned `g`-adic sums under `2 ≤ h < g`: if `b j`
lies in `Nat.gadicSet g (W j)`, `b i` has first nonzero base-`g` digit at `k`, each `b j` (`j ≠ i`)
has maximal base-`g` digit `g - 1` on `W j ∩ [0, k)` and at a marker position `t j ∈ W j`, then
every `h`-tuple `x` in `⋃ j, Nat.gadicSet g (W j)` summing to `∑ j, b j` is a permutation of `b`. -/
theorem exists_perm_eq_of_gadic_markers {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ j, W j = Set.univ) {i : Fin h} {b : Fin h → ℕ} {k : ℕ} {t : Fin h → ℕ}
    (hb : ∀ j, b j ∈ Nat.gadicSet g (W j))
    (hk_pos : 0 < Nat.radixDigit g k (b i))
    (hk_low : ∀ r < k, Nat.radixDigit g r (b i) = 0)
    (hb_low : ∀ j, j ≠ i → ∀ r ∈ W j, r < k → Nat.radixDigit g r (b j) = g - 1)
    (ht_mem : ∀ j, j ≠ i → t j ∈ W j)
    (ht_dig : ∀ j, j ≠ i → Nat.radixDigit g (t j) (b j) = g - 1)
    {x : Fin h → ℕ} (hxA : ∀ p, x p ∈ ⋃ j, Nat.gadicSet g (W j))
    (hxsum : ∑ p, x p = ∑ j, b j) :
    ∃ σ : Equiv.Perm (Fin h), x = b ∘ σ := by
  classical
  have hh1 : 1 ≤ h := by omega
  have hg : 2 ≤ g := by omega
  obtain ⟨_, _, hb_part_dig⟩ := radixDigit_fin_sum_eq_of_mem_gadicSet hg hdisj hb
  have hk_mem : k ∈ W i := ((Nat.mem_gadicSet_iff hg).mp (hb i)).2 k (Nat.ne_of_gt hk_pos)
  let idx : Fin h → Fin h :=
    fun p ↦ (Nat.existsUnique_mem_gadicSet_of_mem_iUnion hg hdisj (hxA p)).choose
  have hidx : ∀ p, x p ∈ Nat.gadicSet g (W (idx p)) :=
    fun p ↦ (Nat.existsUnique_mem_gadicSet_of_mem_iUnion hg hdisj (hxA p)).choose_spec.1
  let q : Fin h → ℕ := fun j ↦ (Finset.univ.filter fun p ↦ idx p = j).card
  have hmiss_of_eq_zero : ∀ j, q j = 0 → ∀ p, idx p ≠ j := by
    intro j hqj p hp
    have hpos : 0 < q j :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    omega
  have hcol_zero : ∀ j r, r ∈ W j → (∀ p, idx p ≠ j) → ∑ p, Nat.radixDigit g r (x p) = 0 := by
    intro j r hrW hmiss
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hidx p)
      (Set.disjoint_left.mp (hdisj (hmiss p).symm) hrW)
  have hq_sum : ∑ j, q j = h := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := idx) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [q] using hfib.symm
  have hq_pos_ne : ∀ j, j ≠ i → 1 ≤ q j := by
    intro j hji
    by_contra hq0
    have hmiss : ∀ p, idx p ≠ j := hmiss_of_eq_zero j (by omega)
    have hcarry_eq := Nat.sum_radixDigit_add_multiRadixCarry hg x (t j)
    have hndig : Nat.radixDigit g (t j) (∑ s, b s) = g - 1 :=
      (hb_part_dig j (t j) (ht_mem j hji)).trans (ht_dig j hji)
    rw [hcol_zero j (t j) (ht_mem j hji) hmiss, zero_add, hxsum, hndig] at hcarry_eq
    have hcarry_le := Nat.multiRadixCarry_le hg hh1 x (t j)
    omega
  have hq_pos_i : 1 ≤ q i := by
    by_contra hqi_not
    have hqi0 : q i = 0 := by omega
    have hmiss_i : ∀ p, idx p ≠ i := hmiss_of_eq_zero i hqi0
    have hq_le_two : ∀ j, j ≠ i → q j ≤ 2 := by
      intro j hji
      have herase_i := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
      rw [hq_sum, hqi0, zero_add] at herase_i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have herase_j := Finset.add_sum_erase (Finset.univ.erase i) q hj_mem
      rw [herase_i] at herase_j
      have hrest_ge : h - 2 ≤ ∑ s ∈ (Finset.univ.erase i).erase j, q s := by
        calc
          h - 2 = ((Finset.univ.erase i).erase j).card := by
            rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
            omega
          _ = ∑ _s ∈ (Finset.univ.erase i).erase j, 1 := by simp
          _ ≤ ∑ s ∈ (Finset.univ.erase i).erase j, q s := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            exact hq_pos_ne s (Finset.mem_erase.mp (Finset.mem_of_mem_erase hs)).1
      omega
    have hcarry_zero : ∀ r ≤ k, Nat.multiRadixCarry g x r = 0 := by
      intro r
      induction r with
      | zero =>
        intro _
        exact Nat.multiRadixCarry_zero g x
      | succ r ih =>
        intro hrk
        have hr_lt : r < k := by omega
        have hcr : Nat.multiRadixCarry g x r = 0 := ih (by omega)
        have hpart_r : r ∈ ⋃ s, W s := hcov.symm ▸ Set.mem_univ r
        obtain ⟨j, hrj⟩ := Set.mem_iUnion.mp hpart_r
        have hcarry_eq := Nat.sum_radixDigit_add_multiRadixCarry hg x r
        rw [hcr, add_zero, hxsum] at hcarry_eq
        by_cases hji : j = i
        · subst hji
          have hndig : Nat.radixDigit g r (∑ s, b s) = 0 :=
            (hb_part_dig j r hrj).trans (hk_low r hr_lt)
          rw [hcol_zero j r hrj hmiss_i, hndig, zero_add] at hcarry_eq
          rcases Nat.mul_eq_zero.mp hcarry_eq.symm with hg0 | hc0
          · omega
          · exact hc0
        · have hcol_le : ∑ p, Nat.radixDigit g r (x p) ≤ 2 * (g - 1) := by
            have hsub_eq :
                ∑ p, Nat.radixDigit g r (x p) =
                  ∑ p ∈ Finset.univ.filter (fun p ↦ idx p = j), Nat.radixDigit g r (x p) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot ↦ ?_
              have hp_ne : idx p ≠ j := fun hpj ↦
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpj⟩)
              have hnotW : r ∉ W (idx p) := Set.disjoint_left.mp (hdisj hp_ne.symm) hrj
              exact Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hidx p) hnotW
            calc
              ∑ p, Nat.radixDigit g r (x p)
                  = ∑ p ∈ Finset.univ.filter (fun p ↦ idx p = j), Nat.radixDigit g r (x p) :=
                    hsub_eq
              _ ≤ ∑ _p ∈ Finset.univ.filter (fun p ↦ idx p = j), (g - 1) :=
                    Finset.sum_le_sum fun p _ ↦ Nat.radixDigit_le_pred (by omega) r (x p)
              _ = q j * (g - 1) := by simp [q]
              _ ≤ 2 * (g - 1) := Nat.mul_le_mul_right (g - 1) (hq_le_two j hji)
          have hndig : Nat.radixDigit g r (∑ s, b s) = g - 1 :=
            (hb_part_dig j r hrj).trans (hb_low j hji r hrj hr_lt)
          rw [hndig] at hcarry_eq
          by_contra hc_ne
          have hc_ge : g ≤ g * Nat.multiRadixCarry g x (r + 1) :=
            Nat.le_mul_of_pos_right g (Nat.pos_of_ne_zero hc_ne)
          omega
    have hck : Nat.multiRadixCarry g x k = 0 := hcarry_zero k le_rfl
    have hcarry_k := Nat.sum_radixDigit_add_multiRadixCarry hg x k
    rw [hcol_zero i k hk_mem hmiss_i, hck, add_zero, hxsum, hb_part_dig i k hk_mem] at hcarry_k
    omega
  have hsurj : Function.Surjective idx := by
    intro j
    have hq_pos : 0 < q j := by
      by_cases hji : j = i
      · subst hji
        exact hq_pos_i
      · exact hq_pos_ne j hji
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hq_pos
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  let σ : Equiv.Perm (Fin h) := Equiv.ofBijective idx (Finite.surjective_iff_bijective.mp hsurj)
  have hσ_mem : ∀ p, x p ∈ Nat.gadicSet g (W (σ p)) := hidx
  have hdisj_σ : Pairwise (Function.onFun Disjoint fun p ↦ W (σ p)) :=
    fun _ _ hpq ↦ hdisj (σ.injective.ne hpq)
  obtain ⟨_, _, hx_part_dig⟩ := radixDigit_fin_sum_eq_of_mem_gadicSet hg hdisj_σ hσ_mem
  refine ⟨σ, ?_⟩
  funext p
  rw [Function.comp_apply]
  refine Nat.eq_of_forall_radixDigit_eq hg fun r ↦ ?_
  by_cases hrW : r ∈ W (σ p)
  · rw [← hx_part_dig p r hrW, hxsum, hb_part_dig (σ p) r hrW]
  · rw [Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hσ_mem p) hrW,
      Nat.radixDigit_eq_zero_of_mem_gadicSet hg (hb (σ p)) hrW]

/-- Under the marker hypotheses of `exists_perm_eq_of_gadic_markers`, the sum `∑ j, b j` has
unordered `h`-fold additive representation count `1` in `⋃ j, Nat.gadicSet g (W j)`. -/
theorem unorderedAddRepCount_eq_one_of_gadic_markers {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ j, W j = Set.univ) {i : Fin h} {b : Fin h → ℕ} {k : ℕ} {t : Fin h → ℕ}
    (hb : ∀ j, b j ∈ Nat.gadicSet g (W j))
    (hk_pos : 0 < Nat.radixDigit g k (b i))
    (hk_low : ∀ r < k, Nat.radixDigit g r (b i) = 0)
    (hb_low : ∀ j, j ≠ i → ∀ r ∈ W j, r < k → Nat.radixDigit g r (b j) = g - 1)
    (ht_mem : ∀ j, j ≠ i → t j ∈ W j)
    (ht_dig : ∀ j, j ≠ i → Nat.radixDigit g (t j) (b j) = g - 1) :
    (⋃ j, Nat.gadicSet g (W j)).unorderedAddRepCount h (∑ j, b j) = 1 :=
  Set.unorderedAddRepCount_eq_one_of_perm_unique b (fun j ↦ Set.mem_iUnion.mpr ⟨j, hb j⟩) rfl
    fun _ hxA hxsum ↦
      exists_perm_eq_of_gadic_markers hh hgh hdisj hcov hb hk_pos hk_low hb_low ht_mem ht_dig
        hxA hxsum

/-- Under the marker hypotheses of `exists_perm_eq_of_gadic_markers`, the sum `∑ j, b j` belongs to
the essential sumset `(⋃ j, Nat.gadicSet g (W j)).essentialSumset h (b i)`. -/
theorem mem_essentialSumset_of_gadic_markers {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ j, W j = Set.univ) {i : Fin h} {b : Fin h → ℕ} {k : ℕ} {t : Fin h → ℕ}
    (hb : ∀ j, b j ∈ Nat.gadicSet g (W j))
    (hk_pos : 0 < Nat.radixDigit g k (b i))
    (hk_low : ∀ r < k, Nat.radixDigit g r (b i) = 0)
    (hb_low : ∀ j, j ≠ i → ∀ r ∈ W j, r < k → Nat.radixDigit g r (b j) = g - 1)
    (ht_mem : ∀ j, j ≠ i → t j ∈ W j)
    (ht_dig : ∀ j, j ≠ i → Nat.radixDigit g (t j) (b j) = g - 1) :
    ∑ j, b j ∈ (⋃ j, Nat.gadicSet g (W j)).essentialSumset h (b i) :=
  Set.mem_essentialSumset_of_perm_unique b (fun j ↦ Set.mem_iUnion.mpr ⟨j, hb j⟩) rfl
    (fun _ hxA hxsum ↦
      exists_perm_eq_of_gadic_markers hh hgh hdisj hcov hb hk_pos hk_low hb_low ht_mem ht_dig
        hxA hxsum) i

/-! ### 2. Marker Summand Construction -/

/-- For base `g`, low-digit threshold `k`, high marker position `t`, and digit-position set
`S : Set ℕ`, the marker summand `(g - 1) * (g ^ t + ∑ r ∈ (Iio k ∩ S), g ^ r)` placing maximal
base-`g` digits `g - 1` at `t` and at every `r ∈ S` below `k`. -/
noncomputable def gadicMarkerSummand (g k t : ℕ) (S : Set ℕ) : ℕ :=
  (g - 1) * (g ^ t + ∑ r ∈ ((Set.finite_Iio k).inter_of_left S).toFinset, g ^ r)

/-- Definitional formula for `Papers.arxiv_2610_23152.gadicMarkerSummand`. -/
theorem gadicMarkerSummand_def (g k t : ℕ) (S : Set ℕ) :
    gadicMarkerSummand g k t S =
      (g - 1) * (g ^ t + ∑ r ∈ ((Set.finite_Iio k).inter_of_left S).toFinset, g ^ r) :=
  rfl

/-- For `2 ≤ g` and `k ≤ t`, the `r`-th base-`g` digit of `gadicMarkerSummand g k t S` equals
`g - 1` when `r = t` or `r < k ∧ r ∈ S`, and `0` otherwise. -/
theorem radixDigit_gadicMarkerSummand {g k t : ℕ} (hg : 2 ≤ g) (hkt : k ≤ t) (S : Set ℕ)
    (r : ℕ) :
    Nat.radixDigit g r (gadicMarkerSummand g k t S) =
      @ite _ (r = t ∨ (r < k ∧ r ∈ S)) (Classical.propDecidable _) (g - 1) 0 := by
  classical
  let F₀ : Finset ℕ := ((Set.finite_Iio k).inter_of_left S).toFinset
  have hmem_F₀ : ∀ x, x ∈ F₀ ↔ x < k ∧ x ∈ S := by
    intro x
    simp [F₀]
  have ht_notMem : t ∉ F₀ := by
    rw [hmem_F₀]
    omega
  let F : Finset ℕ := insert t F₀
  have hsum_eq : gadicMarkerSummand g k t S = ∑ f ∈ F, (g - 1) * g ^ f := by
    rw [gadicMarkerSummand_def, Finset.sum_insert ht_notMem, mul_add, Finset.mul_sum]
  rw [hsum_eq, Nat.radixDigit_sum_finset hg F (fun _ _ ↦ by omega) r]
  have hmem_F : r ∈ F ↔ r = t ∨ (r < k ∧ r ∈ S) := by
    rw [Finset.mem_insert, hmem_F₀]
  by_cases hr : r = t ∨ (r < k ∧ r ∈ S)
  · rw [ite_eq_left (hmem_F.mpr hr), ite_eq_left hr]
  · rw [ite_eq_right (mt hmem_F.mp hr), ite_eq_right hr]

/-- For `2 ≤ g`, `k ≤ t`, and `t ∈ S`, the marker summand `gadicMarkerSummand g k t S` belongs to
`Nat.gadicSet g S`. -/
theorem gadicMarkerSummand_mem_gadicSet {g k t : ℕ} (hg : 2 ≤ g) (hkt : k ≤ t) {S : Set ℕ}
    (htS : t ∈ S) :
    gadicMarkerSummand g k t S ∈ Nat.gadicSet g S := by
  rw [Nat.mem_gadicSet_iff hg]
  refine ⟨?_, fun r hr_ne ↦ ?_⟩
  · rw [gadicMarkerSummand_def]
    exact Nat.mul_pos (by omega) (Nat.add_pos_left (Nat.pow_pos (by omega)) _)
  · rw [radixDigit_gadicMarkerSummand hg hkt S r] at hr_ne
    split_ifs at hr_ne with hr
    · rcases hr with rfl | ⟨_, hrS⟩
      · exact htS
      · exact hrS
    · exact absurd rfl hr_ne

/-- For `2 ≤ g`, `gadicMarkerSummand g k t S` is strictly increasing in the high marker position
`t`. -/
theorem gadicMarkerSummand_strictMono {g : ℕ} (hg : 2 ≤ g) (k : ℕ) (S : Set ℕ) :
    StrictMono fun t ↦ gadicMarkerSummand g k t S := by
  intro t₁ t₂ ht
  dsimp only
  rw [gadicMarkerSummand_def, gadicMarkerSummand_def]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_right (Nat.pow_lt_pow_right (by omega) ht) _) (by omega)

/-! ### 3. Main Theorem: Minimality and Infinitely Many Unique Essential Sums -/

/-- For integers `2 ≤ h < g`, any partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets, and
every `a ∈ ⋃ i, Nat.gadicSet g (W i)`, there are infinitely many integers in the essential sumset
`(⋃ i, Nat.gadicSet g (W i)).essentialSumset h a` whose unordered `h`-fold additive representation
count in `⋃ i, Nat.gadicSet g (W i)` equals `1`. -/
theorem infinite_essentialSumset_inter_unorderedAddRepCount_eq_one {g h : ℕ} (hh : 2 ≤ h)
    (hgh : h < g) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) {a : ℕ}
    (ha : a ∈ ⋃ i, Nat.gadicSet g (W i)) :
    {n ∈ (⋃ i, Nat.gadicSet g (W i)).essentialSumset h a |
      (⋃ i, Nat.gadicSet g (W i)).unorderedAddRepCount h n = 1}.Infinite := by
  classical
  have hg : 2 ≤ g := by omega
  let A : Set ℕ := ⋃ p, Nat.gadicSet g (W p)
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨k, ℓ, hkℓ, hk_pos, _, hk_low, _⟩ :=
    Nat.exists_min_max_radixDigit_pos hg (Nat.pos_of_mem_gadicSet hai)
  let j₀ : Fin h := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀_ne : j₀ ≠ i := by
    intro heq
    have hval : j₀.1 = i.1 := congrArg Fin.val heq
    by_cases hi0 : i.1 = 0
    · simp [j₀, hi0] at hval
    · simp [j₀, hi0] at hval
      exact hi0 hval.symm
  have hinf_gt : ∀ j, (W j ∩ Set.Ioi ℓ).Infinite := by
    intro j
    have heq : W j \ Set.Iic ℓ = W j ∩ Set.Ioi ℓ := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ioi]
      exact and_congr_right fun _ ↦ not_le
    rw [← heq]
    exact (hinf j).sdiff (Set.finite_Iic ℓ)
  have hex_t : ∀ j, ∃ t, t ∈ W j ∧ ℓ < t := fun j ↦ (hinf_gt j).nonempty
  choose t₀ ht₀_mem ht₀_gt using hex_t
  let tVec : ℕ → Fin h → ℕ := fun t j ↦ if j = j₀ then t else t₀ j
  let bFam : ℕ → Fin h → ℕ :=
    fun t j ↦ if j = i then a else gadicMarkerSummand g k (tVec t j) (W j)
  let N : ℕ → ℕ := fun t ↦ ∑ j, bFam t j
  have hN_mono : StrictMono N := by
    intro t₁ t₂ ht
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · dsimp [bFam, tVec]
      split_ifs with hji hjj₀
      · exact le_rfl
      · exact (gadicMarkerSummand_strictMono hg k (W j) ht).le
      · exact le_rfl
    · simp only [bFam, tVec, hj₀_ne, ↓reduceIte]
      exact gadicMarkerSummand_strictMono hg k (W j₀) ht
  refine Set.Infinite.mono ?_ ((hinf_gt j₀).image hN_mono.injective.injOn)
  rintro _ ⟨t, ⟨htW, htℓ⟩, rfl⟩
  have htVec_mem : ∀ j, tVec t j ∈ W j := by
    intro j
    dsimp [tVec]
    split_ifs with hjj₀
    · exact hjj₀ ▸ htW
    · exact ht₀_mem j
  have htVec_ge : ∀ j, k ≤ tVec t j := by
    intro j
    dsimp [tVec]
    split_ifs with hjj₀
    · exact hkℓ.trans htℓ.le
    · exact hkℓ.trans (ht₀_gt j).le
  have hb_mem : ∀ j, bFam t j ∈ Nat.gadicSet g (W j) := by
    intro j
    dsimp [bFam]
    split_ifs with hji
    · exact hji ▸ hai
    · exact gadicMarkerSummand_mem_gadicSet hg (htVec_ge j) (htVec_mem j)
  have hb_i : bFam t i = a := by
    dsimp [bFam]
    rw [ite_eq_left rfl]
  have hk_pos' : 0 < Nat.radixDigit g k (bFam t i) := hb_i.symm ▸ hk_pos
  have hk_low' : ∀ r < k, Nat.radixDigit g r (bFam t i) = 0 := by
    intro r hr
    rw [hb_i]
    exact hk_low r hr
  have hb_low' : ∀ j, j ≠ i → ∀ r ∈ W j, r < k → Nat.radixDigit g r (bFam t j) = g - 1 := by
    intro j hji r hrW hrk
    dsimp [bFam]
    rw [ite_eq_right hji, radixDigit_gadicMarkerSummand hg (htVec_ge j) (W j) r,
      ite_eq_left (Or.inr ⟨hrk, hrW⟩)]
  have ht_dig' : ∀ j, j ≠ i → Nat.radixDigit g (tVec t j) (bFam t j) = g - 1 := by
    intro j hji
    dsimp [bFam]
    rw [ite_eq_right hji, radixDigit_gadicMarkerSummand hg (htVec_ge j) (W j) (tVec t j),
      ite_eq_left (Or.inl rfl)]
  have hmem_ess : N t ∈ A.essentialSumset h a := by
    rw [← hb_i]
    exact mem_essentialSumset_of_gadic_markers hh hgh hdisj hcov hb_mem hk_pos' hk_low' hb_low'
      (fun j _ ↦ htVec_mem j) ht_dig'
  have hrep_one : A.unorderedAddRepCount h (N t) = 1 :=
    unorderedAddRepCount_eq_one_of_gadic_markers hh hgh hdisj hcov hb_mem hk_pos' hk_low' hb_low'
      (fun j _ ↦ htVec_mem j) ht_dig'
  exact ⟨hmem_ess, hrep_one⟩

/-- For integers `2 ≤ h < g` and any partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets,
the union `⋃ i, Nat.gadicSet g (W i)` is a minimal asymptotic additive basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet {g h : ℕ} (hh : 2 ≤ h) (hgh : h < g)
    {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) :
    (⋃ i, Nat.gadicSet g (W i)).IsMinimalAsymptoticAddBasisOfOrder h := by
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  refine ⟨Nat.isAsymptoticAddBasisOfOrder_iUnion_gadicSet (by omega) (by omega) hcov,
    fun a ha ↦ ?_⟩
  refine Set.Infinite.mono ?_
    (infinite_essentialSumset_inter_unorderedAddRepCount_eq_one hh hgh hdisj hcov hinf ha)
  rintro _ ⟨hn, _⟩
  exact hn

/-- Combined minimality and unique-representation theorem: for integers `2 ≤ h < g` and any
partition `W : Fin h → Set ℕ` of `ℕ` into `h` infinite sets, `⋃ i, Nat.gadicSet g (W i)` is a
minimal asymptotic additive basis of order `h`, and for every `a` in this basis there are
infinitely many `n` in its essential sumset with unordered `h`-fold representation count `1`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_and_infinite_unique_rep {g h : ℕ} (hh : 2 ≤ h)
    (hgh : h < g) {W : Fin h → Set ℕ} (hdisj : Pairwise (Function.onFun Disjoint W))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) :
    (⋃ i, Nat.gadicSet g (W i)).IsMinimalAsymptoticAddBasisOfOrder h ∧
      ∀ a ∈ ⋃ i, Nat.gadicSet g (W i),
        {n ∈ (⋃ i, Nat.gadicSet g (W i)).essentialSumset h a |
          (⋃ i, Nat.gadicSet g (W i)).unorderedAddRepCount h n = 1}.Infinite :=
  ⟨isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet hh hgh hdisj hcov hinf,
    fun _ ha ↦ infinite_essentialSumset_inter_unorderedAddRepCount_eq_one hh hgh hdisj hcov hinf ha⟩

/-! ### 4. Concrete Non-Periodic Witness -/

/-- Non-periodic 2-partition of `ℕ` into the dyadic powers `{2 ^ r | r : ℕ}` and their complement
`(Set.range (2 ^ ·))ᶜ`. -/
def lacunaryTwoPartition : Fin 2 → Set ℕ :=
  ![Set.range (2 ^ ·), (Set.range (2 ^ ·))ᶜ]

/-- Definitional formula for `Papers.arxiv_2610_23152.lacunaryTwoPartition`. -/
theorem lacunaryTwoPartition_def :
    lacunaryTwoPartition = ![Set.range (2 ^ ·), (Set.range (2 ^ ·))ᶜ] :=
  rfl

/-- First part of `lacunaryTwoPartition`: the set of powers of `2`. -/
@[simp, grind =]
theorem lacunaryTwoPartition_zero : lacunaryTwoPartition 0 = Set.range (2 ^ ·) :=
  rfl

/-- Second part of `lacunaryTwoPartition`: the complement of the powers of `2`. -/
@[simp, grind =]
theorem lacunaryTwoPartition_one : lacunaryTwoPartition 1 = (Set.range (2 ^ ·))ᶜ :=
  rfl

/-- The two parts of `lacunaryTwoPartition` are pairwise disjoint. -/
theorem pairwise_disjoint_lacunaryTwoPartition :
    Pairwise (Function.onFun Disjoint lacunaryTwoPartition) := by
  rw [Pairwise, Fin.forall_fin_two]
  simp [Function.onFun, disjoint_compl_right, disjoint_compl_left]

/-- The parts of `lacunaryTwoPartition` cover `ℕ`. -/
@[simp, grind =]
theorem iUnion_lacunaryTwoPartition : (⋃ i, lacunaryTwoPartition i) = Set.univ := by
  ext n
  simp only [Set.mem_iUnion, Fin.exists_fin_two, lacunaryTwoPartition_zero,
    lacunaryTwoPartition_one, Set.mem_compl_iff, Set.mem_univ, iff_true]
  exact em _

/-- Both parts of `lacunaryTwoPartition` are infinite subsets of `ℕ`. -/
theorem infinite_lacunaryTwoPartition (i : Fin 2) : (lacunaryTwoPartition i).Infinite := by
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · rw [lacunaryTwoPartition_zero]
    exact Set.infinite_range_of_injective (Nat.pow_right_injective (by decide))
  · rw [lacunaryTwoPartition_one]
    have hf_inj : Function.Injective (fun m : ℕ ↦ 2 * m + 3) := by
      intro m₁ m₂ hm
      dsimp at hm
      omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf_inj)
    rintro _ ⟨m, rfl⟩ ⟨r, hr⟩
    dsimp only at hr
    rcases r with _ | r
    · omega
    · have hpow : 2 ^ (r + 1) = 2 ^ r * 2 := Nat.pow_succ 2 r
      omega

/-- For every base `g ≥ 3`, the `g`-adic union over the non-periodic 2-partition
`lacunaryTwoPartition` is a minimal asymptotic additive basis of order `2`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_lacunaryTwoPartition {g : ℕ} (hg : 3 ≤ g) :
    (⋃ i, Nat.gadicSet g (lacunaryTwoPartition i)).IsMinimalAsymptoticAddBasisOfOrder 2 :=
  isMinimalAsymptoticAddBasisOfOrder_iUnion_gadicSet le_rfl hg
    pairwise_disjoint_lacunaryTwoPartition iUnion_lacunaryTwoPartition
    infinite_lacunaryTwoPartition

end Papers.arxiv_2610_23152

end
