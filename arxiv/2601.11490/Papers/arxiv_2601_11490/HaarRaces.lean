module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sumset size races for
   measurable sets", arXiv:2601.11490 (v1), https://arxiv.org/abs/2601.11490. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetRace
public import Mathlib.GroupTheory.Torsion

/-!
# Sumset Size Races for Haar-Measurable Sets (arXiv:2601.11490v1)

This module formalizes Sections 1 and 2 of Melvyn B. Nathanson, *Sumset size races for measurable
sets* (`arXiv:2601.11490v1`), proving the discrete sumset-size race results via
`PaperLib.Combinatorics.Additive.SumsetRace` and the locally compact abelian Haar-measure
realization theorem (together with its real-valued `Measure.real` form, its solution of the
Haar-measure sumset-size race problem, and a concrete Lebesgue measure witness on `ℝ`), all under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_11490.orderNorm_concrete_examples`: verification of `Tuple.orderNorm` on the
  four benchmark 6-tuples.
* `Papers.arxiv_2601_11490.peringuey_roton_oscillating_races`: Péringuey–de Roton oscillating
  sumset-size race for any number `m` of multiplicities.
* `Papers.arxiv_2601_11490.kravitz_sumset_races`: Kravitz's theorem realizing prescribed finite
  and eventual order-normalized sumset-size profiles in `ℤ`.
* `Papers.arxiv_2601_11490.sumset_race_problem_realization`: finite-sequence realization of
  prescribed order-normalized sumset-size profiles in `ℤ`.
* `Papers.arxiv_2601_11490.fox_kravitz_zhang_sumset_diffs`: Fox–Kravitz–Zhang realization of
  prescribed adjacent sumset-size differences in `ℤ`.
* `Papers.arxiv_2601_11490.exists_open_nhds_zero_sumsetNsmul_subset`: existence of an open
  neighborhood `U` of `0` whose `H`-fold iterated Minkowski sumset `Set.sumsetNsmul H U` lies
  inside a given neighborhood.
* `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar`: Haar-measure
  sumset-size race realization for all `n, H : ℕ` in any non-torsion locally compact Hausdorff
  abelian topological group.
* `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar_real`: real-valued
  `μ.real` version of `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar`.
* `Papers.arxiv_2601_11490.haar_sumset_race_problem_realization`: corollary solving the
  sumset-size race problem for Haar measure.
* `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar_real_witness`:
  non-vacuity witness on `(ℝ, volume)` for `n = 3`, `H = 3` and oscillating target profiles.

## Source correspondence

`Sumset_size_races_for_measurable_sets_.tex` (Sections 1–2,
`arXiv:2601.11490v1`):
* Order-normalization table (Section 1, lines 261–264):
  `Papers.arxiv_2601_11490.orderNorm_concrete_examples`
* `\label{races:theorem:roton}`: `Papers.arxiv_2601_11490.peringuey_roton_oscillating_races`
* `\label{races:problem:1}`: `Papers.arxiv_2601_11490.sumset_race_problem_realization`,
  `Papers.arxiv_2601_11490.haar_sumset_race_problem_realization`
* `\label{races:theorem:kravitz}`: `Papers.arxiv_2601_11490.kravitz_sumset_races`
* `\label{races:theorem:fox}`: `Papers.arxiv_2601_11490.fox_kravitz_zhang_sumset_diffs`
* `\label{races:theorem:Haar}`:
  `Papers.arxiv_2601_11490.exists_open_nhds_zero_sumsetNsmul_subset`,
  `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar`,
  `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar_real`,
  `Papers.arxiv_2601_11490.haar_sumset_race_problem_realization`,
  `Papers.arxiv_2601_11490.exists_measurable_orderNorm_sumsetNsmul_haar_real_witness`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_11490

open MeasureTheory
open scoped Finset Pointwise Topology ENNReal

/-! ### Section 1: Discrete sumset-size races -/

/-- Concrete 6-tuple verification of `Tuple.orderNorm` on the four benchmark tuples. -/
theorem orderNorm_concrete_examples :
    Tuple.orderNorm ![(1 : ℤ), 2, 3, 4, 5, 6] = ![1, 2, 3, 4, 5, 6] ∧
    Tuple.orderNorm ![(-2 : ℤ), 13, 11, 0, 22, 4] = ![1, 5, 4, 2, 6, 3] ∧
    Tuple.orderNorm ![(7 : ℤ), 3, 2, 9, 3, 5] = ![4, 2, 1, 5, 2, 3] ∧
    Tuple.orderNorm ![(9 : ℤ), 7, 8, 9, 7, 8] = ![3, 1, 2, 3, 1, 2] :=
  Tuple.orderNorm_concrete_examples

/-- For every `m : ℕ`, there exist nonempty finite sets `A, B ⊆ ℤ` of equal cardinality and a
strictly increasing sequence of positive integers `h : Fin m → ℕ` such that
`#(h i • A) < #(h i • B)` when `i.val + 1` is odd and `#(h i • A) > #(h i • B)` when `i.val + 1`
is even. -/
theorem peringuey_roton_oscillating_races (m : ℕ) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧
      ∃ h : Fin m → ℕ, StrictMono h ∧ (∀ i, 0 < h i) ∧ #A = #B ∧
        ∀ i : Fin m,
          (Odd (i.val + 1) → #(h i • A) < #(h i • B)) ∧
          (Even (i.val + 1) → #(h i • A) > #(h i • B)) := by
  obtain ⟨A, B, h, hA, hB, hmono, hpos, hcard, hosc⟩ := Finset.exists_oscillating_card_nsmul m
  exact ⟨A, B, hA, hB, h, hmono, hpos, hcard, hosc⟩

/-- For any `n, H : ℕ`, any finite sequence of `ℕ`-valued `n`-tuples `u 1, ..., u H`, and any
asymptotic `n`-tuple `uInf`, there exist nonempty finite sets `A : Fin n → Finset ℤ` such that
`Tuple.orderNorm (fun i ↦ #(h • A i))` equals `Tuple.orderNorm (u h)` for `1 ≤ h ≤ H` and
`Tuple.orderNorm uInf` for all `h > H`. -/
theorem kravitz_sumset_races (n H : ℕ) (u : ℕ → Fin n → ℕ) (uInf : Fin n → ℕ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm (u h)) ∧
      (∀ h, H < h → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm uInf) :=
  Finset.exists_orderNorm_card_nsmul_eq_nat n H u uInf

/-- For any finite sequence of `n`-tuples `u : Fin m → Fin n → ℤ`, there exist nonempty finite sets
`A : Fin n → Finset ℤ` and a strictly increasing sequence of positive integers `h : Fin m → ℕ`
such that `Tuple.orderNorm (fun i ↦ #(h k • A i)) = Tuple.orderNorm (u k)` for every
`k : Fin m`. -/
theorem sumset_race_problem_realization {m n : ℕ} (u : Fin m → Fin n → ℤ) :
    ∃ A : Fin n → Finset ℤ, (∀ i, (A i).Nonempty) ∧
      ∃ h : Fin m → ℕ, StrictMono h ∧ (∀ k, 0 < h k) ∧
        ∀ k : Fin m, Tuple.orderNorm (fun i ↦ #(h k • A i)) = Tuple.orderNorm (u k) := by
  let v : ℕ → Fin n → ℤ := fun r i ↦
    if hr : 1 ≤ r ∧ r ≤ m then u ⟨r - 1, by omega⟩ i else 0
  obtain ⟨A, hAne, hEq, _⟩ := Finset.exists_orderNorm_card_nsmul_eq n m v (fun _ ↦ 0)
  refine ⟨A, hAne, fun k ↦ k.val + 1, fun _ _ hk ↦ Nat.succ_lt_succ hk,
    fun k ↦ Nat.succ_pos k.val, fun k ↦ ?_⟩
  have h1 : 1 ≤ k.val + 1 := Nat.succ_pos k.val
  have hm : k.val + 1 ≤ m := k.isLt
  have hvk : v (k.val + 1) = u k := by
    ext i
    simp [v, h1, hm]
  simpa [hvk] using hEq (k.val + 1) h1 hm

/-- For any `n, H : ℕ` and any integer array `m : ℕ → ℕ → ℤ`, there exist nonempty finite sets
`A : Fin n → Finset ℤ` such that `(#(h • A i) : ℤ) - (#(h • A (i + 1)) : ℤ) = m i h` for all
`i + 1 < n` and `1 ≤ h ≤ H`. -/
theorem fox_kravitz_zhang_sumset_diffs (n H : ℕ) (m : ℕ → ℕ → ℤ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        (#(h • A ⟨i, Nat.lt_of_succ_lt hi⟩) : ℤ) - (#(h • A ⟨i + 1, hi⟩) : ℤ) = m i h :=
  Finset.exists_card_nsmul_sub_eq n H m

/-! ### Section 2: Haar-measure sumset-size races -/

/-- In a topological additive abelian group, for any neighborhood `W` of `0` and any `H : ℕ`,
there exists an open neighborhood `U` of `0` such that `Set.sumsetNsmul H U ⊆ W`. -/
theorem exists_open_nhds_zero_sumsetNsmul_subset
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {W : Set G} (hW : W ∈ 𝓝 (0 : G)) (H : ℕ) :
    ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ Set.sumsetNsmul H U ⊆ W := by
  induction H generalizing W with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, ?_⟩
    rw [Set.sumsetNsmul_zero]
    exact Set.singleton_subset_iff.mpr (mem_of_mem_nhds hW)
  | succ k ih =>
    have hpre : (fun p : G × G ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) :=
      continuous_add.continuousAt.preimage_mem_nhds (by simpa using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := hpre
    obtain ⟨U₁, hU₁_open, h0₁, hU₁_sub⟩ := ih hW₁
    obtain ⟨U₂, hU₂_sub, hU₂_open, h0₂⟩ := mem_nhds_iff.mp hW₂
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨h0₁, h0₂⟩, ?_⟩
    rw [Set.sumsetNsmul_succ]
    refine Set.Subset.trans
      (Set.add_subset_add
        ((Set.sumsetNsmul_mono k Set.inter_subset_left).trans hU₁_sub)
        (Set.inter_subset_right.trans hU₂_sub)) ?_
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hsub (Set.mk_mem_prod hx hy)

private lemma sumsetNsmul_biUnion_vadd_eq {G : Type*} [AddCommGroup G]
    (x₀ : G) (U : Set G) (S : Finset ℤ) {h : ℕ} (hh : 1 ≤ h) :
    Set.sumsetNsmul h (⋃ b ∈ S, (b • x₀) +ᵥ U) =
      ⋃ b ∈ h • S, (b • x₀) +ᵥ Set.sumsetNsmul h U := by
  induction h, hh using Nat.le_induction with
  | base =>
    simp only [Set.sumsetNsmul_one, one_nsmul]
  | succ k hk ih =>
    rw [Set.sumsetNsmul_succ, ih, succ_nsmul]
    ext z
    simp only [Set.mem_add, Set.mem_iUnion, exists_prop, Set.mem_vadd_set, vadd_eq_add,
      Finset.mem_add]
    constructor
    · rintro ⟨x, ⟨b₁, hb₁, u₁, hu₁, rfl⟩, y, ⟨b₂, hb₂, u₂, hu₂, rfl⟩, rfl⟩
      refine ⟨b₁ + b₂, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, u₁ + u₂, Set.add_mem_add hu₁ hu₂, ?_⟩
      rw [add_zsmul]
      ac_rfl
    · rintro ⟨b, ⟨b₁, hb₁, b₂, hb₂, rfl⟩, w, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
      refine ⟨b₁ • x₀ + u₁, ⟨b₁, hb₁, u₁, hu₁, rfl⟩,
        b₂ • x₀ + u₂, ⟨b₂, hb₂, u₂, hu₂, rfl⟩, ?_⟩
      rw [add_zsmul]
      ac_rfl

/-- Let `G` be a non-torsion locally compact Hausdorff abelian topological group with additive Haar
measure `μ`. For any `n, H : ℕ` and any sequence of `n`-tuples `u 1, ..., u H`, there exist
nonempty measurable sets `A : Fin n → Set G` such that for all `1 ≤ h ≤ H`, each iterated sumset
`Set.sumsetNsmul h (A i)` is measurable with finite Haar measure and
`Tuple.orderNorm (fun i ↦ μ (Set.sumsetNsmul h (A i))) = Tuple.orderNorm (u h)`. -/
theorem exists_measurable_orderNorm_sumsetNsmul_haar
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (hnt : ¬ IsAddTorsion G)
    {n H : ℕ} (u : ℕ → Fin n → ℕ) :
    ∃ A : Fin n → Set G,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i, MeasurableSet (Set.sumsetNsmul h (A i))) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i, μ (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      (∀ h, 1 ≤ h → h ≤ H →
        Tuple.orderNorm (fun i ↦ μ (Set.sumsetNsmul h (A i))) = Tuple.orderNorm (u h)) := by
  obtain ⟨x₀, hx₀_inf⟩ := (not_isAddTorsion_iff G).mp hnt
  have hx₀_inj : Function.Injective (fun b : ℤ ↦ b • x₀) := by
    intro b₁ b₂ heq
    by_contra hne
    apply hx₀_inf
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    refine ⟨b₁ - b₂, sub_ne_zero.mpr hne, ?_⟩
    change b₁ • x₀ = b₂ • x₀ at heq
    rw [sub_zsmul, heq, add_neg_cancel]
  obtain ⟨B_sets, hB_ne, hB_ord, _⟩ := kravitz_sumset_races n H u (fun _ ↦ 0)
  let B : Finset ℤ :=
    (Finset.Icc 1 H).biUnion fun h ↦ Finset.univ.biUnion fun i : Fin n ↦ h • B_sets i
  let S_B : Set G := (fun b : ℤ ↦ b • x₀) '' (B : Set ℤ)
  have hS_fin : S_B.Finite := B.finite_toSet.image _
  obtain ⟨O, hO_mem_open, hO_disj⟩ := hS_fin.t2_separation
  let V : Set G := ⋂ b ∈ B, (-(b • x₀)) +ᵥ O (b • x₀)
  have hV_open : IsOpen V := isOpen_biInter_finset fun b _ ↦
    (hO_mem_open (b • x₀)).2.left_addCoset (-(b • x₀))
  have h0V : (0 : G) ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_vadd_set, vadd_eq_add]
    intro b _
    exact ⟨b • x₀, (hO_mem_open (b • x₀)).1, by simp⟩
  have hV_sub : ∀ b ∈ B, (b • x₀) +ᵥ V ⊆ O (b • x₀) := by
    intro b hb z hz
    obtain ⟨v, hv, rfl⟩ := Set.mem_vadd_set.mp hz
    have hvb : v ∈ (-(b • x₀)) +ᵥ O (b • x₀) := Set.mem_iInter₂.mp hv b hb
    obtain ⟨w, hw, hw_eq⟩ := Set.mem_vadd_set.mp hvb
    rw [vadd_eq_add] at hw_eq ⊢
    have hzw : b • x₀ + v = w := by
      rw [← hw_eq]
      abel
    rwa [hzw]
  obtain ⟨K, hK_compact, hK_nhds⟩ := exists_compact_mem_nhds (0 : G)
  have hVK_nhds : V ∩ K ∈ 𝓝 (0 : G) := Filter.inter_mem (hV_open.mem_nhds h0V) hK_nhds
  obtain ⟨U, hU_open, h0U, hU_sub⟩ := exists_open_nhds_zero_sumsetNsmul_subset hVK_nhds H
  let A : Fin n → Set G := fun i ↦ ⋃ b ∈ B_sets i, (b • x₀) +ᵥ U
  have h_sub_V : ∀ h, 1 ≤ h → h ≤ H → Set.sumsetNsmul h U ⊆ V := fun h _ hhH ↦
    ((Set.sumsetNsmul_mono_of_zero_mem h0U hhH).trans hU_sub).trans Set.inter_subset_left
  have h_sub_K : ∀ h, 1 ≤ h → h ≤ H → Set.sumsetNsmul h U ⊆ K := fun h _ hhH ↦
    ((Set.sumsetNsmul_mono_of_zero_mem h0U hhH).trans hU_sub).trans Set.inter_subset_right
  have h_lt_top : ∀ h, 1 ≤ h → h ≤ H → μ (Set.sumsetNsmul h U) < ⊤ := fun h hh1 hhH ↦
    (measure_mono (h_sub_K h hh1 hhH)).trans_lt hK_compact.measure_lt_top
  have h_pos : ∀ h, 1 ≤ h → h ≤ H → 0 < μ (Set.sumsetNsmul h U) := fun h hh1 _ ↦ by
    have h_open : IsOpen (Set.sumsetNsmul h U) := Set.isOpen_sumsetNsmul hU_open hh1
    have h_0_mem : (0 : G) ∈ Set.sumsetNsmul h U := by
      simpa [nsmul_zero] using Set.nsmul_mem_sumsetNsmul h0U h
    exact h_open.measure_pos μ ⟨0, h_0_mem⟩
  have h_sum_meas : ∀ h, 1 ≤ h → h ≤ H → ∀ i : Fin n,
      MeasurableSet (Set.sumsetNsmul h (A i)) := fun h hh1 _ i ↦ by
    rw [sumsetNsmul_biUnion_vadd_eq x₀ U (B_sets i) hh1]
    have h_open : IsOpen (Set.sumsetNsmul h U) := Set.isOpen_sumsetNsmul hU_open hh1
    exact (isOpen_biUnion fun b _ ↦ h_open.left_addCoset (b • x₀)).measurableSet
  have h_meas_eq : ∀ h, 1 ≤ h → h ≤ H → ∀ i : Fin n,
      μ (Set.sumsetNsmul h (A i)) =
        ((h • B_sets i).card : ℝ≥0∞) * μ (Set.sumsetNsmul h U) := by
    intro h hh1 hhH i
    have hsum_eq : Set.sumsetNsmul h (A i) =
        ⋃ b ∈ h • B_sets i, (b • x₀) +ᵥ Set.sumsetNsmul h U :=
      sumsetNsmul_biUnion_vadd_eq x₀ U (B_sets i) hh1
    have h_meas_open : IsOpen (Set.sumsetNsmul h U) := Set.isOpen_sumsetNsmul hU_open hh1
    have h_disj : ((h • B_sets i : Finset ℤ) : Set ℤ).PairwiseDisjoint
        (fun b ↦ (b • x₀) +ᵥ Set.sumsetNsmul h U) := by
      intro b₁ hb₁ b₂ hb₂ hne
      have hb₁' : b₁ ∈ h • B_sets i := Finset.mem_coe.mp hb₁
      have hb₂' : b₂ ∈ h • B_sets i := Finset.mem_coe.mp hb₂
      have hb₁B : b₁ ∈ B := Finset.mem_biUnion.mpr
        ⟨h, Finset.mem_Icc.mpr ⟨hh1, hhH⟩, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb₁'⟩⟩
      have hb₂B : b₂ ∈ B := Finset.mem_biUnion.mpr
        ⟨h, Finset.mem_Icc.mpr ⟨hh1, hhH⟩, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb₂'⟩⟩
      have hO_d : Disjoint (O (b₁ • x₀)) (O (b₂ • x₀)) :=
        hO_disj ⟨b₁, hb₁B, rfl⟩ ⟨b₂, hb₂B, rfl⟩ (fun heq ↦ hne (hx₀_inj heq))
      have hv₁ : (b₁ • x₀) +ᵥ Set.sumsetNsmul h U ⊆ O (b₁ • x₀) :=
        Set.Subset.trans (fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ ⟨w, h_sub_V h hh1 hhH hw, rfl⟩)
          (hV_sub b₁ hb₁B)
      have hv₂ : (b₂ • x₀) +ᵥ Set.sumsetNsmul h U ⊆ O (b₂ • x₀) :=
        Set.Subset.trans (fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ ⟨w, h_sub_V h hh1 hhH hw, rfl⟩)
          (hV_sub b₂ hb₂B)
      exact hO_d.mono hv₁ hv₂
    rw [hsum_eq, measure_biUnion_finset h_disj
      (fun b _ ↦ (h_meas_open.left_addCoset (b • x₀)).measurableSet)]
    simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul]
  refine ⟨A, fun i ↦ ?_, h_sum_meas, fun h hh1 hhH i ↦ ?_, fun h hh1 hhH ↦ ?_⟩
  · refine ⟨(isOpen_biUnion fun b _ ↦ hU_open.left_addCoset (b • x₀)).measurableSet, ?_⟩
    obtain ⟨b, hb⟩ := hB_ne i
    exact ⟨b • x₀, Set.mem_biUnion hb ⟨0, h0U, by simp [vadd_eq_add]⟩⟩
  · rw [h_meas_eq h hh1 hhH i]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (h_lt_top h hh1 hhH).ne
  · have h_strict : StrictMono (fun k : ℕ ↦ (k : ℝ≥0∞) * μ (Set.sumsetNsmul h U)) := by
      intro k₁ k₂ hk
      simpa only [mul_comm] using
        ENNReal.mul_lt_mul_right (h_pos h hh1 hhH).ne' (h_lt_top h hh1 hhH).ne
          (Nat.cast_lt.mpr hk)
    calc
      Tuple.orderNorm (fun i ↦ μ (Set.sumsetNsmul h (A i)))
          = Tuple.orderNorm
              (fun i ↦ ((h • B_sets i).card : ℝ≥0∞) * μ (Set.sumsetNsmul h U)) := by
            simp only [h_meas_eq h hh1 hhH]
      _ = Tuple.orderNorm (fun i ↦ (h • B_sets i).card) :=
            Tuple.orderNorm_comp_of_strictMono h_strict (fun i ↦ (h • B_sets i).card)
      _ = Tuple.orderNorm (u h) := hB_ord h hh1 hhH

/-- Real-valued `μ.real` version of `exists_measurable_orderNorm_sumsetNsmul_haar`: for all
`n, H : ℕ`, the iterated sumsets `Set.sumsetNsmul h (A i)` are measurable with finite Haar measure
(`≠ ⊤`), and the order normalization of `i ↦ μ.real (Set.sumsetNsmul h (A i))` agrees with
`Tuple.orderNorm (u h)` for `1 ≤ h ≤ H`. -/
theorem exists_measurable_orderNorm_sumsetNsmul_haar_real
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (hnt : ¬ IsAddTorsion G)
    {n H : ℕ} (u : ℕ → Fin n → ℕ) :
    ∃ A : Fin n → Set G,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i, MeasurableSet (Set.sumsetNsmul h (A i))) ∧
      (∀ h, 1 ≤ h → h ≤ H → ∀ i, μ (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      (∀ h, 1 ≤ h → h ≤ H →
        Tuple.orderNorm (fun i ↦ μ.real (Set.sumsetNsmul h (A i))) = Tuple.orderNorm (u h)) := by
  obtain ⟨A, hA_meas, hA_sum_meas, hA_fin, hA_ord⟩ :=
    exists_measurable_orderNorm_sumsetNsmul_haar μ hnt u
  refine ⟨A, hA_meas, hA_sum_meas, hA_fin, fun h hh1 hhH ↦ ?_⟩
  rw [← hA_ord h hh1 hhH, Tuple.orderNorm_eq_orderNorm_iff]
  intro i j
  exact ENNReal.toReal_le_toReal (hA_fin h hh1 hhH i) (hA_fin h hh1 hhH j)

/-- Haar-measure realization for finite sequences of integer `n`-tuples: for any non-torsion locally
compact Hausdorff abelian topological group `G` with additive Haar measure `μ` and any
`u : Fin m → Fin n → ℤ`, there exist nonempty measurable sets `A : Fin n → Set G` and a strictly
increasing sequence of positive integers `h : Fin m → ℕ` such that each
`Set.sumsetNsmul (h k) (A i)` is measurable of finite Haar measure and
`Tuple.orderNorm (fun i ↦ μ (Set.sumsetNsmul (h k) (A i))) = Tuple.orderNorm (u k)` for all
`k : Fin m`. -/
theorem haar_sumset_race_problem_realization
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure] (hnt : ¬ IsAddTorsion G)
    {m n : ℕ} (u : Fin m → Fin n → ℤ) :
    ∃ A : Fin n → Set G, (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      ∃ h : Fin m → ℕ, StrictMono h ∧ (∀ k, 0 < h k) ∧
        (∀ k i, MeasurableSet (Set.sumsetNsmul (h k) (A i)) ∧
          μ (Set.sumsetNsmul (h k) (A i)) ≠ ⊤) ∧
        ∀ k : Fin m,
          Tuple.orderNorm (fun i ↦ μ (Set.sumsetNsmul (h k) (A i))) =
            Tuple.orderNorm (u k) := by
  let v : ℕ → Fin n → ℕ := fun r i ↦
    if hr : 1 ≤ r ∧ r ≤ m then Tuple.orderNorm (u ⟨r - 1, by omega⟩) i else 0
  obtain ⟨A, hA_meas, hA_sum_meas, hA_fin, hA_ord⟩ :=
    exists_measurable_orderNorm_sumsetNsmul_haar μ hnt (H := m) v
  refine ⟨A, hA_meas, fun k ↦ k.val + 1, fun _ _ hk ↦ Nat.succ_lt_succ hk,
    fun k ↦ Nat.succ_pos k.val,
    fun k i ↦ ⟨hA_sum_meas (k.val + 1) (Nat.succ_pos k.val) k.isLt i,
      hA_fin (k.val + 1) (Nat.succ_pos k.val) k.isLt i⟩,
    fun k ↦ ?_⟩
  have h1 : 1 ≤ k.val + 1 := Nat.succ_pos k.val
  have hm : k.val + 1 ≤ m := k.isLt
  have hvk : v (k.val + 1) = Tuple.orderNorm (u k) := by
    ext i
    simp [v, h1, hm]
  have hnorm_idem : Tuple.orderNorm (Tuple.orderNorm (u k)) = Tuple.orderNorm (u k) :=
    (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr fun _ _ ↦ Tuple.orderNorm_le_iff
  simpa [hvk, hnorm_idem] using hA_ord (k.val + 1) h1 hm

/-- Concrete intended-domain non-vacuity witness instantiating
`exists_measurable_orderNorm_sumsetNsmul_haar` on `G = ℝ` with Lebesgue measure `volume` for
`n = 3`, `H = 3`, and oscillating target tuples `![1, 2, 3]`, `![3, 2, 1]`, and `![2, 1, 3]`. -/
theorem exists_measurable_orderNorm_sumsetNsmul_haar_real_witness :
    ∃ A : Fin 3 → Set ℝ,
      (∀ i, MeasurableSet (A i) ∧ (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ 3 → ∀ i, MeasurableSet (Set.sumsetNsmul h (A i))) ∧
      (∀ h, 1 ≤ h → h ≤ 3 → ∀ i, (volume : Measure ℝ) (Set.sumsetNsmul h (A i)) ≠ ⊤) ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 1 (A i))) = ![1, 2, 3] ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 2 (A i))) = ![3, 2, 1] ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 3 (A i))) = ![2, 1, 3] ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ).real (Set.sumsetNsmul 1 (A i))) =
        ![1, 2, 3] ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ).real (Set.sumsetNsmul 2 (A i))) =
        ![3, 2, 1] ∧
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ).real (Set.sumsetNsmul 3 (A i))) =
        ![2, 1, 3] := by
  have hnt : ¬ IsAddTorsion ℝ := by
    rw [not_isAddTorsion_iff]
    refine ⟨1, fun hfin ↦ ?_⟩
    obtain ⟨k, hk_pos, hk_eq⟩ := hfin.exists_nsmul_eq_zero
    simp only [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hk_eq
    exact hk_pos.ne' hk_eq
  let u : ℕ → Fin 3 → ℕ := fun h ↦
    if h = 1 then ![1, 2, 3] else if h = 2 then ![3, 2, 1] else ![2, 1, 3]
  obtain ⟨A, hA_meas, hA_sum_meas, hA_fin, hA_ord⟩ :=
    exists_measurable_orderNorm_sumsetNsmul_haar (volume : Measure ℝ) hnt (H := 3) u
  have h1 : Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 1 (A i))) =
      ![1, 2, 3] := by
    have heq := hA_ord 1 (by decide) (by decide)
    have hnorm : Tuple.orderNorm (u 1) = ![1, 2, 3] := by
      dsimp [u]
      decide
    exact heq.trans hnorm
  have h2 : Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 2 (A i))) =
      ![3, 2, 1] := by
    have heq := hA_ord 2 (by decide) (by decide)
    have hnorm : Tuple.orderNorm (u 2) = ![3, 2, 1] := by
      dsimp [u]
      decide
    exact heq.trans hnorm
  have h3 : Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul 3 (A i))) =
      ![2, 1, 3] := by
    have heq := hA_ord 3 (by decide) (by decide)
    have hnorm : Tuple.orderNorm (u 3) = ![2, 1, 3] := by
      dsimp [u]
      decide
    exact heq.trans hnorm
  have hr : ∀ h, 1 ≤ h → h ≤ 3 →
      Tuple.orderNorm (fun i ↦ (volume : Measure ℝ).real (Set.sumsetNsmul h (A i))) =
        Tuple.orderNorm (fun i ↦ (volume : Measure ℝ) (Set.sumsetNsmul h (A i))) := by
    intro h hh1 hh3
    rw [Tuple.orderNorm_eq_orderNorm_iff]
    intro i j
    exact ENNReal.toReal_le_toReal (hA_fin h hh1 hh3 i) (hA_fin h hh1 hh3 j)
  exact ⟨A, hA_meas, hA_sum_meas, hA_fin, h1, h2, h3,
    (hr 1 (by decide) (by decide)).trans h1,
    (hr 2 (by decide) (by decide)).trans h2,
    (hr 3 (by decide) (by decide)).trans h3⟩

end Papers.arxiv_2601_11490
