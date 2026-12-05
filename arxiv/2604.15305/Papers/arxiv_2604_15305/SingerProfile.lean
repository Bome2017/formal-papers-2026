module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boon Suan Ho, "Counterexamples to a
   dimension-free variant of Erdős's diameter conjecture for separated distances",
   arXiv:2604.15305, https://arxiv.org/abs/2604.15305. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Singer
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# Singer Difference Sets and Cyclic Distance Profiles

This module formalizes Sections 1 and 2 of Boon Suan Ho's note on `arXiv:2604.15305`:

- **Separated-distance sets and Erdős's conjecture** (`IsSeparatedDistances`,
  `DimensionFreeErdosDiameterConjecture`): pairwise distance separation by at least `1` and the
  dimension-free `(1 + o(1)) n^2` diameter lower-bound conjecture.
- **Singer difference sets** (`singerM`, `singerPairCount`, `singer_difference_set`, `singerSet`):
  bridge from `PaperLib.Combinatorics.DifferenceSet.Singer` to the `(m, q + 1, 1)`-difference
  set formulation in `ZMod m` for `m = q ^ 2 + q + 1`.
- **Cyclic separations** (`cyclicSep`, `separations_unique`, `powersetCardTwoEquivIcc`): unique
  indexing of the `N = (m - 1) / 2 = (q + 1).choose 2` unordered pairs of `D` by `1, ..., N`.
- **Euclidean realization of cyclic profiles** (`cyclicProfileVec`, `profileDist`,
  `dist_cyclicProfileVec_sq`, `dist_cyclicProfileVec_eq`, `pairwiseDistances_multiset_eq`):
  embedding `ZMod m` into `EuclideanSpace ℝ (Fin (2 * N))` via weighted regular `m`-gons so that
  the multiset of pairwise distances on `{v_t : t ∈ D}` equals `{d_1, ..., d_N}`.

## Source correspondence

- `erdos670.tex` (`arXiv:2604.15305`):
  - `\eqref{eq:erdos-conjecture}` (`erdos670.tex:66-68`):
    `Papers.arxiv_2604_15305.DimensionFreeErdosDiameterConjecture`.
  - `\eqref{eq:sep-condition}` (`erdos670.tex:96-100`):
    `Papers.arxiv_2604_15305.IsSeparatedDistances`.
  - `Proposition 2` (`\label{prop:singer}`, `erdos670.tex:125-129`):
    `Papers.arxiv_2604_15305.singer_difference_set`,
    `Papers.arxiv_2604_15305.singerSet`.
  - `Lemma 3` (`\label{lem:separations}`, `erdos670.tex:135-143`):
    `Papers.arxiv_2604_15305.cyclicSep`,
    `Papers.arxiv_2604_15305.separations_unique`,
    `Papers.arxiv_2604_15305.powersetCardTwoEquivIcc`.
  - `Proposition 4` (`\label{prop:profile-realization}`, `erdos670.tex:154-172`,
    `\eqref{eq:distance-formula-general}`):
    `Papers.arxiv_2604_15305.cyclicProfileVec`, `Papers.arxiv_2604_15305.profileDist`,
    `Papers.arxiv_2604_15305.dist_cyclicProfileVec_sq`,
    `Papers.arxiv_2604_15305.dist_cyclicProfileVec_eq`,
    `Papers.arxiv_2604_15305.pairwiseDistances_multiset_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15305

open Finset

/-! ### 1. Separated-Distance Configurations and Erdős's Conjecture -/

/-- A finite point set `S` has mutually `1`-separated distances if for every two distinct
unordered pairs `{x, y} ≠ {x', y'}` of distinct points from `S`, we have
`|dist x y - dist x' y'| ≥ 1`. -/
@[expose] def IsSeparatedDistances {X : Type*} [Dist X] (S : Finset X) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ x' ∈ S, ∀ y' ∈ S, x' ≠ y' →
    ¬ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) → 1 ≤ |dist x y - dist x' y'|

/-- Definitional unfolding of `IsSeparatedDistances`. -/
lemma isSeparatedDistances_def {X : Type*} [Dist X] (S : Finset X) :
    IsSeparatedDistances S =
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ x' ∈ S, ∀ y' ∈ S, x' ≠ y' →
        ¬ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) → 1 ≤ |dist x y - dist x' y'|) := rfl

/-- Characterization of `IsSeparatedDistances` using two-element `Finset` unordered pairs
`({x, y} : Finset X) ≠ {x', y'}`. -/
theorem isSeparatedDistances_iff_finset {X : Type*} [Dist X] [DecidableEq X] (S : Finset X) :
    IsSeparatedDistances S ↔
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ x' ∈ S, ∀ y' ∈ S, x' ≠ y' →
        ({x, y} : Finset X) ≠ {x', y'} → 1 ≤ |dist x y - dist x' y'| := by
  refine ⟨fun h x hx y hy hxy x' hx' y' hy' hxy' hne ↦ ?_,
    fun h x hx y hy hxy x' hx' y' hy' hxy' hne ↦ ?_⟩
  · refine h x hx y hy hxy x' hx' y' hy' hxy' ?_
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne rfl
    · exact hne (Finset.pair_comm x y)
  · refine h x hx y hy hxy x' hx' y' hy' hxy' fun heq ↦ hne ?_
    have hmem1 : x ∈ ({x', y'} : Finset X) := heq ▸ mem_insert_self x {y}
    have hmem2 : y ∈ ({x', y'} : Finset X) := heq ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with h1 | h2
    · exact (hxy h1.symm).elim
    · exact Or.inl ⟨rfl, h2⟩
    · exact Or.inr ⟨rfl, h1⟩
    · exact (hxy h2.symm).elim

/-- The dimension-free Erdős diameter conjecture for separated distances: for every `ε > 0`,
for all sufficiently large `n`, every `n`-point `1`-separated set `C` in any Euclidean space
`ℝ^d` satisfies `diam(C) ≥ (1 - ε) * n ^ 2`. -/
@[expose] def DimensionFreeErdosDiameterConjecture : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ,
    ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
      #C = n → IsSeparatedDistances C →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (C : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `DimensionFreeErdosDiameterConjecture`. -/
lemma dimensionFreeErdosDiameterConjecture_def :
    DimensionFreeErdosDiameterConjecture =
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ,
        ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
          #C = n → IsSeparatedDistances C →
            (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (C : Set (EuclideanSpace ℝ (Fin d)))) :=
  rfl

/-! ### 2. Singer Difference Sets and Cyclic Separations -/

/-- Modulus `m(q) = q ^ 2 + q + 1` of the Singer cyclic difference set of order `q`. -/
@[expose] def singerM (q : ℕ) : ℕ := q ^ 2 + q + 1

/-- Definitional unfolding of `singerM`. -/
lemma singerM_def (q : ℕ) : singerM q = q ^ 2 + q + 1 := rfl

/-- Number of pairs `N(q) = (m(q) - 1) / 2 = (q + 1).choose 2`. -/
@[expose] def singerPairCount (q : ℕ) : ℕ := (singerM q - 1) / 2

/-- Definitional unfolding of `singerPairCount`. -/
lemma singerPairCount_def (q : ℕ) : singerPairCount q = (singerM q - 1) / 2 := rfl

lemma singerM_odd (q : ℕ) : Odd (singerM q) := by
  rw [singerM_def]
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨2 * k ^ 2 + k, by ring⟩
  · exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩

lemma singerM_eq_two_mul_add_one (q : ℕ) : singerM q = 2 * singerPairCount q + 1 := by
  rw [singerPairCount_def, singerM_def]
  have h1 : q ^ 2 + q + 1 - 1 = q * (q + 1) := by
    rw [Nat.add_sub_cancel]; ring
  rw [h1]
  have heven : 2 ∣ q * (q + 1) := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  rcases heven with ⟨k, hk⟩
  rw [hk, Nat.mul_div_cancel_left _ (by omega)]
  omega

lemma singerPairCount_eq_choose (q : ℕ) : singerPairCount q = (q + 1).choose 2 := by
  rw [singerPairCount_def, singerM_def, Nat.add_sub_cancel, Nat.choose_two_right]
  have : q ^ 2 + q = (q + 1) * q := by ring
  rw [this, Nat.add_sub_cancel]

lemma two_mul_singerPairCount_eq (q : ℕ) :
    2 * singerPairCount q = (q + 1) ^ 2 - (q + 1) := by
  have hm := singerM_eq_two_mul_add_one q
  have hsq : (q + 1) ^ 2 = (q ^ 2 + q) + (q + 1) := by ring
  have hsub : (q + 1) ^ 2 - (q + 1) = q ^ 2 + q := by omega
  rw [hsub]
  rw [singerM_def] at hm
  omega

lemma singerM_ge_seven {q : ℕ} (hq : IsPrimePow q) : 7 ≤ singerM q := by
  have hq2 : 2 ≤ q := hq.two_le
  rw [singerM_def]
  nlinarith

lemma singerPairCount_ge_three {q : ℕ} (hq : IsPrimePow q) : 3 ≤ singerPairCount q := by
  have hm := singerM_ge_seven hq
  have heq := singerM_eq_two_mul_add_one q
  omega

/-- `singerM q = q ^ 2 + q + 1` is nonzero for every `q : ℕ`. -/
instance instNeZeroSingerM (q : ℕ) : NeZero (singerM q) :=
  ⟨by rw [singerM_def]; positivity⟩

/-- For every prime power `q`, putting `m = q^2 + q + 1`, there exists a subset `D ⊆ ZMod m`
of cardinality `q + 1` such that every nonzero residue `r` has a unique representation `r = a - b`
with `a, b ∈ D`. -/
theorem singer_difference_set {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (singerM q)),
      #D = q + 1 ∧
      ∀ r : ZMod (singerM q), r ≠ 0 →
        ∃! p : ZMod (singerM q) × ZMod (singerM q), p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = r := by
  dsimp only [singerM]
  refine ⟨Finset.singerDifferenceSet q, Finset.card_singerDifferenceSet hq, fun r hr ↦ ?_⟩
  have hD := Finset.isDifferenceSet_singerDifferenceSet hq
  have hcard := hD.card_filter_sub_eq hr
  rcases Finset.card_eq_one.mp hcard with ⟨⟨a, b⟩, hab⟩
  have hmem : (a, b) ∈ (Finset.singerDifferenceSet q ×ˢ Finset.singerDifferenceSet q).filter
      (fun p ↦ p.1 - p.2 = r) := by
    rw [hab]; exact mem_singleton_self _
  rw [mem_filter, mem_product] at hmem
  refine ⟨(a, b), ⟨hmem.1.1, hmem.1.2, hmem.2⟩, fun ⟨a', b'⟩ ⟨ha', hb', hsub'⟩ ↦ ?_⟩
  have hmem' : (a', b') ∈ (Finset.singerDifferenceSet q ×ˢ Finset.singerDifferenceSet q).filter
      (fun p ↦ p.1 - p.2 = r) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha', hb'⟩, hsub'⟩
  rw [hab, mem_singleton] at hmem'
  exact hmem'

/-- Canonical Singer `(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (singerM q)`. -/
noncomputable def singerSet (q : ℕ) : Finset (ZMod (singerM q)) :=
  Finset.singerDifferenceSet q

lemma singerSet_def (q : ℕ) : singerSet q = Finset.singerDifferenceSet q := by
  rw [singerSet]

lemma isDifferenceSet_singerSet {q : ℕ} (hq : IsPrimePow q) :
    (singerSet q).IsDifferenceSet (singerM q) (q + 1) 1 := by
  rw [singerSet_def]
  exact Finset.isDifferenceSet_singerDifferenceSet hq

@[simp, grind =]
lemma card_singerSet {q : ℕ} (hq : IsPrimePow q) : #(singerSet q) = q + 1 := by
  rw [singerSet_def]
  exact Finset.card_singerDifferenceSet hq

/-- Cyclic separation of `t, u : ZMod m`, defined as `min (t - u).val (u - t).val`. When `m` is
odd and `t ≠ u`, this is the unique integer `s ∈ {1, ..., (m - 1) / 2}` such that
`t - u = ±s` in `ZMod m`. -/
@[expose] def cyclicSep (m : ℕ) (t u : ZMod m) : ℕ :=
  min (t - u).val (u - t).val

lemma cyclicSep_def (m : ℕ) (t u : ZMod m) :
    cyclicSep m t u = min (t - u).val (u - t).val := rfl

lemma cyclicSep_comm (m : ℕ) (t u : ZMod m) :
    cyclicSep m t u = cyclicSep m u t :=
  min_comm _ _

lemma cyclicSep_mem_Icc {m : ℕ} [NeZero m] (hm : Odd m) {t u : ZMod m} (htu : t ≠ u) :
    cyclicSep m t u ∈ Finset.Icc 1 ((m - 1) / 2) := by
  have hd : t - u ≠ 0 := sub_ne_zero.mpr htu
  have : NeZero (t - u) := ⟨hd⟩
  have hneg : u - t = -(t - u) := (neg_sub t u).symm
  have hval_neg : (u - t).val = m - (t - u).val := by
    rw [hneg, ZMod.val_neg_of_ne_zero]
  have hpos : 0 < (t - u).val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
  have hlt : (t - u).val < m := ZMod.val_lt _
  rcases hm with ⟨N, rfl⟩
  rw [Finset.mem_Icc, cyclicSep_def, hval_neg]
  omega

lemma sub_eq_cyclicSep_or_neg {m : ℕ} [NeZero m] {t u : ZMod m} :
    t - u = (cyclicSep m t u : ZMod m) ∨ t - u = -(cyclicSep m t u : ZMod m) := by
  rw [cyclicSep_def]
  rcases le_total (t - u).val (u - t).val with h | h
  · rw [min_eq_left h]
    exact Or.inl (ZMod.natCast_zmod_val _).symm
  · rw [min_eq_right h]
    refine Or.inr ?_
    rw [ZMod.natCast_zmod_val, neg_sub]

lemma cyclicSep_eq_of_sub_eq {m : ℕ} [NeZero m] {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ (m - 1) / 2)
    {t u : ZMod m} (h : t - u = (s : ZMod m) ∨ t - u = -(s : ZMod m)) :
    cyclicSep m t u = s := by
  have hsm : s < m := by omega
  have hneg : u - t = -(t - u) := (neg_sub t u).symm
  rcases h with h | h
  · have h1 : (t - u).val = s := by
      rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hsm]
    have hd : t - u ≠ 0 := by
      rw [h, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hs1 hsm
    have : NeZero (t - u) := ⟨hd⟩
    have h2 : (u - t).val = m - s := by rw [hneg, ZMod.val_neg_of_ne_zero, h1]
    rw [cyclicSep_def, h1, h2]
    omega
  · have hu : u - t = (s : ZMod m) := by rw [hneg, h, neg_neg]
    have h1 : (u - t).val = s := by
      rw [hu, ZMod.val_natCast, Nat.mod_eq_of_lt hsm]
    have hd : u - t ≠ 0 := by
      rw [hu, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hs1 hsm
    have : NeZero (u - t) := ⟨hd⟩
    have h2 : (t - u).val = m - s := by
      have : t - u = -(u - t) := (neg_sub u t).symm
      rw [this, ZMod.val_neg_of_ne_zero, h1]
    rw [cyclicSep_def, h1, h2]
    omega

/-- Unordered-pair separation predicate: `P` is a two-element set `{a, b}` with cyclic separation
`s`. -/
@[expose] def HasPairSeparation {m : ℕ} (P : Finset (ZMod m)) (s : ℕ) : Prop :=
  ∃ a b, a ≠ b ∧ P = {a, b} ∧ (a - b = (s : ZMod m) ∨ a - b = -(s : ZMod m))

lemma hasPairSeparation_def {m : ℕ} (P : Finset (ZMod m)) (s : ℕ) :
    HasPairSeparation P s =
      (∃ a b, a ≠ b ∧ P = {a, b} ∧ (a - b = (s : ZMod m) ∨ a - b = -(s : ZMod m))) := rfl

lemma hasPairSeparation_cyclicSep {m : ℕ} [NeZero m] {a b : ZMod m} (hab : a ≠ b) :
    HasPairSeparation {a, b} (cyclicSep m a b) :=
  ⟨a, b, hab, rfl, sub_eq_cyclicSep_or_neg⟩

private lemma hasPairSeparation_pair_eq_cyclicSep {m : ℕ} [NeZero m] {a b : ZMod m} {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ (m - 1) / 2) (hP : HasPairSeparation {a, b} s) :
    cyclicSep m a b = s := by
  rcases hP with ⟨x, y, hxy, hpair, hsub⟩
  have hxy_sep := cyclicSep_eq_of_sub_eq hs1 hs2 hsub
  have hx : x ∈ ({a, b} : Finset (ZMod m)) := by rw [hpair]; exact mem_insert_self x {y}
  have hy : y ∈ ({a, b} : Finset (ZMod m)) := by
    rw [hpair]; exact mem_insert_of_mem (mem_singleton_self y)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hxy_sep
  · rw [cyclicSep_comm]; exact hxy_sep
  · exact (hxy rfl).elim

/-- Given a `(q^2 + q + 1, q + 1, 1)`-difference set `D` in `ZMod m` with `m = q^2 + q + 1`,
and `N = (m - 1) / 2`, for every `s ∈ {1, ..., N}` there is a unique unordered pair `P ⊆ D`
(`P ∈ D.powersetCard 2`) with cyclic separation `s`. -/
theorem separations_unique {q : ℕ} {D : Finset (ZMod (singerM q))}
    (hD : D.IsDifferenceSet (singerM q) (q + 1) 1) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 (singerPairCount q)) :
    ∃! P : Finset (ZMod (singerM q)), P ∈ D.powersetCard 2 ∧ HasPairSeparation P s := by
  rw [Finset.mem_Icc] at hs
  have hm : singerM q = 2 * singerPairCount q + 1 := singerM_eq_two_mul_add_one q
  have hs_ne : (s : ZMod (singerM q)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hs.1 (by omega)
  have hcard1 := hD.card_filter_sub_eq hs_ne
  rcases Finset.card_eq_one.mp hcard1 with ⟨⟨a, b⟩, hab⟩
  have hmem : (a, b) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = (s : ZMod (singerM q)) := by
    rw [hab]; exact mem_singleton_self _
  rw [mem_filter, mem_product] at hmem
  have hab_ne : a ≠ b := by
    intro h; subst h; simp only [sub_self] at hmem; exact hs_ne hmem.2.symm
  refine ⟨{a, b}, ⟨mem_powersetCard.mpr ⟨?_, card_pair hab_ne⟩,
      ⟨a, b, hab_ne, rfl, Or.inl hmem.2⟩⟩, ?_⟩
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> [exact hmem.1.1; exact hmem.1.2]
  · intro P' ⟨hP'mem, hP'sep⟩
    rcases hP'sep with ⟨x, y, hxy, rfl, hsub⟩
    rw [mem_powersetCard] at hP'mem
    have hxD : x ∈ D := hP'mem.1 (mem_insert_self x {y})
    have hyD : y ∈ D := hP'mem.1 (mem_insert_of_mem (mem_singleton_self y))
    rcases hsub with hsub | hsub
    · have hp : (x, y) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = (s : ZMod (singerM q)) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hxD, hyD⟩, hsub⟩
      rw [hab, mem_singleton] at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      rfl
    · have hyx : y - x = (s : ZMod (singerM q)) := by rw [← neg_sub x y, hsub, neg_neg]
      have hp : (y, x) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = (s : ZMod (singerM q)) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hyD, hxD⟩, hyx⟩
      rw [hab, mem_singleton] at hp
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact Finset.pair_comm x y

/-- Helper extracting the canonical two elements from `P ∈ D.powersetCard 2`. -/
private noncomputable def pairSeparation {m : ℕ} (P : Finset (ZMod m)) : ℕ :=
  let := Classical.decEq (ZMod m)
  if _h : #P = 2 then
    match P.toList with
    | a :: b :: _ => cyclicSep m a b
    | _ => 0
  else 0

private lemma pairSeparation_pair {m : ℕ} {a b : ZMod m} (hab : a ≠ b) :
    pairSeparation ({a, b} : Finset (ZMod m)) = cyclicSep m a b := by
  classical
  have hcard : #({a, b} : Finset (ZMod m)) = 2 := card_pair hab
  simp only [pairSeparation, hcard, ↓reduceDIte]
  have hlen : ({a, b} : Finset (ZMod m)).toList.length = 2 := by
    rw [length_toList, hcard]
  cases hl : ({a, b} : Finset (ZMod m)).toList with
  | nil => simp [hl] at hlen
  | cons x t =>
    cases t with
    | nil => simp [hl] at hlen
    | cons y t' =>
      cases t' with
      | cons _ _ => simp [hl] at hlen
      | nil =>
        have hnd : ({a, b} : Finset (ZMod m)).toList.Nodup := nodup_toList _
        rw [hl] at hnd
        have hxy : x ≠ y := by
          intro h; subst h; simp at hnd
        have hx : x ∈ ({a, b} : Finset (ZMod m)) := by rw [← mem_toList, hl]; simp
        have hy : y ∈ ({a, b} : Finset (ZMod m)) := by rw [← mem_toList, hl]; simp
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · rfl
        · exact cyclicSep_comm _ _ _
        · exact (hxy rfl).elim

/-- Canonical bijection between unordered pairs `{a, b} ⊆ D` (`D.powersetCard 2`) and cyclic
separations `s ∈ Finset.Icc 1 (singerPairCount q)`. -/
noncomputable def powersetCardTwoEquivIcc {q : ℕ}
    {D : Finset (ZMod (singerM q))} (hD : D.IsDifferenceSet (singerM q) (q + 1) 1) :
    {P // P ∈ D.powersetCard 2} ≃ {s // s ∈ Finset.Icc 1 (singerPairCount q)} := by
  classical
  refine Equiv.ofBijective
    (fun P ↦ ⟨pairSeparation P.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨a, b, hab, hP⟩ := card_eq_two.mp (mem_powersetCard.mp P.2).2
    rw [hP, pairSeparation_pair hab]
    have hIcc := cyclicSep_mem_Icc (singerM_odd q) hab
    rwa [singerPairCount_def]
  · intro P₁ P₂ hEq
    have hval : pairSeparation P₁.1 = pairSeparation P₂.1 := congrArg Subtype.val hEq
    obtain ⟨a₁, b₁, hab₁, hP₁⟩ := card_eq_two.mp (mem_powersetCard.mp P₁.2).2
    obtain ⟨a₂, b₂, hab₂, hP₂⟩ := card_eq_two.mp (mem_powersetCard.mp P₂.2).2
    rw [hP₁, hP₂, pairSeparation_pair hab₁, pairSeparation_pair hab₂] at hval
    have hs : cyclicSep (singerM q) a₁ b₁ ∈ Finset.Icc 1 (singerPairCount q) := by
      simpa [singerPairCount_def] using cyclicSep_mem_Icc (singerM_odd q) hab₁
    have huniq := separations_unique hD hs
    have h1 : P₁.1 ∈ D.powersetCard 2 ∧ HasPairSeparation P₁.1 (cyclicSep (singerM q) a₁ b₁) :=
      ⟨P₁.2, hP₁ ▸ hasPairSeparation_cyclicSep hab₁⟩
    have h2 : P₂.1 ∈ D.powersetCard 2 ∧ HasPairSeparation P₂.1 (cyclicSep (singerM q) a₁ b₁) :=
      ⟨P₂.2, hP₂ ▸ (hval ▸ hasPairSeparation_cyclicSep hab₂)⟩
    exact Subtype.ext (huniq.unique h1 h2)
  · intro ⟨s, hs⟩
    rcases (separations_unique hD hs).exists with ⟨P, ⟨hPmem, hPsep⟩⟩
    refine ⟨⟨P, hPmem⟩, Subtype.ext ?_⟩
    obtain ⟨a, b, hab, hP⟩ := card_eq_two.mp (mem_powersetCard.mp hPmem).2
    change pairSeparation P = s
    rw [hP, pairSeparation_pair hab]
    rw [Finset.mem_Icc, singerPairCount_def] at hs
    exact hasPairSeparation_pair_eq_cyclicSep hs.1 hs.2 (hP ▸ hPsep)

lemma powersetCardTwoEquivIcc_apply_pair {q : ℕ}
    {D : Finset (ZMod (singerM q))} (hD : D.IsDifferenceSet (singerM q) (q + 1) 1)
    {a b : ZMod (singerM q)} (hab : a ≠ b)
    (hmem : ({a, b} : Finset (ZMod (singerM q))) ∈ D.powersetCard 2) :
    (powersetCardTwoEquivIcc hD ⟨{a, b}, hmem⟩).1 = cyclicSep (singerM q) a b := by
  change pairSeparation ({a, b} : Finset (ZMod (singerM q))) = _
  exact pairSeparation_pair hab

/-- The image of a two-element subset `P ⊆ D` under `powersetCardTwoEquivIcc hD` is the cyclic
separation of `P`. -/
theorem powersetCardTwoEquivIcc_hasPairSeparation {q : ℕ}
    {D : Finset (ZMod (singerM q))} (hD : D.IsDifferenceSet (singerM q) (q + 1) 1)
    (P : {P // P ∈ D.powersetCard 2}) :
    HasPairSeparation P.1 (powersetCardTwoEquivIcc hD P).1 := by
  obtain ⟨a, b, hab, hP⟩ := card_eq_two.mp (mem_powersetCard.mp P.2).2
  have heq : (powersetCardTwoEquivIcc hD P).1 = cyclicSep (singerM q) a b := by
    have hsub : P = ⟨{a, b}, hP ▸ P.2⟩ := Subtype.ext hP
    rw [hsub]
    exact powersetCardTwoEquivIcc_apply_pair hD hab _
  rw [heq]
  simpa [hP] using hasPairSeparation_cyclicSep hab

/-- The inverse of `powersetCardTwoEquivIcc hD` maps each cyclic separation `s ∈ {1, ..., N}` to
the unique pair in `D` with separation `s`. -/
theorem powersetCardTwoEquivIcc_symm_hasPairSeparation {q : ℕ}
    {D : Finset (ZMod (singerM q))} (hD : D.IsDifferenceSet (singerM q) (q + 1) 1)
    (s : {s // s ∈ Finset.Icc 1 (singerPairCount q)}) :
    HasPairSeparation ((powersetCardTwoEquivIcc hD).symm s).1 s.1 := by
  have h := powersetCardTwoEquivIcc_hasPairSeparation hD ((powersetCardTwoEquivIcc hD).symm s)
  rwa [(powersetCardTwoEquivIcc hD).apply_symm_apply] at h

/-- Characterization of `powersetCardTwoEquivIcc hD` by `HasPairSeparation`. -/
theorem powersetCardTwoEquivIcc_eq_iff {q : ℕ}
    {D : Finset (ZMod (singerM q))} (hD : D.IsDifferenceSet (singerM q) (q + 1) 1)
    (P : {P // P ∈ D.powersetCard 2}) (s : {s // s ∈ Finset.Icc 1 (singerPairCount q)}) :
    powersetCardTwoEquivIcc hD P = s ↔ HasPairSeparation P.1 s.1 := by
  refine ⟨fun h ↦ h ▸ powersetCardTwoEquivIcc_hasPairSeparation hD P, fun h ↦ ?_⟩
  have hs := powersetCardTwoEquivIcc_symm_hasPairSeparation hD s
  have huniq := separations_unique hD s.2
  have hP_eq : P = (powersetCardTwoEquivIcc hD).symm s :=
    Subtype.ext (huniq.unique ⟨P.2, h⟩ ⟨((powersetCardTwoEquivIcc hD).symm s).2, hs⟩)
  rw [hP_eq, (powersetCardTwoEquivIcc hD).apply_symm_apply]

/-! ### 3. Weighted Regular `m`-Gon Embeddings in `ℝ^{2N}` -/

/-- Auxiliary equivalence `Fin (2 * N) ≃ Fin N × Fin 2` splitting coordinates into `N` planar
blocks. -/
private def finTwoMulEquiv (N : ℕ) : Fin (2 * N) ≃ Fin N × Fin 2 where
  toFun j := (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, by omega⟩)
  invFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  left_inv j := by ext; simp; omega
  right_inv p := by ext <;> simp <;> omega

/-- Embedding of `t : ZMod m` on the weighted product of regular `m`-gons in `ℝ^{2N}`:
for each `r = 1, ..., N`, the `r`-th 2D block has coordinates
`(√(W r / 2) * cos (2π r t / m), √(W r / 2) * sin (2π r t / m))`. -/
@[expose] noncomputable def cyclicProfileVec (W : ℕ → ℝ) (m N : ℕ) (t : ZMod m) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 fun j : Fin (2 * N) ↦
    let r : ℕ := j.1 / 2 + 1
    let θ : ℝ := 2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (m : ℝ)
    if j.1 % 2 = 0 then Real.sqrt (W r / 2) * Real.cos θ
    else Real.sqrt (W r / 2) * Real.sin θ

/-- Definitional coordinate evaluation of `cyclicProfileVec`. -/
lemma cyclicProfileVec_apply (W : ℕ → ℝ) (m N : ℕ) (t : ZMod m) (j : Fin (2 * N)) :
    cyclicProfileVec W m N t j =
      if j.1 % 2 = 0 then
        Real.sqrt (W (j.1 / 2 + 1) / 2) *
          Real.cos (2 * Real.pi * ((j.1 / 2 + 1 : ℕ) : ℝ) * (t.val : ℝ) / (m : ℝ))
      else
        Real.sqrt (W (j.1 / 2 + 1) / 2) *
          Real.sin (2 * Real.pi * ((j.1 / 2 + 1 : ℕ) : ℝ) * (t.val : ℝ) / (m : ℝ)) :=
  rfl

/-- Target distance `d_s = √(∑_{r=1}^N W_r (1 - cos(2π r s / m)))` at separation `s`. -/
@[expose] noncomputable def profileDist (W : ℕ → ℝ) (m N s : ℕ) : ℝ :=
  Real.sqrt (∑ r ∈ Finset.Icc 1 N, W r * (1 - Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / m)))

lemma profileDist_def (W : ℕ → ℝ) (m N s : ℕ) :
    profileDist W m N s =
      Real.sqrt
        (∑ r ∈ Finset.Icc 1 N, W r * (1 - Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / m))) :=
  rfl

lemma profileDist_nonneg (W : ℕ → ℝ) (m N s : ℕ) : 0 ≤ profileDist W m N s :=
  Real.sqrt_nonneg _

private lemma cos_two_pi_mul_sub_eq {m r s : ℕ} [NeZero m] {t u : ZMod m}
    (h : t - u = (s : ZMod m) ∨ t - u = -(s : ZMod m)) :
    Real.cos (2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (m : ℝ) -
      2 * Real.pi * (r : ℝ) * (u.val : ℝ) / (m : ℝ)) =
      Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hdvd : ∀ a b : ℤ, (a : ZMod m) = (b : ZMod m) → ∃ k : ℤ, a = b + k * (m : ℤ) := by
    intro a b hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    rcases hab with ⟨k, hk⟩
    exact ⟨-k, by linarith⟩
  have hcast : (((t.val : ℤ) - (u.val : ℤ) : ℤ) : ZMod m) = t - u := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rcases h with h | h
  · have h' : (((t.val : ℤ) - (u.val : ℤ) : ℤ) : ZMod m) = ((s : ℤ) : ZMod m) := by
      rw [hcast, h]; push_cast; rfl
    rcases hdvd _ _ h' with ⟨k, hk⟩
    have hreal : (t.val : ℝ) - (u.val : ℝ) = (s : ℝ) + (k : ℝ) * (m : ℝ) := by
      exact_mod_cast hk
    have harg : 2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (m : ℝ) -
        2 * Real.pi * (r : ℝ) * (u.val : ℝ) / (m : ℝ) =
        2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ) + ((k * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      calc
        2 * Real.pi * r * t.val / m - 2 * Real.pi * r * u.val / m
            = 2 * Real.pi * r * (t.val - u.val) / m := by ring
        _ = 2 * Real.pi * r * (s + k * m) / m := by rw [hreal]
        _ = 2 * Real.pi * r * s / m + (k * r : ℝ) * (2 * Real.pi) := by field_simp
        _ = 2 * Real.pi * r * s / m + ((k * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  · have h' : (((t.val : ℤ) - (u.val : ℤ) : ℤ) : ZMod m) = ((-(s : ℤ) : ℤ) : ZMod m) := by
      rw [hcast, h]; push_cast; rfl
    rcases hdvd _ _ h' with ⟨k, hk⟩
    have hreal : (t.val : ℝ) - (u.val : ℝ) = -(s : ℝ) + (k : ℝ) * (m : ℝ) := by
      exact_mod_cast hk
    have harg : 2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (m : ℝ) -
        2 * Real.pi * (r : ℝ) * (u.val : ℝ) / (m : ℝ) =
        -(2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ)) +
          ((k * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      calc
        2 * Real.pi * r * t.val / m - 2 * Real.pi * r * u.val / m
            = 2 * Real.pi * r * (t.val - u.val) / m := by ring
        _ = 2 * Real.pi * r * (-s + k * m) / m := by rw [hreal]
        _ = -(2 * Real.pi * r * s / m) + (k * r : ℝ) * (2 * Real.pi) := by field_simp
        _ = -(2 * Real.pi * r * s / m) + ((k * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Distance formula for weighted regular `m`-gon embeddings: if `W_r ≥ 0` for `1 ≤ r ≤ N` and
`t - u ≡ ±s (mod m)`, then `‖v_t - v_u‖ ^ 2 = ∑_{r=1}^N W_r (1 - cos(2π r s / m))`. -/
theorem dist_cyclicProfileVec_sq {W : ℕ → ℝ} {m N s : ℕ} [NeZero m]
    (hW : ∀ r ∈ Finset.Icc 1 N, 0 ≤ W r) {t u : ZMod m}
    (h : t - u = (s : ZMod m) ∨ t - u = -(s : ZMod m)) :
    dist (cyclicProfileVec W m N t) (cyclicProfileVec W m N u) ^ 2 =
      ∑ r ∈ Finset.Icc 1 N, W r * (1 - Real.cos (2 * Real.pi * (r : ℝ) * (s : ℝ) / (m : ℝ))) := by
  rw [EuclideanSpace.dist_sq_eq]
  rw [Fintype.sum_equiv (finTwoMulEquiv N) _
    (fun p ↦ |cyclicProfileVec W m N t ((finTwoMulEquiv N).symm p) -
      cyclicProfileVec W m N u ((finTwoMulEquiv N).symm p)| ^ 2)
    (fun j ↦ by rw [Real.dist_eq, (finTwoMulEquiv N).symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hblock : ∀ i : Fin N,
      (∑ b : Fin 2,
        |cyclicProfileVec W m N t ((finTwoMulEquiv N).symm (i, b)) -
          cyclicProfileVec W m N u ((finTwoMulEquiv N).symm (i, b))| ^ 2) =
      W (i.1 + 1) * (1 - Real.cos (2 * Real.pi * ((i.1 + 1 : ℕ) : ℝ) * (s : ℝ) / (m : ℝ))) := by
    intro i
    rw [Fin.sum_univ_two]
    have h0_div : (2 * i.1 + (0 : Fin 2).1) / 2 = i.1 := by omega
    have h0_mod : (2 * i.1 + (0 : Fin 2).1) % 2 = 0 := by omega
    have h1_div : (2 * i.1 + (1 : Fin 2).1) / 2 = i.1 := by omega
    have h1_mod : (2 * i.1 + (1 : Fin 2).1) % 2 = 1 := by omega
    simp only [finTwoMulEquiv, Equiv.coe_fn_symm_mk, cyclicProfileVec_apply, h0_div, h0_mod,
      h1_div, h1_mod, ↓reduceIte, one_ne_zero, sq_abs]
    set r : ℕ := i.1 + 1
    set α : ℝ := 2 * Real.pi * (r : ℝ) * (t.val : ℝ) / (m : ℝ)
    set β : ℝ := 2 * Real.pi * (r : ℝ) * (u.val : ℝ) / (m : ℝ)
    have hr : r ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, i.2⟩
    have hWr : 0 ≤ W r / 2 := div_nonneg (hW r hr) (by norm_num)
    have htrig :
        (Real.sqrt (W r / 2) * Real.cos α - Real.sqrt (W r / 2) * Real.cos β) ^ 2 +
          (Real.sqrt (W r / 2) * Real.sin α - Real.sqrt (W r / 2) * Real.sin β) ^ 2 =
        W r * (1 - Real.cos (α - β)) := by
      have hsq : Real.sqrt (W r / 2) ^ 2 = W r / 2 := Real.sq_sqrt hWr
      have hcs1 : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      have hcs2 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
      have hsub : Real.cos (α - β) = Real.cos α * Real.cos β + Real.sin α * Real.sin β :=
        Real.cos_sub α β
      calc
        (Real.sqrt (W r / 2) * Real.cos α - Real.sqrt (W r / 2) * Real.cos β) ^ 2 +
            (Real.sqrt (W r / 2) * Real.sin α - Real.sqrt (W r / 2) * Real.sin β) ^ 2
            = Real.sqrt (W r / 2) ^ 2 *
                ((Real.cos α ^ 2 + Real.sin α ^ 2) + (Real.cos β ^ 2 + Real.sin β ^ 2) -
                  2 * (Real.cos α * Real.cos β + Real.sin α * Real.sin β)) := by ring
        _ = (W r / 2) * (1 + 1 - 2 * Real.cos (α - β)) := by rw [hsq, hcs1, hcs2, hsub]
        _ = W r * (1 - Real.cos (α - β)) := by ring
    rw [htrig, cos_two_pi_mul_sub_eq h]
  simp_rw [hblock]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, i.2⟩
  · intro i₁ _ i₂ _ h; ext; omega
  · intro r hr
    rw [Finset.mem_Icc] at hr
    exact ⟨⟨r - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _; rfl

/-- Exact Euclidean distance between `cyclicProfileVec W m N t` and `cyclicProfileVec W m N u`
when `t - u ≡ ±s (mod m)`. -/
theorem dist_cyclicProfileVec_eq {W : ℕ → ℝ} {m N s : ℕ} [NeZero m]
    (hW : ∀ r ∈ Finset.Icc 1 N, 0 ≤ W r) {t u : ZMod m}
    (h : t - u = (s : ZMod m) ∨ t - u = -(s : ZMod m)) :
    dist (cyclicProfileVec W m N t) (cyclicProfileVec W m N u) = profileDist W m N s := by
  have hsq := dist_cyclicProfileVec_sq hW h
  have hd : 0 ≤ dist (cyclicProfileVec W m N t) (cyclicProfileVec W m N u) := dist_nonneg
  rw [profileDist_def, ← hsq, Real.sqrt_sq hd]

/-- Distance between `f a` and `f b` for a two-element set `{a, b}` (and `0` if `#P ≠ 2`). -/
noncomputable def pairDistOn {α X : Type*} [Dist X] (f : α → X) (P : Finset α) : ℝ :=
  if _h : #P = 2 then
    match P.toList with
    | a :: b :: _ => dist (f a) (f b)
    | _ => 0
  else 0

lemma pairDistOn_def {α X : Type*} [Dist X] (f : α → X) (P : Finset α) :
    pairDistOn f P =
      if _h : #P = 2 then
        match P.toList with
        | a :: b :: _ => dist (f a) (f b)
        | _ => 0
      else 0 := by
  rw [pairDistOn]
  rfl

lemma pairDistOn_pair {α X : Type*} [PseudoMetricSpace X] [DecidableEq α]
    (f : α → X) {a b : α} (hab : a ≠ b) :
    pairDistOn f ({a, b} : Finset α) = dist (f a) (f b) := by
  have hcard : #({a, b} : Finset α) = 2 := card_pair hab
  simp only [pairDistOn, hcard, ↓reduceDIte]
  have hlen : ({a, b} : Finset α).toList.length = 2 := by rw [length_toList, hcard]
  cases hl : ({a, b} : Finset α).toList with
  | nil => simp [hl] at hlen
  | cons x t =>
    cases t with
    | nil => simp [hl] at hlen
    | cons y t' =>
      cases t' with
      | cons _ _ => simp [hl] at hlen
      | nil =>
        have hnd : ({a, b} : Finset α).toList.Nodup := nodup_toList _
        rw [hl] at hnd
        have hxy : x ≠ y := by intro h; subst h; simp at hnd
        have hx : x ∈ ({a, b} : Finset α) := by rw [← mem_toList, hl]; simp
        have hy : y ∈ ({a, b} : Finset α) := by rw [← mem_toList, hl]; simp
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · rfl
        · exact dist_comm _ _
        · exact (hxy rfl).elim

/-- For a Singer `(m, q+1, 1)`-difference set `D` and nonnegative weights `W`, the multiset of
pairwise distances `dist (v_a) (v_b)` over unordered pairs `{a, b} ⊆ D` equals `{d_1, ..., d_N}`
as a multiset. -/
theorem pairwiseDistances_multiset_eq {q : ℕ} {D : Finset (ZMod (singerM q))}
    (hD : D.IsDifferenceSet (singerM q) (q + 1) 1) {W : ℕ → ℝ}
    (hW : ∀ r ∈ Finset.Icc 1 (singerPairCount q), 0 ≤ W r) :
    (D.powersetCard 2).val.map (pairDistOn (cyclicProfileVec W (singerM q) (singerPairCount q))) =
    (Finset.Icc 1 (singerPairCount q)).val.map
      (profileDist W (singerM q) (singerPairCount q)) := by
  have hf_eq : ∀ P : {P // P ∈ D.powersetCard 2},
      pairDistOn (cyclicProfileVec W (singerM q) (singerPairCount q)) P.1 =
        profileDist W (singerM q) (singerPairCount q) (powersetCardTwoEquivIcc hD P).1 := by
    rintro ⟨P, hP⟩
    obtain ⟨a, b, hab, hPeq⟩ := card_eq_two.mp (mem_powersetCard.mp hP).2
    have heq_sep : (powersetCardTwoEquivIcc hD ⟨P, hP⟩).1 = cyclicSep (singerM q) a b := by
      change pairSeparation P = cyclicSep (singerM q) a b
      rw [hPeq, pairSeparation_pair hab]
    rw [heq_sep]
    dsimp only
    rw [hPeq, pairDistOn_pair _ hab]
    exact dist_cyclicProfileVec_eq hW sub_eq_cyclicSep_or_neg
  have h1 : (D.powersetCard 2).val.map
      (pairDistOn (cyclicProfileVec W (singerM q) (singerPairCount q))) =
      (D.powersetCard 2).attach.val.map
        (fun P ↦
          profileDist W (singerM q) (singerPairCount q) (powersetCardTwoEquivIcc hD P).1) := by
    conv_lhs => rw [← Multiset.attach_map_val (D.powersetCard 2).val]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun P _ ↦ hf_eq P
  have h2 : (Finset.Icc 1 (singerPairCount q)).val.map
      (profileDist W (singerM q) (singerPairCount q)) =
      (Finset.Icc 1 (singerPairCount q)).attach.val.map
        (fun s ↦ profileDist W (singerM q) (singerPairCount q) s.1) := by
    conv_lhs => rw [← Multiset.attach_map_val (Finset.Icc 1 (singerPairCount q)).val]
    rw [Multiset.map_map]
    rfl
  rw [h1, h2]
  have heq_map : (D.powersetCard 2).attach.val.map (powersetCardTwoEquivIcc hD) =
      (Finset.Icc 1 (singerPairCount q)).attach.val := by
    change (D.powersetCard 2).attach.val.map (powersetCardTwoEquivIcc hD).toEmbedding = _
    rw [← Finset.map_val]
    congr 1
    ext s
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_attach, true_and, iff_true]
    exact ⟨(powersetCardTwoEquivIcc hD).symm s, (powersetCardTwoEquivIcc hD).apply_symm_apply s⟩
  rw [← heq_map, Multiset.map_map]
  rfl

end Papers.arxiv_2604_15305
