module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Larry Ericksen, "Connections
   between colored restricted $b$-ary and ordinary partitions", arXiv:2609.03248,
   https://arxiv.org/abs/2609.03248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Shared $b$-ary Colored Partition and Formal Generating-Series Machinery

Universal combinatorial and formal generating-function infrastructure for restricted and
unrestricted $\rho$-color $b$-ary partitions, supporting Karl Dilcher and Larry Ericksen,
*"Connections between colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`):

- Colored $b$-ary partition counts `Papers.arxiv_2609_03248.coloredBAryCount` on
  `Combinatorics.ColoredPartition` with multiplicity constraints.
- Ordinary colored partitions with at most one part of each color
  `Papers.arxiv_2609_03248.coloredOrdAtMostOneCount` and canonical bijection to
  `Combinatorics.boundedWeakCompositions`.
- Formal $b$-ary factor and product generating series `bAryFactorSeries` and `bAryProductSeries`,
  dissection recurrence `coeff_bAryProductSeries_recurrence`, bounded inner-product recurrence
  `coeff_bAryProductSeries_recurrence_bound`, and exact combinatorial evaluation
  `coeff_bAryProductSeries_indicator_eq_coloredBAryCount`.

## Main declarations
- `bAryColorWeight`, `IsColoredBAryMult`, `coloredBAryCount`, `IsColoredOrdAtMostOne`,
  `coloredOrdAtMostOneCount`, `coloredOrdAtMostOneEquivBoundedWeakComp`,
  `coloredOrdAtMostOneCount_eq_card_boundedWeakCompositions`,
  `card_boundedWeakCompositions_self_sub`.
- `bAryFactorSeries`, `bAryProductSeries`, `hasProd_bAryProductSeries`,
  `bAryProductSeries_eq_mul_expand`, `dissect_bAryProductSeries`,
  `coeff_bAryProductSeries_recurrence`, `coeff_bAryProductSeries_recurrence_bound`,
  `coeff_prod_eq_sum_boundedWeakCompositions`, `bAryColoredPartitionEquivWeightedAntidiag`,
  `coeff_bAryProductSeries_eq_sum_coloredPartition`,
  `coeff_bAryProductSeries_indicator_eq_coloredBAryCount`.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2609_03248

/-! ### Colored $b$-ary partition counts and multiplicity constraints -/

/-- Color multiplicity weight assigning `ρ` colors to each base-`b` power `b ^ j` and `0` to all
other part sizes. -/
noncomputable def bAryColorWeight (b ρ m : ℕ) : ℕ :=
  @ite ℕ (∃ j : ℕ, m = b ^ j) (Classical.propDecidable _) ρ 0

/-- Definitional unfolding of `bAryColorWeight`. -/
theorem bAryColorWeight_def (b ρ m : ℕ) [Decidable (∃ j : ℕ, m = b ^ j)] :
    bAryColorWeight b ρ m = if ∃ j : ℕ, m = b ^ j then ρ else 0 := by
  classical
  dsimp [bAryColorWeight]
  split_ifs <;> rfl

@[simp, grind =] theorem bAryColorWeight_pow (b ρ j : ℕ) :
    bAryColorWeight b ρ (b ^ j) = ρ := by
  classical simp [bAryColorWeight]

/-- `bAryColorWeight b ρ m` vanishes when `m` is not a power of `b`. -/
theorem bAryColorWeight_eq_zero_of_not_pow {b ρ m : ℕ} (hm : ¬ ∃ j : ℕ, m = b ^ j) :
    bAryColorWeight b ρ m = 0 := by
  classical simp [bAryColorWeight, hm]

/-- `bAryColorWeight b ρ m` is always bounded above by `ρ`. -/
theorem bAryColorWeight_le (b ρ m : ℕ) : bAryColorWeight b ρ m ≤ ρ := by
  classical dsimp [bAryColorWeight]; split_ifs <;> simp

/-- Every `bAryColorWeight b ρ` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_bAryColorWeight (b ρ : ℕ) :
    Combinatorics.HasPolyWeightGrowth (bAryColorWeight b ρ) :=
  (Combinatorics.hasPolyWeightGrowth_const ρ).mono fun m _ ↦ bAryColorWeight_le b ρ m

/-- Multiplicity constraint on a colored `b`-ary partition `Λ`: for every exponent `j : ℕ` and
color `r : Fin ρ`, the multiplicity of `(b ^ j, r.1)` satisfies `allowed r`. -/
def IsColoredBAryMult (b ρ : ℕ) (allowed : Fin ρ → ℕ → Prop) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) : Prop :=
  ∀ (j : ℕ) (r : Fin ρ), allowed r (Λ.parts.count (b ^ j, r.1))

/-- Definitional unfolding of `IsColoredBAryMult`. -/
theorem isColoredBAryMult_iff (b ρ : ℕ) (allowed : Fin ρ → ℕ → Prop) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) :
    IsColoredBAryMult b ρ allowed Λ ↔
      ∀ (j : ℕ) (r : Fin ρ), allowed r (Λ.parts.count (b ^ j, r.1)) := Iff.rfl

/-- Equivalence between all-`(j, r)` multiplicity checking and checking occurring parts when
`0` multiplicity is permitted. -/
theorem isColoredBAryMult_iff_forall_mem {b ρ : ℕ}
    {allowed : Fin ρ → ℕ → Prop} (h0 : ∀ r, allowed r 0) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) :
    IsColoredBAryMult b ρ allowed Λ ↔
      ∀ p ∈ Λ.parts, ∀ hr : p.2 < ρ, allowed ⟨p.2, hr⟩ (Λ.parts.count p) := by
  constructor
  · intro h p hp hr
    rcases p with ⟨m, c⟩
    dsimp only at hr ⊢
    have hc := Λ.parts_color hp
    have hex : ∃ j : ℕ, m = b ^ j := by
      by_contra hnot
      rw [bAryColorWeight_eq_zero_of_not_pow hnot] at hc
      exact Nat.not_lt_zero _ hc
    obtain ⟨j, rfl⟩ := hex
    exact h j ⟨c, hr⟩
  · intro h j r
    by_cases hmem : (b ^ j, r.1) ∈ Λ.parts
    · exact h (b ^ j, r.1) hmem r.isLt
    · rw [Multiset.count_eq_zero.mpr hmem]
      exact h0 r

/-- Number of `ρ`-color `b`-ary partitions of `n` satisfying multiplicity condition `allowed`. -/
noncomputable def coloredBAryCount (b ρ : ℕ) (allowed : Fin ρ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsColoredBAryMult b ρ allowed (n := n))).card

/-- Definitional unfolding of `coloredBAryCount`. -/
theorem coloredBAryCount_def (b ρ : ℕ) (allowed : Fin ρ → ℕ → Prop) (n : ℕ)
    [DecidablePred (IsColoredBAryMult b ρ allowed (n := n))] :
    coloredBAryCount b ρ allowed n =
      (Finset.univ.filter (IsColoredBAryMult b ρ allowed (n := n))).card := by
  classical
  dsimp [coloredBAryCount]
  congr 1
  ext Λ
  simp

/-- Congruence of `coloredBAryCount` under equivalent multiplicity predicates. -/
theorem coloredBAryCount_congr (b ρ : ℕ) {allowed₁ allowed₂ : Fin ρ → ℕ → Prop}
    (h : ∀ r m, allowed₁ r m ↔ allowed₂ r m) (n : ℕ) :
    coloredBAryCount b ρ allowed₁ n = coloredBAryCount b ρ allowed₂ n := by
  classical
  rw [coloredBAryCount_def, coloredBAryCount_def]
  congr 1; ext Λ
  simp [isColoredBAryMult_iff, h]

/-- At `n = 0`, `coloredBAryCount b ρ allowed 0 = 1` whenever `0` multiplicity is permitted. -/
theorem coloredBAryCount_zero (b ρ : ℕ) {allowed : Fin ρ → ℕ → Prop} (h0 : ∀ r, allowed r 0) :
    coloredBAryCount b ρ allowed 0 = 1 := by
  classical
  rw [coloredBAryCount_def]
  have hfilt : (Finset.univ.filter (IsColoredBAryMult b ρ allowed (n := 0))) = Finset.univ := by
    ext Λ; simp [isColoredBAryMult_iff, Λ.eq_empty, h0]
  rw [hfilt, Finset.card_univ, Fintype.card_unique]

/-- Unrestricted `coloredBAryCount` equals
`Fintype.card (ColoredPartition (bAryColorWeight b ρ) n)`. -/
theorem coloredBAryCount_true (b ρ n : ℕ) :
    coloredBAryCount b ρ (fun _ _ ↦ True) n =
      Fintype.card (Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) := by
  classical
  simp [coloredBAryCount_def, isColoredBAryMult_iff]

/-- Set-cardinality form of `coloredBAryCount`. -/
theorem coloredBAryCount_eq_ncard (b ρ : ℕ) (allowed : Fin ρ → ℕ → Prop) (n : ℕ) :
    coloredBAryCount b ρ allowed n =
      {Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n |
        IsColoredBAryMult b ρ allowed Λ}.ncard := by
  classical
  rw [coloredBAryCount_def, ← Set.ncard_coe_finset]
  congr 1; ext Λ; simp

/-! ### Ordinary colored partitions with at most one part of each color -/

/-- A `ρ`-color ordinary partition `Λ` has at most one part of each color, with every part of color
`r` bounded above by `cap r`. -/
def IsColoredOrdAtMostOne (ρ : ℕ) (cap : Fin ρ → ℕ) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (fun _ ↦ ρ) n) : Prop :=
  (∀ r : Fin ρ, (Λ.parts.filter fun p ↦ p.2 = r.1).card ≤ 1) ∧
    (∀ p ∈ Λ.parts, ∀ hr : p.2 < ρ, p.1 ≤ cap ⟨p.2, hr⟩)

/-- Definitional unfolding of `IsColoredOrdAtMostOne`. -/
theorem isColoredOrdAtMostOne_iff (ρ : ℕ) (cap : Fin ρ → ℕ) {n : ℕ}
    (Λ : Combinatorics.ColoredPartition (fun _ ↦ ρ) n) :
    IsColoredOrdAtMostOne ρ cap Λ ↔
      (∀ r : Fin ρ, (Λ.parts.filter fun p ↦ p.2 = r.1).card ≤ 1) ∧
        (∀ p ∈ Λ.parts, ∀ hr : p.2 < ρ, p.1 ≤ cap ⟨p.2, hr⟩) := Iff.rfl

/-- Number of `ρ`-color ordinary partitions of `n` with at most one part of each color and part of
color `r` bounded by `cap r`. -/
noncomputable def coloredOrdAtMostOneCount (ρ : ℕ) (cap : Fin ρ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsColoredOrdAtMostOne ρ cap (n := n))).card

/-- Definitional unfolding of `coloredOrdAtMostOneCount`. -/
theorem coloredOrdAtMostOneCount_def (ρ : ℕ) (cap : Fin ρ → ℕ) (n : ℕ)
    [DecidablePred (IsColoredOrdAtMostOne ρ cap (n := n))] :
    coloredOrdAtMostOneCount ρ cap n =
      (Finset.univ.filter (IsColoredOrdAtMostOne ρ cap (n := n))).card := by
  classical
  dsimp [coloredOrdAtMostOneCount]
  congr 1
  ext Λ
  simp

private lemma multiset_filter_eq_singleton_of_card_le_one {s : Multiset (ℕ × ℕ)} (hs : s.card ≤ 1)
    {p : ℕ × ℕ} (hp : p ∈ s) : s = {p} := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hp
  have hc := congrArg Multiset.card ht
  rw [Multiset.card_cons] at hc
  have ht0 : t = 0 := Multiset.card_eq_zero.mp (by omega)
  simpa [ht0] using ht

private lemma filter_map_coloredOrd {ρ : ℕ} (y : Fin ρ → ℕ) (r : Fin ρ) :
    (((Finset.univ : Finset (Fin ρ)).filter fun i ↦ 0 < y i).val.map
        fun i ↦ (y i, i.1)).filter (fun p ↦ p.2 = r.1) =
      if 0 < y r then {(y r, r.1)} else 0 := by
  have hnodup :
      ((((Finset.univ : Finset (Fin ρ)).filter fun i ↦ 0 < y i).val.map
        fun i ↦ (y i, i.1)).filter (fun p ↦ p.2 = r.1)).Nodup :=
    (((Finset.univ : Finset (Fin ρ)).filter fun i ↦ 0 < y i).nodup.map_on
      fun _ _ _ _ h ↦ Fin.ext (Prod.mk.inj h).2).filter _
  rw [Multiset.ext]
  intro q
  have hmem_iff :
      q ∈ (((Finset.univ : Finset (Fin ρ)).filter fun i ↦ 0 < y i).val.map
          fun i ↦ (y i, i.1)).filter (fun p ↦ p.2 = r.1) ↔
        0 < y r ∧ q = (y r, r.1) := by
    simp only [Multiset.mem_filter, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, heq⟩
      obtain rfl : i = r := Fin.ext heq
      exact ⟨hi, rfl⟩
    · rintro ⟨hr, rfl⟩
      exact ⟨⟨r, hr, rfl⟩, rfl⟩
  by_cases hqr : q = (y r, r.1)
  · subst hqr
    split_ifs with hpos
    · have hmem : (y r, r.1) ∈ _ := hmem_iff.mpr ⟨hpos, rfl⟩
      rw [Multiset.count_eq_one_of_mem hnodup hmem, Multiset.count_singleton_self]
    · have hnmem : (y r, r.1) ∉ _ := fun h ↦ hpos (hmem_iff.mp h).1
      rw [Multiset.count_eq_zero.mpr hnmem, Multiset.count_zero]
  · have hnmem : q ∉ _ := fun h ↦ hqr (hmem_iff.mp h).2
    rw [Multiset.count_eq_zero.mpr hnmem]
    split_ifs
    · exact (Multiset.count_eq_zero.mpr (by simp [hqr])).symm
    · simp

/-- Canonical bijection between `ρ`-color ordinary partitions of `n` with at most one part of each
color (and part of color `r` bounded by `cap r`) and capacity-bounded weak compositions of `n`
under `cap`. -/
noncomputable def coloredOrdAtMostOneEquivBoundedWeakComp (ρ : ℕ) (cap : Fin ρ → ℕ) (n : ℕ) :
    {Λ : Combinatorics.ColoredPartition (fun _ ↦ ρ) n // IsColoredOrdAtMostOne ρ cap Λ} ≃
      {x : Fin ρ → ℕ // x ∈ Combinatorics.boundedWeakCompositions cap n} where
  toFun Λ :=
    ⟨fun r ↦ ((Λ.1.parts.filter fun p ↦ p.2 = r.1).map Prod.fst).sum,
      Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun r ↦ by
        by_cases h0 : (Λ.1.parts.filter fun p ↦ p.2 = r.1) = 0
        · simp [h0]
        · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
          have hs := multiset_filter_eq_singleton_of_card_le_one (Λ.2.1 r) hp
          rw [hs, Multiset.map_singleton, Multiset.sum_singleton]
          obtain ⟨hp1, hp2⟩ := Multiset.mem_filter.mp hp
          have hfin : (⟨p.2, hp2 ▸ r.isLt⟩ : Fin ρ) = r := Fin.ext hp2
          exact hfin ▸ Λ.2.2 p hp1 (hp2 ▸ r.isLt), by
        calc ∑ r : Fin ρ, ((Λ.1.parts.filter fun p ↦ p.2 = r.1).map Prod.fst).sum
            = ((Finset.univ.val.bind fun r : Fin ρ ↦
                Λ.1.parts.filter fun p ↦ p.2 = r.1).map Prod.fst).sum := by
              simp only [Multiset.map_bind, Multiset.sum_bind]; rfl
          _ = (Λ.1.parts.map Prod.fst).sum := by
              congr 2; ext q
              rw [Multiset.count_bind]
              by_cases hq : q ∈ Λ.1.parts
              · have hc : q.2 < ρ := Λ.1.parts_color hq
                let r₀ : Fin ρ := ⟨q.2, hc⟩
                change (∑ r : Fin ρ, (Λ.1.parts.filter fun p ↦ p.2 = r.1).count q) =
                  Λ.1.parts.count q
                rw [Finset.sum_eq_single r₀]
                · simp [r₀]
                · intro r _ hr
                  have hne : q.2 ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
                  simp [hne]
                · intro hr; exact absurd (Finset.mem_univ r₀) hr
              · rw [Multiset.count_eq_zero.mpr hq]
                exact Finset.sum_eq_zero fun r _ ↦ Multiset.count_eq_zero.mpr fun hm ↦
                  hq (Multiset.mem_of_mem_filter hm)
          _ = n := Λ.1.parts_sum⟩⟩
  invFun x :=
    ⟨{ parts := ((Finset.univ : Finset (Fin ρ)).filter fun r ↦ 0 < x.1 r).val.map
          fun r ↦ (x.1 r, r.1)
       parts_pos hp := by
         obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hp
         exact (Finset.mem_filter.mp (Finset.mem_val.mp hr)).2
       parts_color hp := by
         obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
         exact r.isLt
       parts_sum := by
         rw [Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
         dsimp only
         rw [Finset.sum_filter]
         have hx := (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2).2
         have hsum : (∑ r : Fin ρ, if 0 < x.1 r then x.1 r else 0) = ∑ r : Fin ρ, x.1 r :=
           Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> omega
         rw [hsum, hx] }, by
      refine ⟨fun r ↦ ?_, fun p hp hr ↦ ?_⟩
      · rw [filter_map_coloredOrd x.1 r]; split_ifs <;> simp
      · dsimp only at hp
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hp
        exact (Combinatorics.mem_boundedWeakCompositions_iff.mp x.2).1 ⟨i.1, hr⟩⟩
  left_inv Λ := by
    classical
    ext1; ext1; rw [Multiset.ext]; intro q
    let s : Finset (Fin ρ) :=
      Finset.univ.filter fun r : Fin ρ ↦
        0 < ((Λ.1.parts.filter fun p ↦ p.2 = r.1).map Prod.fst).sum
    let g : Fin ρ → ℕ × ℕ := fun r ↦
      (((Λ.1.parts.filter fun p ↦ p.2 = r.1).map Prod.fst).sum, r.1)
    have hginj : Function.Injective g := fun a b hab ↦ Fin.ext (Prod.mk.inj hab).2
    have hnodup : (s.val.map g).Nodup := s.nodup.map_on fun a _ b _ h ↦ hginj h
    change (s.val.map g).count q = Λ.1.parts.count q
    have hq_iff : q ∈ s.val.map g ↔ q ∈ Λ.1.parts := by
      simp only [Multiset.mem_map, Finset.mem_val, s, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨r, hpos, rfl⟩
        by_cases h0 : (Λ.1.parts.filter fun p ↦ p.2 = r.1) = 0
        · simp [h0] at hpos
        · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
          have hs := multiset_filter_eq_singleton_of_card_le_one (Λ.2.1 r) hp
          have hmem := (Multiset.mem_filter.mp hp).1
          have hp2 : p.2 = r.1 := (Multiset.mem_filter.mp hp).2
          have hg : g r = p := Prod.ext (by simp [g, hs]) hp2.symm
          exact hg ▸ hmem
      · intro hq
        let r : Fin ρ := ⟨q.2, Λ.1.parts_color hq⟩
        have hs := multiset_filter_eq_singleton_of_card_le_one (Λ.2.1 r)
          (Multiset.mem_filter.mpr ⟨hq, rfl⟩)
        refine ⟨r, ?_, ?_⟩
        · rw [hs]
          simpa using Λ.1.parts_pos hq
        · simp [g, hs]; rfl
    by_cases hq : q ∈ Λ.1.parts
    · have h1 : (s.val.map g).count q = 1 :=
        Multiset.count_eq_one_of_mem hnodup (hq_iff.mpr hq)
      have h2 : Λ.1.parts.count q = 1 := by
        let r : Fin ρ := ⟨q.2, Λ.1.parts_color hq⟩
        have hs := multiset_filter_eq_singleton_of_card_le_one (Λ.2.1 r)
          (Multiset.mem_filter.mpr ⟨hq, rfl⟩)
        have hcnt := congrArg (Multiset.count q) hs
        rw [Multiset.count_filter, ite_eq_left rfl, Multiset.count_singleton_self] at hcnt
        exact hcnt
      exact h1.trans h2.symm
    · have h1 : (s.val.map g).count q = 0 :=
        Multiset.count_eq_zero.mpr (mt hq_iff.mp hq)
      have h2 : Λ.1.parts.count q = 0 := Multiset.count_eq_zero.mpr hq
      exact h1.trans h2.symm
  right_inv x := by
    classical
    ext1; funext r
    dsimp only
    rw [filter_map_coloredOrd x.1 r]
    split_ifs with hpos
    · simp
    · simp only [Multiset.map_zero, Multiset.sum_zero]; omega

/-- Counting formula equating `coloredOrdAtMostOneCount ρ cap n` to the cardinality of
`Combinatorics.boundedWeakCompositions cap n`. -/
theorem coloredOrdAtMostOneCount_eq_card_boundedWeakCompositions (ρ : ℕ) (cap : Fin ρ → ℕ)
    (n : ℕ) :
    coloredOrdAtMostOneCount ρ cap n = #(Combinatorics.boundedWeakCompositions cap n) := by
  classical
  rw [coloredOrdAtMostOneCount_def, ← Fintype.card_subtype,
    Fintype.card_congr (coloredOrdAtMostOneEquivBoundedWeakComp ρ cap n), Fintype.card_coe]

/-- Complement symmetry for bounded weak compositions: for `n ≤ ∑ i, cap i`,
`#(boundedWeakCompositions cap n) = #(boundedWeakCompositions cap (∑ i, cap i - n))`. -/
theorem card_boundedWeakCompositions_self_sub {ι : Type*} [Fintype ι] (cap : ι → ℕ) {n : ℕ}
    (hn : n ≤ ∑ i : ι, cap i) :
    #(Combinatorics.boundedWeakCompositions cap n) =
      #(Combinatorics.boundedWeakCompositions cap (∑ i : ι, cap i - n)) := by
  refine Finset.card_bij (fun x _ i ↦ cap i - x i) ?_ ?_ ?_
  · intro x hx
    rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hx with ⟨hle, hsum⟩
    refine Combinatorics.mem_boundedWeakCompositions_iff.mpr ⟨fun i ↦ Nat.sub_le _ _, ?_⟩
    have hadd : (∑ i : ι, (cap i - x i)) + ∑ i : ι, x i = ∑ i : ι, cap i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega
  · intro x hx y hy hxy
    have hle1 := (Combinatorics.mem_boundedWeakCompositions_iff.mp hx).1
    have hle2 := (Combinatorics.mem_boundedWeakCompositions_iff.mp hy).1
    funext i
    have hi := congrFun hxy i
    have h1 := hle1 i
    have h2 := hle2 i
    omega
  · intro y hy
    rcases Combinatorics.mem_boundedWeakCompositions_iff.mp hy with ⟨hle, hsum⟩
    refine ⟨fun i ↦ cap i - y i, Combinatorics.mem_boundedWeakCompositions_iff.mpr
      ⟨fun i ↦ Nat.sub_le _ _, ?_⟩, funext fun i ↦ Nat.sub_sub_self (hle i)⟩
    have hadd : (∑ i : ι, (cap i - y i)) + ∑ i : ι, y i = ∑ i : ι, cap i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
    omega

/-! ### Formal $b$-ary factor and product power series -/

/-- The univariate factor series $1 + \sum_{k \ge 1} z_k X^k \in R\llbracket X \rrbracket$. -/
noncomputable def bAryFactorSeries {R : Type*} [Semiring R] (z : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ if k = 0 then 1 else z k

/-- Definitional unfolding of `bAryFactorSeries`. -/
theorem bAryFactorSeries_def {R : Type*} [Semiring R] (z : ℕ → R) :
    bAryFactorSeries z = PowerSeries.mk fun k ↦ if k = 0 then 1 else z k := rfl

@[simp, grind =] theorem constantCoeff_bAryFactorSeries {R : Type*} [Semiring R] (z : ℕ → R) :
    PowerSeries.constantCoeff (bAryFactorSeries z) = 1 := by
  rw [bAryFactorSeries_def, PowerSeries.constantCoeff_mk]; simp

@[simp, grind =] theorem coeff_bAryFactorSeries_zero {R : Type*} [Semiring R] (z : ℕ → R) :
    PowerSeries.coeff 0 (bAryFactorSeries z) = 1 := by
  rw [bAryFactorSeries_def, PowerSeries.coeff_mk]; simp

@[simp, grind =] theorem coeff_bAryFactorSeries_succ {R : Type*} [Semiring R] (z : ℕ → R)
    (k : ℕ) : PowerSeries.coeff (k + 1) (bAryFactorSeries z) = z (k + 1) := by
  rw [bAryFactorSeries_def, PowerSeries.coeff_mk]; simp

@[simp, grind =] theorem coeff_bAryFactorSeries_of_pos {R : Type*} [Semiring R] (z : ℕ → R)
    {k : ℕ} (hk : 1 ≤ k) : PowerSeries.coeff k (bAryFactorSeries z) = z k := by
  rw [bAryFactorSeries_def, PowerSeries.coeff_mk, ite_eq_right (by omega)]

/-- Base change preserves `bAryFactorSeries`. -/
@[simp] theorem map_bAryFactorSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (z : ℕ → R) :
    PowerSeries.map φ (bAryFactorSeries z) = bAryFactorSeries (fun k ↦ φ (z k)) := by
  ext k; cases k <;> simp

/-- A factor series whose coefficients vanish above `cap` is the finite polynomial
`1 + ∑ k ∈ Icc 1 cap, monomial k (z k)`. -/
theorem bAryFactorSeries_eq_one_add_sum_Icc {R : Type*} [Semiring R] {cap : ℕ} {z : ℕ → R}
    (hz : ∀ k, cap < k → z k = 0) :
    bAryFactorSeries z = 1 + ∑ k ∈ Finset.Icc 1 cap, PowerSeries.monomial k (z k) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_bAryFactorSeries_zero, map_add, PowerSeries.coeff_one, ite_eq_left rfl, map_sum]
    have h0 : ∑ k ∈ Finset.Icc 1 cap, PowerSeries.coeff 0 (PowerSeries.monomial k (z k)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        rw [PowerSeries.coeff_monomial, ite_eq_right (by omega)]
    rw [h0, add_zero]
  · rw [coeff_bAryFactorSeries_of_pos z hn, map_add, PowerSeries.coeff_one, ite_eq_right hn.ne',
      zero_add, map_sum]
    simp_rw [PowerSeries.coeff_monomial]
    by_cases hle : n ≤ cap
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hk; rw [ite_eq_right hk.symm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, hle⟩) hnot
    · rw [hz n (by omega)]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rw [ite_eq_right (by omega)]

/-- Factor series for multiplicities `0, 1, ..., m` equals the finite geometric sum
`∑ k ∈ range (m + 1), X ^ k`. -/
theorem bAryFactorSeries_ite_le {R : Type*} [Semiring R] (m : ℕ) :
    bAryFactorSeries (fun k ↦ if k ≤ m then (1 : R) else 0) =
      ∑ k ∈ Finset.range (m + 1), (PowerSeries.X : R⟦X⟧) ^ k := by
  classical
  ext n
  rw [map_sum]
  simp_rw [PowerSeries.coeff_X_pow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [coeff_bAryFactorSeries_zero, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [ite_eq_right hk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
  · rw [coeff_bAryFactorSeries_of_pos _ hn]
    by_cases hle : n ≤ m
    · rw [ite_eq_left hle, Finset.sum_eq_single n]
      · simp
      · intro k _ hk; rw [ite_eq_right hk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hle]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ite_eq_right (by omega)]

/-- Factor series with all coefficients `1` equals `PowerSeries.mk 1`. -/
theorem bAryFactorSeries_const_one {R : Type*} [Semiring R] :
    bAryFactorSeries (fun _ ↦ (1 : R)) = PowerSeries.mk 1 := by
  ext n; cases n <;> simp

/-- Factor series supported on multiples of `m` (`1 ≤ m`) equals `PowerSeries.expand m _ (mk 1)`.
-/
theorem bAryFactorSeries_ite_dvd {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    bAryFactorSeries (fun k ↦ by classical exact if m ∣ k then (1 : R) else 0) =
      PowerSeries.expand m (by omega) (PowerSeries.mk 1 : R⟦X⟧) := by
  classical
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PowerSeries.coeff_expand]
  · rw [coeff_bAryFactorSeries_of_pos _ hn, PowerSeries.coeff_expand]
    by_cases hd : m ∣ n <;> simp [hd]

/-- Formal $b$-ary infinite product $\prod_{j = 0}^\infty \prod_{i = 1}^\rho f_i(X^{b^j})$ in
$R\llbracket X \rrbracket$, defined canonically via its stable finite-cutoff coefficients. -/
noncomputable def bAryProductSeries (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    (f : Fin ρ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    PowerSeries.coeff n
      (∏ j ∈ Finset.range (n + 1),
        PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i))

/-- Definitional unfolding of `bAryProductSeries`. -/
theorem bAryProductSeries_def (b : ℕ) (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    (f : Fin ρ → R⟦X⟧) :
    bAryProductSeries b hb f =
      PowerSeries.mk fun n ↦
        PowerSeries.coeff n
          (∏ j ∈ Finset.range (n + 1),
            PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i)) := rfl

private lemma lt_pow_of_two_le {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : j < b ^ j :=
  (Nat.lt_pow_self (by omega : 1 < 2)).trans_le (Nat.pow_le_pow_left hb j)

private lemma finite_b_pow_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    {j : ℕ | b ^ j ≤ n}.Finite := by
  refine (Finset.range (n + 1)).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  have hlt := lt_pow_of_two_le hb j
  have hj' : b ^ j ≤ n := hj
  omega

/-- Coefficient stability of `bAryProductSeries`: for any `n < N`, the `n`-th coefficient equals
that of the finite product over `Finset.range N` (assuming `constantCoeff (f i) = 1`). -/
theorem coeff_bAryProductSeries_eq_coeff_prod {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*}
    [CommRing R] {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1)
    {n N : ℕ} (hn : n < N) :
    PowerSeries.coeff n (bAryProductSeries b hb f) =
      PowerSeries.coeff n
        (∏ j ∈ Finset.range N,
          PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i)) := by
  rw [bAryProductSeries_def, PowerSeries.coeff_mk]
  symm
  refine PowerSeries.coeff_prod_expand_of_subset
    (m := fun j ↦ ⟨b ^ j, pow_pos (by omega : 0 < b) j⟩) (Finset.range_mono hn)
    (fun j _ hj ↦ ?_) (fun _ _ _ ↦ by simp [map_prod, hf])
  rw [Finset.mem_range, not_lt] at hj
  have hlt := lt_pow_of_two_le hb j
  change n < b ^ j
  omega

@[simp, grind =] theorem constantCoeff_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ}
    {R : Type*} [CommRing R] {f : Fin ρ → R⟦X⟧}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.constantCoeff (bAryProductSeries b hb f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, bAryProductSeries_def,
    PowerSeries.coeff_mk, Finset.prod_range_one, PowerSeries.coeff_expand]
  simp [map_prod, hf]

/-- Base change preserves `bAryProductSeries`. -/
@[simp] theorem map_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (f : Fin ρ → R⟦X⟧) :
    PowerSeries.map φ (bAryProductSeries b hb f) =
      bAryProductSeries b hb (fun i ↦ PowerSeries.map φ (f i)) := by
  ext n
  rw [PowerSeries.coeff_map, bAryProductSeries_def, bAryProductSeries_def,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← PowerSeries.coeff_map]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.map_expand, map_prod]

/-- Convergence (`HasProd`) of `∏_{j ≥ 0} (∏_i f_i)(X^{b^j})` to `bAryProductSeries b hb f` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] {f : Fin ρ → R⟦X⟧}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    HasProd
      (fun j : ℕ ↦ PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i))
      (bAryProductSeries b hb f) := by
  let m : ℕ → ℕ+ := fun j ↦ ⟨b ^ j, pow_pos (by omega : 0 < b) j⟩
  have hm_fin : ∀ n : ℕ, {j : ℕ | (m j : ℕ) ≤ n}.Finite := finite_b_pow_le hb
  have hp := PowerSeries.hasProd_expand (R := R) (m := m) hm_fin
    (f := fun _ ↦ ∏ i : Fin ρ, f i) (fun _ ↦ by simp [map_prod, hf])
  have heq :
      (PowerSeries.mk fun n ↦
        PowerSeries.coeff n
          (∏ j ∈ (hm_fin n).toFinset,
            PowerSeries.expand (m j) (m j).ne_zero (∏ i : Fin ρ, f i))) =
        bAryProductSeries b hb f := by
    ext n
    rw [PowerSeries.coeff_mk, bAryProductSeries_def, PowerSeries.coeff_mk]
    refine (PowerSeries.coeff_prod_expand_of_subset (m := m) ?_ (fun j _ hj ↦ ?_)
      (fun _ _ _ ↦ by simp [map_prod, hf])).symm
    · intro j hj
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
      rw [Finset.mem_range]
      have hlt := lt_pow_of_two_le hb j
      change b ^ j ≤ n at hj
      omega
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hj
      exact hj
  convert hp using 1
  · rfl
  · exact heq.symm

/-- Convergence (`tprod`) of `∏_{j ≥ 0} (∏_i f_i)(X^{b^j})` in Hausdorff coefficientwise
topology. -/
theorem bAryProductSeries_eq_tprod {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {f : Fin ρ → R⟦X⟧}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    bAryProductSeries b hb f =
      ∏' j : ℕ, PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i) :=
  (hasProd_bAryProductSeries hb hf).tprod_eq.symm

/-- Convergence (`HasProd`) of the double infinite product over `ℕ × Fin ρ`. -/
theorem hasProd_bAryProductSeries_prod {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    [TopologicalSpace R] {f : Fin ρ → R⟦X⟧}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    HasProd
      (fun p : ℕ × Fin ρ ↦ PowerSeries.expand (b ^ p.1) (pow_ne_zero p.1 (by omega)) (f p.2))
      (bAryProductSeries b hb f) := by
  let m : ℕ × Fin ρ → ℕ+ := fun p ↦ ⟨b ^ p.1, pow_pos (by omega : 0 < b) p.1⟩
  have hm_fin : ∀ n : ℕ, {p : ℕ × Fin ρ | (m p : ℕ) ≤ n}.Finite := by
    intro n
    refine ((Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))).finite_toSet).subset ?_
    rintro ⟨j, r⟩ hj
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    have hlt := lt_pow_of_two_le hb j
    exact ⟨by change b ^ j ≤ n at hj; omega, Finset.mem_univ r⟩
  have hp := PowerSeries.hasProd_expand (R := R) (m := m) hm_fin (f := fun p ↦ f p.2)
    (fun p ↦ hf p.2)
  have heq :
      (PowerSeries.mk fun n ↦
        PowerSeries.coeff n
          (∏ p ∈ (hm_fin n).toFinset,
            PowerSeries.expand (m p) (m p).ne_zero (f p.2))) =
        bAryProductSeries b hb f := by
    ext n
    rw [PowerSeries.coeff_mk, bAryProductSeries_def, PowerSeries.coeff_mk]
    have hprod_eq :
        (∏ j ∈ Finset.range (n + 1),
            PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i)) =
          ∏ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
            PowerSeries.expand (m p) (m p).ne_zero (f p.2) := by
      rw [Finset.prod_product]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [map_prod]; rfl
    rw [hprod_eq]
    refine (PowerSeries.coeff_prod_expand_of_subset (m := m) ?_ (fun p _ hp' ↦ ?_)
      (fun p _ _ ↦ hf p.2)).symm
    · intro ⟨j, r⟩ hp'
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp'
      rw [Finset.mem_product, Finset.mem_range]
      have hlt := lt_pow_of_two_le hb j
      exact ⟨by change b ^ j ≤ n at hp'; omega, Finset.mem_univ r⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hp'
      exact hp'
  convert hp using 1
  · rfl
  · exact heq.symm

private lemma expand_pow_succ {R : Type*} [CommRing R] {b : ℕ} (hb : b ≠ 0) (j : ℕ)
    (g : R⟦X⟧) :
    PowerSeries.expand (b ^ (j + 1)) (pow_ne_zero (j + 1) hb) g =
      PowerSeries.expand b hb (PowerSeries.expand (b ^ j) (pow_ne_zero j hb) g) := by
  ext n
  by_cases hd : b ^ (j + 1) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have h1 : b ^ (j + 1) * k = b * (b ^ j * k) := by rw [pow_succ']; ring
    rw [PowerSeries.coeff_expand_mul, h1, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hd]
    by_cases hdb : b ∣ n
    · obtain ⟨m, rfl⟩ := hdb
      rw [PowerSeries.coeff_expand_mul]
      refine (PowerSeries.coeff_expand_of_not_dvd _ _ _ fun ⟨k, hk⟩ ↦ hd ?_).symm
      exact ⟨k, by rw [hk, pow_succ']; ring⟩
    · exact (PowerSeries.coeff_expand_of_not_dvd b hb _ hdb).symm

/-- Fundamental self-similarity functional equation:
`F(X) = (∏ i, f i) * F(X ^ b)` in `R⟦X⟧`. -/
theorem bAryProductSeries_eq_mul_expand {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) :
    bAryProductSeries b hb f =
      (∏ i : Fin ρ, f i) * PowerSeries.expand b (by omega) (bAryProductSeries b hb f) := by
  have hb0 : b ≠ 0 := by omega
  let G : R⟦X⟧ := ∏ i : Fin ρ, f i
  let F : R⟦X⟧ := bAryProductSeries b hb f
  let P : ℕ → R⟦X⟧ := fun N ↦
    ∏ j ∈ Finset.range N, PowerSeries.expand (b ^ j) (pow_ne_zero j hb0) G
  ext n
  have hP_eq : ∀ m N, m < N → PowerSeries.coeff m F = PowerSeries.coeff m (P N) :=
    fun m N hm ↦ coeff_bAryProductSeries_eq_coeff_prod hb hf hm
  have hP0 : PowerSeries.expand (b ^ 0) (pow_ne_zero 0 hb0) G = G := by
    ext m; simp
  have hP_succ : P (n + 2) = G * PowerSeries.expand b hb0 (P (n + 1)) := by
    dsimp only [P]
    rw [Finset.prod_range_succ', hP0, mul_comm, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ expand_pow_succ hb0 j G
  rw [hP_eq n (n + 2) (by omega), hP_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  have hp2 : pq.2 ≤ n := by have := Finset.mem_antidiagonal.mp hpq; omega
  congr 1
  by_cases hd : b ∣ pq.2
  · obtain ⟨m, hm⟩ := hd
    have hm_le : m ≤ n := by
      have hb_pos : 1 ≤ b := by omega
      have hle : m ≤ b * m := Nat.le_mul_of_pos_left m hb_pos
      omega
    rw [hm, PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul]
    exact (hP_eq m (n + 1) (by omega)).symm
  · rw [PowerSeries.coeff_expand_of_not_dvd b hb0 _ hd,
      PowerSeries.coeff_expand_of_not_dvd b hb0 _ hd]

/-- Dissection identity: for `j < b`, the `(b, j)`-dissection of `F = bAryProductSeries b hb f`
equals `dissect b j (∏ i, f i) * F`. -/
theorem dissect_bAryProductSeries {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) {j : ℕ} (hj : j < b) :
    PowerSeries.dissect b j (bAryProductSeries b hb f) =
      PowerSeries.dissect b j (∏ i : Fin ρ, f i) * bAryProductSeries b hb f := by
  conv_lhs => rw [bAryProductSeries_eq_mul_expand hb hf]
  exact PowerSeries.dissect_mul_expand (by omega) hj _ _

/-- Universal $b$-ary coefficient recurrence (unbounded inner product): for `j < b` and `n : ℕ`,
`coeff (b * n + j) F = ∑ k ∈ Finset.range (n + 1), coeff (b * k + j) G * coeff (n - k) F`. -/
theorem coeff_bAryProductSeries_recurrence {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*} [CommRing R]
    {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) (n : ℕ) {j : ℕ}
    (hj : j < b) :
    PowerSeries.coeff (b * n + j) (bAryProductSeries b hb f) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (b * k + j) (∏ i : Fin ρ, f i) *
          PowerSeries.coeff (n - k) (bAryProductSeries b hb f) := by
  have h := congrArg (PowerSeries.coeff n) (dissect_bAryProductSeries hb hf hj)
  rw [PowerSeries.coeff_dissect, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [PowerSeries.coeff_dissect] using h

/-- Bounded-degree $b$-ary coefficient recurrence (bounded inner product): whenever all
coefficients of `∏ i, f i` vanish strictly above `bound`, for `j < b` and `n : ℕ`,
`coeff (b * n + j) F = ∑ k ∈ range (bound / b + 1), coeff (b * k + j) G * extendZero ...`. -/
theorem coeff_bAryProductSeries_recurrence_bound {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*}
    [CommRing R] {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1)
    {bound : ℕ} (hbound : ∀ m, bound < m → PowerSeries.coeff m (∏ i : Fin ρ, f i) = 0)
    (n : ℕ) {j : ℕ} (hj : j < b) :
    PowerSeries.coeff (b * n + j) (bAryProductSeries b hb f) =
      ∑ k ∈ Finset.range (bound / b + 1),
        PowerSeries.coeff (b * k + j) (∏ i : Fin ρ, f i) *
          Int.extendZero (fun m ↦ PowerSeries.coeff m (bAryProductSeries b hb f))
            ((n : ℤ) - k) := by
  rw [coeff_bAryProductSeries_recurrence hb hf n hj]
  let g : ℕ → R := fun k ↦
    PowerSeries.coeff (b * k + j) (∏ i : Fin ρ, f i) *
      Int.extendZero (fun m ↦ PowerSeries.coeff m (bAryProductSeries b hb f)) ((n : ℤ) - k)
  have hcongr :
      (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (b * k + j) (∏ i : Fin ρ, f i) *
          PowerSeries.coeff (n - k) (bAryProductSeries b hb f)) =
        ∑ k ∈ Finset.range (n + 1), g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    dsimp only [g]
    have hnn : (0 : ℤ) ≤ (n : ℤ) - k := by omega
    rw [Int.extendZero_of_nonneg _ hnn, show ((n : ℤ) - k).toNat = n - k by omega]
  rw [hcongr]
  have h1 : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (bound / b + 1) → g k = 0 := by
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hlt : bound < b * k + j := by
      have hdiv : bound < b * (bound / b + 1) := by
        have := Nat.lt_mul_div_succ bound (by omega : 0 < b); omega
      have hmul : b * (bound / b + 1) ≤ b * k := Nat.mul_le_mul_left b hk
      omega
    simp [g, hbound _ hlt]
  have h2 : ∀ k ∈ Finset.range (bound / b + 1), k ∉ Finset.range (n + 1) → g k = 0 := by
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    have hneg : (n : ℤ) - k < 0 := by omega
    simp [g, Int.extendZero_of_neg _ hneg]
  calc ∑ k ∈ Finset.range (n + 1), g k
      = ∑ k ∈ Finset.range (n + 1) ∩ Finset.range (bound / b + 1), g k := by
        symm
        exact Finset.sum_subset Finset.inter_subset_left fun k hk hki ↦
          h1 k hk fun hkb ↦ hki (Finset.mem_inter.mpr ⟨hk, hkb⟩)
    _ = ∑ k ∈ Finset.range (bound / b + 1), g k := by
        rw [Finset.inter_comm]
        exact Finset.sum_subset Finset.inter_subset_left fun k hk hki ↦
          h2 k hk fun hkn ↦ hki (Finset.mem_inter.mpr ⟨hk, hkn⟩)

/-! ### Bounded polynomial inner products and combinatorial $b$-ary bridge -/

/-- If each factor `f i` has coefficients vanishing above `cap i`, then `∏ i ∈ s, f i` has
coefficients vanishing above `∑ i ∈ s, cap i`. -/
theorem coeff_prod_eq_zero_of_bound {ι R : Type*} [CommRing R] (s : Finset ι)
    (cap : ι → ℕ) (f : ι → R⟦X⟧) (hf : ∀ i ∈ s, ∀ k, cap i < k → PowerSeries.coeff k (f i) = 0)
    {m : ℕ} (hm : ∑ i ∈ s, cap i < m) :
    PowerSeries.coeff m (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [Finset.sum_empty] at hm
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    exact ite_eq_right (by omega)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    rw [Finset.sum_insert ha] at hm
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    by_cases hp1 : cap a < pq.1
    · rw [hf a (Finset.mem_insert_self a s) pq.1 hp1, zero_mul]
    · have hp2 : ∑ i ∈ s, cap i < pq.2 := by omega
      rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hp2, mul_zero]

/-- Coefficient formula for a bounded-degree finite product in terms of
`Combinatorics.boundedWeakCompositions`. -/
theorem coeff_prod_eq_sum_boundedWeakCompositions {ρ : ℕ} {R : Type*} [CommRing R]
    (cap : Fin ρ → ℕ) (f : Fin ρ → R⟦X⟧)
    (hf : ∀ i k, cap i < k → PowerSeries.coeff k (f i) = 0) (n : ℕ) :
    PowerSeries.coeff n (∏ i : Fin ρ, f i) =
      ∑ x ∈ Combinatorics.boundedWeakCompositions cap n,
        ∏ i : Fin ρ, PowerSeries.coeff (x i) (f i) := by
  classical
  rw [PowerSeries.coeff_prod]
  rw [← Finset.sum_filter_of_ne (p := fun l : Fin ρ →₀ ℕ ↦ ∀ i, l i ≤ cap i)
    fun l _ hne ↦ by
      by_contra hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hf i (l i) hi))]
  refine Finset.sum_nbij' (fun l (i : Fin ρ) ↦ l i)
    (fun x ↦ Finsupp.equivFunOnFinite.symm x) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    rw [Combinatorics.mem_boundedWeakCompositions_iff]
    exact ⟨hl.2, by simpa using hl.1.1⟩
  · intro x hx
    rw [Combinatorics.mem_boundedWeakCompositions_iff] at hx
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, fun i _ ↦ Finset.mem_univ i⟩, fun i ↦ by simpa using hx.1 i⟩
    simpa using hx.2
  · intro l _; ext i; simp
  · intro x _; funext i; simp
  · intro l _; rfl

private lemma bAry_pow_pair_inj {b ρ : ℕ} (hb : 2 ≤ b) :
    Function.Injective (fun p : ℕ × Fin ρ ↦ (b ^ p.1, p.2.1)) := by
  rintro ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h
  obtain ⟨hj, hr⟩ := Prod.mk.inj h
  have h1b : 1 < b := by omega
  exact Prod.ext (Nat.pow_right_injective h1b hj) (Fin.ext hr)

private lemma sum_map_fst_finset_sum_core {ι : Type*} (s : Finset ι)
    (f : ι → Multiset (ℕ × ℕ)) :
    ((∑ i ∈ s, f i).map Prod.fst).sum = ∑ i ∈ s, ((f i).map Prod.fst).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert ha]

/-- Canonical bijection between `ρ`-color `b`-ary partitions of `n` and the weighted finsupp
antidiagonal over `(Finset.range (n + 1) ×ˢ Finset.univ)` with weight `b ^ j`. -/
noncomputable def bAryColoredPartitionEquivWeightedAntidiag (b : ℕ) (hb : 2 ≤ b) (ρ n : ℕ) :
    Combinatorics.ColoredPartition (bAryColorWeight b ρ) n ≃
      (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))).weightedFinsuppAntidiag
        (fun p : ℕ × Fin ρ ↦ ⟨b ^ p.1, pow_pos (by omega : 0 < b) p.1⟩) n where
  toFun Λ :=
    ⟨Finsupp.onFinset (Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)))
      (fun p ↦ Λ.parts.count (b ^ p.1, p.2.1)) (fun p hp ↦ by
        have hmem : (b ^ p.1, p.2.1) ∈ Λ.parts := Multiset.count_ne_zero.mp hp
        have hle : b ^ p.1 ≤ n := Λ.le_of_mem_parts hmem
        have hlt := lt_pow_of_two_le hb p.1
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩),
      Finset.mem_weightedFinsuppAntidiag.mpr ⟨Finsupp.support_onFinset_subset, by
        let s := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
        let φ : ℕ × Fin ρ → ℕ × ℕ := fun p ↦ (b ^ p.1, p.2.1)
        calc ∑ p ∈ s, b ^ p.1 * Λ.parts.count (b ^ p.1, p.2.1)
            = ∑ p ∈ s, Λ.parts.count (φ p) * (φ p).1 :=
              Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ q ∈ s.image φ, Λ.parts.count q * q.1 := by
              rw [Finset.sum_image fun _ _ _ _ h ↦ bAry_pow_pair_inj hb h]
          _ = ∑ q ∈ Λ.parts.toFinset, Λ.parts.count q * q.1 := by
              refine (Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq ↦ ?_)).symm
              · rw [Multiset.mem_toFinset] at hq
                have hc := Λ.parts_color hq
                have hex : ∃ j : ℕ, q.1 = b ^ j := by
                  by_contra hnot
                  rw [bAryColorWeight_eq_zero_of_not_pow hnot] at hc
                  exact Nat.not_lt_zero _ hc
                obtain ⟨j, hj⟩ := hex
                have hr : q.2 < ρ := by simpa [hj] using hc
                have hle : b ^ j ≤ n := hj ▸ Λ.le_of_mem_parts hq
                have hlt := lt_pow_of_two_le hb j
                exact Finset.mem_image.mpr ⟨(j, ⟨q.2, hr⟩),
                  Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩,
                  Prod.ext hj.symm rfl⟩
              · rw [Multiset.mem_toFinset] at hq
                rw [Multiset.count_eq_zero.mpr hq, zero_mul]
          _ = (Λ.parts.map Prod.fst).sum := by
              simp_rw [← smul_eq_mul]
              exact (Finset.sum_multiset_map_count Λ.parts Prod.fst).symm
          _ = n := Λ.parts_sum⟩⟩
  invFun l :=
    { parts := ∑ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
        Multiset.replicate (l.1 p) (b ^ p.1, p.2.1)
      parts_pos hp := by
        rw [Multiset.mem_sum] at hp
        obtain ⟨p, _, hp⟩ := hp
        rw [(Multiset.mem_replicate.mp hp).2]
        exact pow_pos (by omega : 0 < b) p.1
      parts_color hp := by
        rw [Multiset.mem_sum] at hp
        obtain ⟨p, _, hp⟩ := hp
        rw [(Multiset.mem_replicate.mp hp).2, bAryColorWeight_pow]
        exact p.2.isLt
      parts_sum := by
        rw [sum_map_fst_finset_sum_core]
        simpa [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, mul_comm] using
          (Finset.mem_weightedFinsuppAntidiag.mp l.2).2 }
  left_inv Λ := by
    ext1; rw [Multiset.ext]; intro q
    let s := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
    change (∑ p ∈ s, Multiset.replicate (Λ.parts.count (b ^ p.1, p.2.1))
      (b ^ p.1, p.2.1)).count q = Λ.parts.count q
    rw [Multiset.count_sum']
    by_cases hq : q ∈ Λ.parts
    · have hc := Λ.parts_color hq
      have hex : ∃ j : ℕ, q.1 = b ^ j := by
        by_contra hnot
        rw [bAryColorWeight_eq_zero_of_not_pow hnot] at hc
        exact Nat.not_lt_zero _ hc
      obtain ⟨j, hj⟩ := hex
      have hr : q.2 < ρ := by simpa [hj] using hc
      have hle : b ^ j ≤ n := hj ▸ Λ.le_of_mem_parts hq
      have hlt := lt_pow_of_two_le hb j
      have hp₀_mem : (j, (⟨q.2, hr⟩ : Fin ρ)) ∈ s :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩
      have hp₀_eq : (b ^ j, (⟨q.2, hr⟩ : Fin ρ).1) = q := Prod.ext hj.symm rfl
      rw [Finset.sum_eq_single (j, (⟨q.2, hr⟩ : Fin ρ)) (fun p _ hp ↦ by
        simp [Multiset.count_replicate,
          show (b ^ p.1, p.2.1) ≠ q from fun h ↦ hp (bAry_pow_pair_inj hb (h.trans hp₀_eq.symm))])
        (fun h ↦ absurd hp₀_mem h)]
      simp [hp₀_eq]
    · rw [Multiset.count_eq_zero.mpr hq]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [Multiset.count_replicate]
      split_ifs with heq
      · subst heq; simp [Multiset.count_eq_zero.mpr hq]
      · rfl
  right_inv l := by
    ext p₀
    let s := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
    by_cases hp₀ : p₀ ∈ s
    · change (∑ p ∈ s, Multiset.replicate (l.1 p) (b ^ p.1, p.2.1)).count
        (b ^ p₀.1, p₀.2.1) = l.1 p₀
      rw [Multiset.count_sum', Finset.sum_eq_single p₀ (fun p _ hp ↦ by
        simp [Multiset.count_replicate,
          show (b ^ p.1, p.2.1) ≠ (b ^ p₀.1, p₀.2.1) from fun h ↦ hp (bAry_pow_pair_inj hb h)])
        (fun h ↦ absurd hp₀ h)]
      simp
    · have hl0 : l.1 p₀ = 0 :=
        Finsupp.notMem_support_iff.mp fun h ↦
          hp₀ ((Finset.mem_weightedFinsuppAntidiag.mp l.2).1 h)
      rw [hl0]
      change (∑ p ∈ s, Multiset.replicate (l.1 p) (b ^ p.1, p.2.1)).count
        (b ^ p₀.1, p₀.2.1) = 0
      rw [Multiset.count_sum']
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hne : (b ^ p.1, p.2.1) ≠ (b ^ p₀.1, p₀.2.1) :=
        fun h ↦ hp₀ ((bAry_pow_pair_inj hb h) ▸ hp)
      simp [Multiset.count_replicate, hne]

/-- Combinatorial evaluation of `PowerSeries.coeff n (bAryProductSeries b hb f)` as a sum over
all `ρ`-color `b`-ary partitions of `n`. -/
theorem coeff_bAryProductSeries_eq_sum_coloredPartition {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} {R : Type*}
    [CommRing R] {f : Fin ρ → R⟦X⟧} (hf : ∀ i, PowerSeries.constantCoeff (f i) = 1) (n : ℕ) :
    PowerSeries.coeff n (bAryProductSeries b hb f) =
      ∑ Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n,
        ∏ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
          PowerSeries.coeff (Λ.parts.count (b ^ p.1, p.2.1)) (f p.2) := by
  let s := Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ))
  let m : ℕ × Fin ρ → ℕ+ := fun p ↦ ⟨b ^ p.1, pow_pos (by omega : 0 < b) p.1⟩
  have hprod :
      (∏ j ∈ Finset.range (n + 1),
        PowerSeries.expand (b ^ j) (pow_ne_zero j (by omega)) (∏ i : Fin ρ, f i)) =
        ∏ p ∈ s, PowerSeries.expand (m p) (m p).ne_zero (f p.2) := by
    rw [Finset.prod_product]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_prod]; rfl
  rw [coeff_bAryProductSeries_eq_coeff_prod hb hf (Nat.lt_succ_self n), hprod,
    PowerSeries.coeff_prod_expand]
  symm
  let e := bAryColoredPartitionEquivWeightedAntidiag b hb ρ n
  refine Finset.sum_bij (fun Λ _ ↦ (e Λ).1) (fun Λ _ ↦ (e Λ).2) ?_ ?_ ?_
  · intro Λ₁ _ Λ₂ _ heq
    exact e.injective (Subtype.ext heq)
  · intro l hl
    exact ⟨e.symm ⟨l, hl⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨l, hl⟩)⟩
  · intro Λ _
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [e, bAryColoredPartitionEquivWeightedAntidiag]

/-- Combinatorial evaluation of the indicator `bAryProductSeries` as
`coloredBAryCount b ρ allowed n`. -/
theorem coeff_bAryProductSeries_indicator_eq_coloredBAryCount {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ)
    {R : Type*} [CommRing R] (allowed : Fin ρ → ℕ → Prop) (h0 : ∀ r, allowed r 0) (n : ℕ) :
    PowerSeries.coeff n
      (bAryProductSeries b hb (fun i : Fin ρ ↦
        bAryFactorSeries (fun k ↦ by classical exact if allowed i k then (1 : R) else 0))) =
      (coloredBAryCount b ρ allowed n : R) := by
  classical
  let f : Fin ρ → R⟦X⟧ := fun i ↦
    bAryFactorSeries (fun k ↦ if allowed i k then (1 : R) else 0)
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun i ↦
    constantCoeff_bAryFactorSeries _
  rw [coeff_bAryProductSeries_eq_sum_coloredPartition hb hf n, coloredBAryCount_def,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Λ _ ↦ ?_
  have hfac : ∀ p : ℕ × Fin ρ,
      PowerSeries.coeff (Λ.parts.count (b ^ p.1, p.2.1)) (f p.2) =
        if allowed p.2 (Λ.parts.count (b ^ p.1, p.2.1)) then (1 : R) else 0 := by
    intro p
    rcases Nat.eq_zero_or_pos (Λ.parts.count (b ^ p.1, p.2.1)) with hzero | hpos
    · rw [hzero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf p.2, ite_eq_left (h0 p.2)]
    · rw [coeff_bAryFactorSeries_of_pos _ hpos]
  simp_rw [hfac, Finset.prod_boole]
  by_cases hΛ : IsColoredBAryMult b ρ allowed Λ
  · have hleft : ∀ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
        allowed p.2 (Λ.parts.count (b ^ p.1, p.2.1)) := fun p _ ↦ hΛ p.1 p.2
    rw [ite_eq_left hleft, ite_eq_left hΛ, Nat.cast_one]
  · have hex : ∃ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
        ¬ allowed p.2 (Λ.parts.count (b ^ p.1, p.2.1)) := by
      rw [isColoredBAryMult_iff] at hΛ
      push Not at hΛ
      obtain ⟨j, r, hjr⟩ := hΛ
      have hcnt : Λ.parts.count (b ^ j, r.1) ≠ 0 := fun hz ↦ hjr (hz ▸ h0 r)
      have hmem : (b ^ j, r.1) ∈ Λ.parts := Multiset.count_ne_zero.mp hcnt
      have hle : b ^ j ≤ n := Λ.le_of_mem_parts hmem
      have hlt := lt_pow_of_two_le hb j
      exact ⟨(j, r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_univ _⟩,
        hjr⟩
    have hnot : ¬ ∀ p ∈ Finset.range (n + 1) ×ˢ (Finset.univ : Finset (Fin ρ)),
        allowed p.2 (Λ.parts.count (b ^ p.1, p.2.1)) := by
      push Not
      exact hex
    rw [ite_eq_right hnot, ite_eq_right hΛ, Nat.cast_zero]

end Papers.arxiv_2609_03248
