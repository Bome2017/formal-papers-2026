module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Existence of an infinite family
   of substrates satisfying all the postulates of integrated information theory, exclusion
   included, with arbitrarily large integrated information", arXiv:2610.02219 (v1),
   https://arxiv.org/abs/2610.02219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SystemIntegratedInfo
public import Papers.arxiv_2610_02219.CycleSubstrate
public import Papers.arxiv_2610_02219.DamageModel

/-!
# Partition Classification (`lem:d1`, `lem:d2`) on the Window-3 Cycle

Formalization of cyclic boundary helpers, block-level damage lower bounds, undamaged `.outputs`
block structure, and the damage-one and damage-two cut-count floors (`lem:d1` and `lem:d2`) from
Section 5 of A. Mayeux, *Existence of an infinite family of substrates satisfying all the
postulates of integrated information theory, exclusion included, with arbitrarily large integrated
information* (arXiv:2610.02219v1).

## Main declarations

- `Papers.arxiv_2610_02219.FullCyclePartition`, `Papers.arxiv_2610_02219.uUnit`,
  and `Papers.arxiv_2610_02219.card_univ_fullCycle`: Full-cycle partition abbreviation, unit
  embedding, and cardinality helper.
- `Papers.arxiv_2610_02219.damagedSet` and `Papers.arxiv_2610_02219.inputsOnlyDamaged`:
  Damaged unit sets and damaged units belonging to `.inputs`-mode blocks.
- `Papers.arxiv_2610_02219.one_le_blockDamaged_of_cutSet_eq_sdiff`,
  `Papers.arxiv_2610_02219.two_le_blockDamaged_of_cutSet_eq_sdiff`, and
  `Papers.arxiv_2610_02219.card_eq_one_of_blockDamaged_eq_one`: Block-level damage lower bounds
  for blocks whose cut set is their complement.
- `Papers.arxiv_2610_02219.two_le_inputsOnlyDamaged_of_outputs_undamaged`,
  `Papers.arxiv_2610_02219.cutSet_eq_arc_of_outputs_undamaged_of_card_eq_two`, and
  `Papers.arxiv_2610_02219.not_two_outputs_undamaged_of_card_inputsOnlyDamaged_eq_two`:
  Structural constraints forced by an undamaged `.outputs` block.
- `Papers.arxiv_2610_02219.sysCutCount_eq_of_damagedCount_one`: Damage-one floor (`lem:d1`),
  showing $\mathcal{N}(\theta) = N - 1$ whenever $\mathrm{dmg}(\theta) = 1$.
- `Papers.arxiv_2610_02219.sysCutCount_of_damagedCount_two`: Damage-two floor (`lem:d2`),
  showing $\mathcal{N}(\theta) = 2(N - 1)$ or $4\mathcal{N}(\theta) \le N^2$ whenever
  $\mathrm{dmg}(\theta) = 2$.
-/

public section

namespace Papers.arxiv_2610_02219

/-! ### 1. Cyclic Boundary Helpers and Block-Level Damage Lower Bounds -/

/-- Any nonempty proper subset `A` of `ZMod N` has an element `z ∈ A` with `z + 1 ∉ A`. -/
lemma exists_succ_notMem {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hAne : A.Nonempty) (hAuniv : A ≠ Finset.univ) :
    ∃ z ∈ A, z + 1 ∉ A := by
  by_contra hall
  push Not at hall
  obtain ⟨z₀, hz₀⟩ := hAne
  have hwalk : ∀ k : ℕ, z₀ + (k : ZMod N) ∈ A := by
    intro k
    induction k with
    | zero => simpa using hz₀
    | succ k ih =>
      have hcast : z₀ + ((k + 1 : ℕ) : ZMod N) = (z₀ + (k : ZMod N)) + 1 := by
        push_cast; ring
      rw [hcast]
      exact hall _ ih
  apply hAuniv
  rw [Finset.eq_univ_iff_forall]
  intro z
  have h := hwalk (z - z₀).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h

/-- Any nonempty proper subset `A` of `ZMod N` has an element `z ∈ A` with `z - 1 ∉ A`. -/
lemma exists_pred_notMem {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hAne : A.Nonempty) (hAuniv : A ≠ Finset.univ) :
    ∃ z ∈ A, z - 1 ∉ A := by
  have hcomp_ne : (Finset.univ \ A).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro huniv
    exact hAuniv (Finset.eq_univ_iff_forall.2 fun z ↦ huniv (Finset.mem_univ z))
  have hcomp_univ : Finset.univ \ A ≠ Finset.univ := by
    intro h
    obtain ⟨x, hx⟩ := hAne
    have hx' : x ∈ Finset.univ \ A := by rw [h]; exact Finset.mem_univ x
    exact (Finset.mem_sdiff.1 hx').2 hx
  obtain ⟨w, hw_c, hw1_not_c⟩ := exists_succ_notMem hcomp_ne hcomp_univ
  refine ⟨w + 1, ?_, ?_⟩
  · by_contra hnot
    exact hw1_not_c (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩)
  · have hsub : w + 1 - 1 = w := add_sub_cancel_right w 1
    rw [hsub]
    exact (Finset.mem_sdiff.1 hw_c).2

/-- In `ZMod N` with `2 ≤ N`, `z + 1 ≠ z`. -/
lemma add_one_ne_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (z : ZMod N) : z + 1 ≠ z := by
  intro h
  have hN1 : N = 1 := (ZMod.one_eq_zero_iff).1 (add_left_cancel (h.trans (add_zero z).symm))
  omega

/-- In `ZMod N` with `2 ≤ N`, `z - 1 ≠ z`. -/
lemma sub_one_ne_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (z : ZMod N) : z - 1 ≠ z := by
  intro h
  exact add_one_ne_self_of_two_le hN (z - 1) (by rw [sub_add_cancel]; exact h.symm)

/-- In `ZMod N` with `2 ≤ N`, `z - 2 ≠ z - 1`. -/
lemma sub_two_ne_sub_one_of_two_le {N : ℕ} (hN : 2 ≤ N) (z : ZMod N) :
    z - 2 ≠ z - 1 := by
  intro h
  apply add_one_ne_self_of_two_le hN (z - 2)
  have h1 : z - 2 + 1 = z - 1 := by ring
  rw [h1, h]

/-- In `ZMod N`, subtracting `m` with `0 < m < N` never yields `z`. -/
lemma sub_natCast_ne_self_of_pos_of_lt {N : ℕ} (z : ZMod N)
    {m : ℕ} (hm0 : 0 < m) (hmN : m < N) :
    z - (m : ZMod N) ≠ z := by
  intro h
  have hm_zero : (m : ZMod N) = 0 := by
    calc (m : ZMod N) = z - (z - (m : ZMod N)) := by ring
      _ = z - z := by rw [h]
      _ = 0 := sub_self z
  have hle : N ≤ m := Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m N).1 hm_zero)
  omega

/-- Directional system partition of the full cycle `Finset.univ : Finset (ZMod N)`. -/
abbrev FullCyclePartition (N : ℕ) [NeZero N] :=
  InformationTheory.SystemPartition
    (Finset.univ : Finset (Finset.univ : Finset (ZMod N)))

/-- Coerce `z : ZMod N` into the subtype `↥(Finset.univ : Finset (ZMod N))`. -/
def uUnit {N : ℕ} [NeZero N] (z : ZMod N) :
    (Finset.univ : Finset (ZMod N)) :=
  ⟨z, Finset.mem_univ z⟩

/-- Definitional unfolding of `uUnit`. -/
theorem uUnit_def {N : ℕ} [NeZero N] (z : ZMod N) :
    uUnit z = ⟨z, Finset.mem_univ z⟩ := by rfl

/-- Underlying residue of `uUnit z`. -/
@[simp, grind =]
theorem uUnit_val {N : ℕ} [NeZero N] (z : ZMod N) : (uUnit z).1 = z := by rfl

/-- `uUnit` is injective. -/
lemma uUnit_injective (N : ℕ) [NeZero N] : Function.Injective (@uUnit N _) := by
  intro a b h
  exact congrArg Subtype.val h

/-- Every unit `z : Finset.univ` belongs to some block of `θ`. -/
lemma exists_mem_parts {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    (z : (Finset.univ : Finset (ZMod N))) :
    ∃ p ∈ θ.part.parts, z ∈ p :=
  ⟨θ.blockOf ⟨z, Finset.mem_univ z⟩, θ.blockOf_mem_parts _, θ.mem_blockOf _⟩

/-- Cardinality of `Finset.univ` over `↥(Finset.univ : Finset (ZMod N))` is `N`. -/
lemma card_univ_fullCycle (N : ℕ) [NeZero N] :
    (Finset.univ : Finset (Finset.univ : Finset (ZMod N))).card = N := by
  simp [ZMod.card]

/-- Set of units in `Finset.univ` damaged by a full-cycle partition `θ`. -/
noncomputable def damagedSet (N : ℕ) [NeZero N] (θ : FullCyclePartition N) :
    Finset (Finset.univ : Finset (ZMod N)) := by
  classical exact Finset.univ.filter fun j ↦ isDamaged N Finset.univ θ j

/-- Membership characterization for `damagedSet`. -/
lemma mem_damagedSet_iff {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    (j : (Finset.univ : Finset (ZMod N))) :
    j ∈ damagedSet N θ ↔ isDamaged N Finset.univ θ j := by
  classical simp [damagedSet]

/-- `damagedCount N Finset.univ θ` equals `(damagedSet N θ).card`. -/
lemma damagedCount_eq_card_damagedSet (N : ℕ) [NeZero N] (θ : FullCyclePartition N) :
    damagedCount N Finset.univ θ = (damagedSet N θ).card := by
  rw [damagedCount_def]
  rfl

/-- Total damaged unit count decomposes as the sum of damaged counts across blocks of `θ`. -/
lemma damagedCount_eq_sum_blocks (N : ℕ) [NeZero N] (θ : FullCyclePartition N) :
    damagedCount N Finset.univ θ = ∑ p ∈ θ.part.parts, (p ∩ damagedSet N θ).card := by
  rw [damagedCount_eq_card_damagedSet]
  have hinter : damagedSet N θ = θ.part.parts.biUnion fun p ↦ p ∩ damagedSet N θ := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    refine ⟨fun hj ↦ ⟨θ.blockOf ⟨j, Finset.mem_univ j⟩, θ.blockOf_mem_parts _,
      θ.mem_blockOf _, hj⟩, fun ⟨_, _, _, hj⟩ ↦ hj⟩
  conv_lhs => rw [hinter]
  rw [Finset.card_biUnion]
  intro p hp q hq hpq
  exact (θ.part.disjoint hp hq hpq).mono Finset.inter_subset_left Finset.inter_subset_left

/-- If `j ∈ p` and `j + 1 ∈ θ.cutSet p`, then `j ∈ damagedSet N θ`. -/
lemma mem_damagedSet_of_succ_mem_cutSet {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts)
    {j : (Finset.univ : Finset (ZMod N))} (hj : j ∈ p)
    (hcut : uUnit (j.1 + 1) ∈ θ.cutSet p) :
    j ∈ damagedSet N θ := by
  rw [mem_damagedSet_iff, isDamaged_iff]
  refine ⟨uUnit (j.1 + 1), Or.inl rfl, ?_⟩
  rw [InformationTheory.unitCutSet_def, θ.blockOf_eq_of_mem hp hj]
  exact hcut

/-- If `j ∈ p` and `j + 2 ∈ θ.cutSet p`, then `j ∈ damagedSet N θ`. -/
lemma mem_damagedSet_of_add_two_mem_cutSet {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts)
    {j : (Finset.univ : Finset (ZMod N))} (hj : j ∈ p)
    (hcut : uUnit (j.1 + 2) ∈ θ.cutSet p) :
    j ∈ damagedSet N θ := by
  rw [mem_damagedSet_iff, isDamaged_iff]
  refine ⟨uUnit (j.1 + 2), Or.inr rfl, ?_⟩
  rw [InformationTheory.unitCutSet_def, θ.blockOf_eq_of_mem hp hj]
  exact hcut

/-- Any block with mode `.inputs` or `.both` has cut set equal to its complement. -/
lemma cutSet_eq_sdiff_of_mode_ne_outputs {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hm : θ.mode p ≠ .outputs) :
    θ.cutSet p = Finset.univ \ p := by
  cases hmp : θ.mode p
  · exact θ.cutSet_inputs hmp
  · exact (hm hmp).elim
  · exact θ.cutSet_both hmp

/-- Cardinality of `θ.cutSet p` when `θ.mode p ≠ .outputs`. -/
lemma card_cutSet_of_mode_ne_outputs {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hm : θ.mode p ≠ .outputs) :
    (θ.cutSet p).card = N - p.card := by
  rw [cutSet_eq_sdiff_of_mode_ne_outputs θ hm, Finset.card_sdiff_of_subset (Finset.subset_univ p),
    card_univ_fullCycle]

/-- No block of a system partition equals `Finset.univ`. -/
lemma part_ne_univ {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts) :
    p ≠ Finset.univ := by
  intro huniv
  have h1 : θ.part.parts.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨xa, hxa⟩ := θ.part.nonempty_of_mem_parts ha
    obtain ⟨xb, hxb⟩ := θ.part.nonempty_of_mem_parts hb
    have ha_eq : a = p := θ.part.eq_of_mem_parts ha hp hxa (huniv ▸ Finset.mem_univ xa)
    have hb_eq : b = p := θ.part.eq_of_mem_parts hb hp hxb (huniv ▸ Finset.mem_univ xb)
    exact ha_eq.trans hb_eq.symm
  have h2 := θ.two_le_parts
  omega

/-- Every block `p ∈ θ.part.parts` has an exit unit `j ∈ p` with `j + 1 ∉ p`. -/
lemma exists_exit_of_part {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts) :
    ∃ j ∈ p, uUnit (j.1 + 1) ∉ p := by
  let S : Finset (ZMod N) := p.image Subtype.val
  have hSne : S.Nonempty := (θ.part.nonempty_of_mem_parts hp).image _
  have hSuniv : S ≠ Finset.univ := by
    intro h
    apply part_ne_univ θ hp
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hj : j.1 ∈ S := by rw [h]; exact Finset.mem_univ j.1
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hj
    exact Subtype.ext hkj ▸ hk
  obtain ⟨z, hzS, hz1S⟩ := exists_succ_notMem hSne hSuniv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hzS
  refine ⟨j, hj, fun h1 ↦ hz1S ?_⟩
  exact Finset.mem_image.2 ⟨uUnit (j.1 + 1), h1, rfl⟩

/-- Every block `p ∈ θ.part.parts` has a start unit `j ∈ p` with `j - 1 ∉ p`. -/
lemma exists_start_of_part {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {p : Finset (Finset.univ : Finset (ZMod N))} (hp : p ∈ θ.part.parts) :
    ∃ j ∈ p, uUnit (j.1 - 1) ∉ p := by
  let S : Finset (ZMod N) := p.image Subtype.val
  have hSne : S.Nonempty := (θ.part.nonempty_of_mem_parts hp).image _
  have hSuniv : S ≠ Finset.univ := by
    intro h
    apply part_ne_univ θ hp
    ext j
    simp only [Finset.mem_univ, iff_true]
    have hj : j.1 ∈ S := by rw [h]; exact Finset.mem_univ j.1
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hj
    exact Subtype.ext hkj ▸ hk
  obtain ⟨z, hzS, hz1S⟩ := exists_pred_notMem hSne hSuniv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hzS
  refine ⟨j, hj, fun h1 ↦ hz1S ?_⟩
  exact Finset.mem_image.2 ⟨uUnit (j.1 - 1), h1, rfl⟩

/-- A block whose cut set is its complement damages at least `1` of its own units. -/
lemma one_le_blockDamaged_of_cutSet_eq_sdiff {N : ℕ} [NeZero N]
    (θ : FullCyclePartition N) {p : Finset (Finset.univ : Finset (ZMod N))}
    (hp : p ∈ θ.part.parts) (hcut : θ.cutSet p = Finset.univ \ p) :
    1 ≤ (p ∩ damagedSet N θ).card := by
  obtain ⟨j, hj, hj1⟩ := exists_exit_of_part θ hp
  refine Finset.card_pos.2 ⟨j, Finset.mem_inter.2 ⟨hj, ?_⟩⟩
  refine mem_damagedSet_of_succ_mem_cutSet hp hj ?_
  rw [hcut]
  exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj1⟩

/-- A block of size at least `2` whose cut set is its complement damages at least `2` of its own
units. -/
lemma two_le_blockDamaged_of_cutSet_eq_sdiff {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (θ : FullCyclePartition N) {p : Finset (Finset.univ : Finset (ZMod N))}
    (hp : p ∈ θ.part.parts) (hcut : θ.cutSet p = Finset.univ \ p) (hp2 : 2 ≤ p.card) :
    2 ≤ (p ∩ damagedSet N θ).card := by
  obtain ⟨j₁, hj₁, hj₁_succ⟩ := exists_exit_of_part θ hp
  have hj₁_dam : j₁ ∈ damagedSet N θ := by
    refine mem_damagedSet_of_succ_mem_cutSet hp hj₁ ?_
    rw [hcut]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj₁_succ⟩
  let j₀ : (Finset.univ : Finset (ZMod N)) := uUnit (j₁.1 - 1)
  by_cases hj₀ : j₀ ∈ p
  · have hj₀_ne : j₀ ≠ j₁ := fun h ↦
      sub_one_ne_self_of_two_le (by omega) j₁.1 (congrArg Subtype.val h)
    have hj₀_dam : j₀ ∈ damagedSet N θ := by
      refine mem_damagedSet_of_add_two_mem_cutSet hp hj₀ ?_
      rw [hcut]
      have h2 : uUnit (j₀.1 + 2) = uUnit (j₁.1 + 1) :=
        Subtype.ext (by dsimp [j₀, uUnit]; ring)
      rw [h2]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj₁_succ⟩
    have hsub : ({j₀, j₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆
        p ∩ damagedSet N θ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hj₀, hj₀_dam⟩
      · exact Finset.mem_inter.2 ⟨hj₁, hj₁_dam⟩
    calc 2 = ({j₀, j₁} : Finset (Finset.univ : Finset (ZMod N))).card :=
          (Finset.card_pair hj₀_ne).symm
      _ ≤ (p ∩ damagedSet N θ).card := Finset.card_le_card hsub
  · let S' : Finset (ZMod N) := (p.erase j₁).image Subtype.val
    have hS'ne : S'.Nonempty := by
      have her : (p.erase j₁).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj₁]; omega)
      exact her.image _
    have hS'univ : S' ≠ Finset.univ := by
      intro h
      have hj₁_in : j₁.1 ∈ S' := by rw [h]; exact Finset.mem_univ j₁.1
      obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hj₁_in
      exact (Finset.mem_erase.1 hk).1 (Subtype.ext hkj)
    obtain ⟨z, hzS', hz1S'⟩ := exists_succ_notMem hS'ne hS'univ
    obtain ⟨j₂, hj₂_er, rfl⟩ := Finset.mem_image.1 hzS'
    obtain ⟨hj₂_ne, hj₂⟩ := Finset.mem_erase.1 hj₂_er
    have hj₂_succ : uUnit (j₂.1 + 1) ∉ p := by
      intro hmem
      have hne_j₁ : uUnit (j₂.1 + 1) ≠ j₁ := by
        intro heq
        apply hj₀
        have hval : j₂.1 = j₁.1 - 1 := by
          have hv : j₂.1 + 1 = j₁.1 := congrArg Subtype.val heq
          calc j₂.1 = (j₂.1 + 1) - 1 := by ring
            _ = j₁.1 - 1 := by rw [hv]
        have heq_sub : j₂ = j₀ := Subtype.ext hval
        rwa [← heq_sub]
      apply hz1S'
      exact Finset.mem_image.2
        ⟨uUnit (j₂.1 + 1), Finset.mem_erase.2 ⟨hne_j₁, hmem⟩, rfl⟩
    have hj₂_dam : j₂ ∈ damagedSet N θ := by
      refine mem_damagedSet_of_succ_mem_cutSet hp hj₂ ?_
      rw [hcut]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj₂_succ⟩
    have hsub : ({j₂, j₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆
        p ∩ damagedSet N θ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.2 ⟨hj₂, hj₂_dam⟩
      · exact Finset.mem_inter.2 ⟨hj₁, hj₁_dam⟩
    calc 2 = ({j₂, j₁} : Finset (Finset.univ : Finset (ZMod N))).card :=
          (Finset.card_pair hj₂_ne).symm
      _ ≤ (p ∩ damagedSet N θ).card := Finset.card_le_card hsub

/-- A block whose cut set is its complement and that suffers only `1` damaged unit is a
singleton. -/
lemma card_eq_one_of_blockDamaged_eq_one {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {θ : FullCyclePartition N} {p : Finset (Finset.univ : Finset (ZMod N))}
    (hp : p ∈ θ.part.parts) (hcut : θ.cutSet p = Finset.univ \ p)
    (hd : (p ∩ damagedSet N θ).card = 1) :
    p.card = 1 := by
  by_contra hne1
  have hpos : 1 ≤ p.card := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hp)
  have h2 := two_le_blockDamaged_of_cutSet_eq_sdiff hN θ hp hcut (by omega)
  omega

/-- When every block has mode `.outputs`, every block's cut set is its complement. -/
lemma cutSet_eq_sdiff_of_forall_outputs {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    (hallO : ∀ p ∈ θ.part.parts, θ.mode p = .outputs)
    {q : Finset (Finset.univ : Finset (ZMod N))} (hq : q ∈ θ.part.parts) :
    θ.cutSet q = Finset.univ \ q := by
  rw [θ.cutSet_outputs (hallO q hq)]
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨hs_ne, hs⟩, hs_mem⟩
    rw [hallO s hs] at hs_mem
    intro hjq
    exact hs_ne (θ.part.eq_of_mem_parts hs hq hs_mem hjq)
  · intro hjq
    refine ⟨θ.blockOf ⟨j, Finset.mem_univ j⟩, ⟨?_, θ.blockOf_mem_parts _⟩, ?_⟩
    · intro heq; exact hjq (heq ▸ θ.mem_blockOf _)
    · rw [hallO _ (θ.blockOf_mem_parts _)]; exact θ.mem_blockOf _

/-! ### 2. Undamaged `.outputs` Blocks and `.inputs`-Block Damage -/

/-- If an `.outputs` block `q` is undamaged, then for every `y ∈ θ.cutSet q`, neither `y - 1` nor
`y - 2` belongs to `q`. -/
lemma outputs_undamaged_preceders {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hq : q ∈ θ.part.parts)
    (hundam : (q ∩ damagedSet N θ).card = 0)
    {y : (Finset.univ : Finset (ZMod N))} (hy : y ∈ θ.cutSet q) :
    uUnit (y.1 - 1) ∉ q ∧ uUnit (y.1 - 2) ∉ q := by
  have hemp : q ∩ damagedSet N θ = ∅ := Finset.card_eq_zero.1 hundam
  have hdisj : Disjoint q (damagedSet N θ) := Finset.disjoint_iff_inter_eq_empty.2 hemp
  rw [Finset.disjoint_left] at hdisj
  refine ⟨fun h1 ↦ hdisj h1 ?_, fun h2 ↦ hdisj h2 ?_⟩
  · refine mem_damagedSet_of_succ_mem_cutSet hq h1 ?_
    have heq : uUnit ((uUnit (y.1 - 1)).1 + 1) = y := Subtype.ext (sub_add_cancel y.1 1)
    rwa [heq]
  · refine mem_damagedSet_of_add_two_mem_cutSet hq h2 ?_
    have heq : uUnit ((uUnit (y.1 - 2)).1 + 2) = y := Subtype.ext (sub_add_cancel y.1 2)
    rwa [heq]

/-- Any unit outside an `.outputs` block `q` and outside `θ.cutSet q` belongs to an `.inputs`
block. -/
lemma mem_inputsOnly_of_notMem_outputs_cutSet {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hmq : θ.mode q = .outputs)
    {x : (Finset.univ : Finset (ZMod N))} (hxq : x ∉ q) (hxcut : x ∉ θ.cutSet q) :
    θ.mode (θ.blockOf ⟨x, Finset.mem_univ x⟩) = .inputs := by
  let r := θ.blockOf ⟨x, Finset.mem_univ x⟩
  have hr : r ∈ θ.part.parts := θ.blockOf_mem_parts _
  have hxr : x ∈ r := θ.mem_blockOf _
  have hr_ne_q : r ≠ q := fun h ↦ hxq (h ▸ hxr)
  cases hmr : θ.mode r
  · rfl
  · exfalso; apply hxcut; rw [θ.cutSet_outputs hmq]
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr⟩, by rw [hmr]; exact hxr⟩
  · exfalso; apply hxcut; rw [θ.cutSet_outputs hmq]
    exact Finset.mem_biUnion.2 ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr⟩, by rw [hmr]; exact hxr⟩

/-- A unit outside `q ∪ θ.cutSet q` whose successor lies in `θ.cutSet q` is damaged. -/
lemma damaged_of_inputsOnly_before_cutSet {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hmq : θ.mode q = .outputs)
    {x : (Finset.univ : Finset (ZMod N))} (hxq : x ∉ q) (hxcut : x ∉ θ.cutSet q)
    (hnext : uUnit (x.1 + 1) ∈ θ.cutSet q) :
    x ∈ damagedSet N θ := by
  let r := θ.blockOf ⟨x, Finset.mem_univ x⟩
  have hr : r ∈ θ.part.parts := θ.blockOf_mem_parts _
  have hxr : x ∈ r := θ.mem_blockOf _
  have hmr : θ.mode r = .inputs := mem_inputsOnly_of_notMem_outputs_cutSet hmq hxq hxcut
  refine mem_damagedSet_of_succ_mem_cutSet hr hxr ?_
  rw [θ.cutSet_inputs hmr]
  refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
  have hnext_cut := hnext
  rw [θ.cutSet_outputs hmq] at hnext_cut
  obtain ⟨s, hs_er, hs_mem⟩ := Finset.mem_biUnion.1 hnext_cut
  obtain ⟨_, hs⟩ := Finset.mem_erase.1 hs_er
  have hs_eq_r : s = r := by
    cases hms : θ.mode s <;> rw [hms] at hs_mem
    · exact absurd hs_mem (Finset.notMem_empty _)
    · exact θ.part.eq_of_mem_parts hs hr hs_mem hmem
    · exact θ.part.eq_of_mem_parts hs hr hs_mem hmem
  subst hs_eq_r
  rw [hmr] at hs_mem
  exact Finset.notMem_empty _ hs_mem

/-- Any nonempty cut set `θ.cutSet q` has a boundary start `y ∈ θ.cutSet q` with
`y - 1 ∉ θ.cutSet q`. -/
lemma exists_cutSet_start {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hq : q ∈ θ.part.parts)
    (hne : (θ.cutSet q).Nonempty) :
    ∃ y ∈ θ.cutSet q, uUnit (y.1 - 1) ∉ θ.cutSet q := by
  let C : Finset (ZMod N) := (θ.cutSet q).image Subtype.val
  have hCne : C.Nonempty := hne.image _
  have hCuniv : C ≠ Finset.univ := by
    intro h
    obtain ⟨j₀, hj₀⟩ := θ.part.nonempty_of_mem_parts hq
    have hj₀_in : j₀.1 ∈ C := by rw [h]; exact Finset.mem_univ j₀.1
    obtain ⟨k, hk, hkj⟩ := Finset.mem_image.1 hj₀_in
    have hj₀_cut : j₀ ∈ θ.cutSet q := Subtype.ext hkj ▸ hk
    exact θ.notMem_cutSet_self q hj₀ hj₀_cut
  obtain ⟨w, hwC, hw1C⟩ := exists_pred_notMem hCne hCuniv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hwC
  refine ⟨y, hy, fun hprev ↦ hw1C ?_⟩
  exact Finset.mem_image.2 ⟨uUnit (y.1 - 1), hprev, rfl⟩

/-- Damaged units belonging to blocks of mode `.inputs`. -/
noncomputable def inputsOnlyDamaged {N : ℕ} [NeZero N] (θ : FullCyclePartition N) :
    Finset (Finset.univ : Finset (ZMod N)) := by
  classical
  exact (θ.part.parts.filter fun r ↦ θ.mode r = .inputs).biUnion fun r ↦ r ∩ damagedSet N θ

/-- Membership characterization for `inputsOnlyDamaged`. -/
@[simp, grind =]
lemma mem_inputsOnlyDamaged_iff {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    (z : (Finset.univ : Finset (ZMod N))) :
    z ∈ inputsOnlyDamaged θ ↔
      ∃ r ∈ θ.part.parts, θ.mode r = .inputs ∧ z ∈ r ∧ z ∈ damagedSet N θ := by
  classical
  dsimp [inputsOnlyDamaged]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun ⟨r, ⟨hr1, hr2⟩, hz1, hz2⟩ ↦ ⟨r, hr1, hr2, hz1, hz2⟩,
    fun ⟨r, hr1, hr2, hz1, hz2⟩ ↦ ⟨r, ⟨hr1, hr2⟩, hz1, hz2⟩⟩

/-- Cardinality of `inputsOnlyDamaged θ` equals the sum of damaged counts over `.inputs` blocks.
-/
lemma card_inputsOnlyDamaged_eq_sum {N : ℕ} [NeZero N] (θ : FullCyclePartition N) :
    (inputsOnlyDamaged θ).card =
      ∑ r ∈ θ.part.parts.filter (fun r ↦ θ.mode r = .inputs), (r ∩ damagedSet N θ).card := by
  classical
  dsimp [inputsOnlyDamaged]
  rw [Finset.card_biUnion]
  intro r hr s hs hrs
  exact (θ.part.disjoint (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hs).1 hrs).mono
    Finset.inter_subset_left Finset.inter_subset_left

/-- For any `.outputs` block `q`, `θ.cutSet q` is disjoint from `inputsOnlyDamaged θ`. -/
lemma disjoint_cutSet_inputsOnlyDamaged {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hmq : θ.mode q = .outputs) :
    Disjoint (θ.cutSet q) (inputsOnlyDamaged θ) := by
  rw [Finset.disjoint_left]
  intro a hac hai
  dsimp [inputsOnlyDamaged] at hai
  obtain ⟨r, hr, ha_int⟩ := Finset.mem_biUnion.1 hai
  obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 hr
  have har := (Finset.mem_inter.1 ha_int).1
  rw [θ.cutSet_outputs hmq] at hac
  obtain ⟨s, hs_er, hs_mem⟩ := Finset.mem_biUnion.1 hac
  obtain ⟨_, hs_part⟩ := Finset.mem_erase.1 hs_er
  have hsr : s = r := by
    cases hms : θ.mode s <;> rw [hms] at hs_mem
    · exact absurd hs_mem (Finset.notMem_empty _)
    · exact θ.part.eq_of_mem_parts hs_part hr_part hs_mem har
    · exact θ.part.eq_of_mem_parts hs_part hr_part hs_mem har
  subst hsr
  rw [hmr] at hs_mem
  exact Finset.notMem_empty _ hs_mem

/-- For any `.outputs` block `q`, `q`, `θ.cutSet q`, and `inputsOnlyDamaged θ` are pairwise
disjoint subsets of `Finset.univ`. -/
lemma card_q_add_cutSet_add_inputsOnlyDamaged_le {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hq : q ∈ θ.part.parts) (hmq : θ.mode q = .outputs) :
    q.card + (θ.cutSet q).card + (inputsOnlyDamaged θ).card ≤ N := by
  have hdisj1 : Disjoint q (θ.cutSet q) :=
    Finset.disjoint_left.2 fun a ha hac ↦ θ.notMem_cutSet_self q ha hac
  have hdisj2 := disjoint_cutSet_inputsOnlyDamaged hmq
  have hdisj3 : Disjoint q (inputsOnlyDamaged θ) := by
    rw [Finset.disjoint_left]
    intro a haq hai
    dsimp [inputsOnlyDamaged] at hai
    obtain ⟨r, hr, ha_int⟩ := Finset.mem_biUnion.1 hai
    obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 hr
    have hqr : q = r := θ.part.eq_of_mem_parts hq hr_part haq (Finset.mem_inter.1 ha_int).1
    rw [hqr, hmr] at hmq
    cases hmq
  have hcard := Finset.card_le_card
    (Finset.subset_univ (q ∪ (θ.cutSet q ∪ inputsOnlyDamaged θ)))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2 ⟨hdisj1, hdisj3⟩),
    Finset.card_union_of_disjoint hdisj2, card_univ_fullCycle] at hcard
  omega

/-- Membership in `inputsOnlyDamaged θ` for a unit immediately preceding `θ.cutSet q`. -/
lemma mem_inputsOnlyDamaged_of_before_cutSet {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hmq : θ.mode q = .outputs)
    {x : (Finset.univ : Finset (ZMod N))} (hxq : x ∉ q) (hxcut : x ∉ θ.cutSet q)
    (hnext : uUnit (x.1 + 1) ∈ θ.cutSet q) :
    x ∈ inputsOnlyDamaged θ := by
  classical
  dsimp [inputsOnlyDamaged]
  rw [Finset.mem_biUnion]
  refine ⟨θ.blockOf ⟨x, Finset.mem_univ x⟩, ?_, Finset.mem_inter.2 ⟨θ.mem_blockOf _, ?_⟩⟩
  · exact Finset.mem_filter.2
      ⟨θ.blockOf_mem_parts _, mem_inputsOnly_of_notMem_outputs_cutSet hmq hxq hxcut⟩
  · exact damaged_of_inputsOnly_before_cutSet hmq hxq hxcut hnext

/-- A backward walk of length `L ≤ N` on `ZMod N` has `L` distinct elements. -/
lemma card_sub_walk_eq {N : ℕ} [NeZero N] (z : ZMod N) {L : ℕ} (hL : L ≤ N) :
    ((Finset.range L).image (fun m : ℕ ↦ uUnit (z - (m : ZMod N)))).card = L := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
  have hv : z - (m₁ : ZMod N) = z - (m₂ : ZMod N) := congrArg Subtype.val heq
  have hcast : (m₁ : ZMod N) = (m₂ : ZMod N) := by
    calc (m₁ : ZMod N) = z - (z - (m₁ : ZMod N)) := by ring
      _ = z - (z - (m₂ : ZMod N)) := by rw [hv]
      _ = (m₂ : ZMod N) := by ring
  rw [ZMod.natCast_eq_natCast_iff'] at hcast
  rwa [Nat.mod_eq_of_lt (lt_of_lt_of_le hm₁ hL), Nat.mod_eq_of_lt (lt_of_lt_of_le hm₂ hL)] at hcast

/-- Minimum backward walk from `x ∈ θ.cutSet q` to a boundary start of `θ.cutSet q`. -/
lemma exists_min_walk_to_cutSet_start {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hq : q ∈ θ.part.parts) {x : (Finset.univ : Finset (ZMod N))} (hx : x ∈ θ.cutSet q) :
    ∃ K < (θ.cutSet q).card,
      (∀ m ≤ K, uUnit (x.1 - (m : ZMod N)) ∈ θ.cutSet q) ∧
      uUnit (x.1 - ((K + 1 : ℕ) : ZMod N)) ∉ θ.cutSet q := by
  classical
  have hex : ∃ k : ℕ, uUnit (x.1 - ((k + 1 : ℕ) : ZMod N)) ∉ θ.cutSet q := by
    obtain ⟨j₀, hj₀⟩ := θ.part.nonempty_of_mem_parts hq
    refine ⟨(x.1 - j₀.1 - 1).val, ?_⟩
    have heq : uUnit (x.1 - (((x.1 - j₀.1 - 1).val + 1 : ℕ) : ZMod N)) = j₀ := by
      apply Subtype.ext; dsimp [uUnit]; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [heq]
    exact θ.notMem_cutSet_self q hj₀
  let K := Nat.find hex
  have hK_not : uUnit (x.1 - ((K + 1 : ℕ) : ZMod N)) ∉ θ.cutSet q := Nat.find_spec hex
  have hK_all : ∀ m ≤ K, uUnit (x.1 - (m : ZMod N)) ∈ θ.cutSet q := by
    intro m hm
    rcases m with _ | m
    · have h0 : uUnit (x.1 - ((0 : ℕ) : ZMod N)) = x := by apply Subtype.ext; simp [uUnit]
      rwa [h0]
    · by_contra hnot
      exact Nat.find_min hex (by omega : m < K) hnot
  have hK_lt : K < (θ.cutSet q).card := by
    have hleN : (θ.cutSet q).card ≤ N := by
      have hsub := Finset.card_le_card (Finset.subset_univ (θ.cutSet q))
      rwa [card_univ_fullCycle] at hsub
    have hK_lt_N : K < N := by
      by_contra hge
      have hsub : (Finset.range N).image (fun m : ℕ ↦ uUnit (x.1 - (m : ZMod N))) ⊆ θ.cutSet q := by
        intro z hz; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
        exact hK_all m (by have := Finset.mem_range.1 hm; omega)
      have hcard := Finset.card_le_card hsub
      rw [card_sub_walk_eq x.1 le_rfl] at hcard
      obtain ⟨j₀, hj₀⟩ := θ.part.nonempty_of_mem_parts hq
      have hltN : (θ.cutSet q).card < N := by
        have h1 := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ (θ.cutSet q), fun heq ↦
            θ.notMem_cutSet_self q hj₀ (by rw [heq]; exact Finset.mem_univ j₀)⟩)
        rwa [card_univ_fullCycle] at h1
      omega
    have hsub : (Finset.range (K + 1)).image (fun m : ℕ ↦ uUnit (x.1 - (m : ZMod N))) ⊆
        θ.cutSet q := by
      intro z hz; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
      exact hK_all m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
    have hcard := Finset.card_le_card hsub
    rw [card_sub_walk_eq x.1 (by omega)] at hcard
    omega
  exact ⟨K, hK_lt, hK_all, hK_not⟩

/-- If `y ∈ θ.cutSet q` and `y - 2 ∉ q ∪ θ.cutSet q`, then `y - 2 ∈ inputsOnlyDamaged θ`. -/
lemma mem_inputsOnlyDamaged_sub_two_of_notMem_cutSet {N : ℕ} [NeZero N]
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hmq : θ.mode q = .outputs) {y : (Finset.univ : Finset (ZMod N))} (hy_cut : y ∈ θ.cutSet q)
    (hy2_not_q : uUnit (y.1 - 2) ∉ q) (hy2_cut : uUnit (y.1 - 2) ∉ θ.cutSet q) :
    uUnit (y.1 - 2) ∈ inputsOnlyDamaged θ := by
  let y₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 1)
  let y₂ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 2)
  let r₁ := θ.blockOf ⟨y₁, Finset.mem_univ y₁⟩
  let r₂ := θ.blockOf ⟨y₂, Finset.mem_univ y₂⟩
  have hr₁ : r₁ ∈ θ.part.parts := θ.blockOf_mem_parts _
  have hr₂ : r₂ ∈ θ.part.parts := θ.blockOf_mem_parts _
  have hmr₂ : θ.mode r₂ = .inputs := mem_inputsOnly_of_notMem_outputs_cutSet hmq hy2_not_q hy2_cut
  have hy2_dam_set : y₂ ∈ damagedSet N θ := by
    by_cases hreq : r₂ = r₁
    · refine mem_damagedSet_of_add_two_mem_cutSet hr₂ (θ.mem_blockOf _) ?_
      rw [θ.cutSet_inputs hmr₂]
      have heq : uUnit (y₂.1 + 2) = y := Subtype.ext (sub_add_cancel y.1 2)
      rw [heq]
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hy_r₂ ↦ ?_⟩
      have hqy : y ∈ θ.cutSet q := hy_cut
      rw [θ.cutSet_outputs hmq] at hqy
      obtain ⟨s, hs_er, hs_mem⟩ := Finset.mem_biUnion.1 hqy
      obtain ⟨_, hs⟩ := Finset.mem_erase.1 hs_er
      have hs_eq : s = r₂ := by
        cases hms : θ.mode s <;> rw [hms] at hs_mem
        · exact absurd hs_mem (Finset.notMem_empty _)
        · exact θ.part.eq_of_mem_parts hs hr₂ hs_mem hy_r₂
        · exact θ.part.eq_of_mem_parts hs hr₂ hs_mem hy_r₂
      subst hs_eq
      rw [hmr₂] at hs_mem
      exact Finset.notMem_empty _ hs_mem
    · refine mem_damagedSet_of_succ_mem_cutSet hr₂ (θ.mem_blockOf _) ?_
      rw [θ.cutSet_inputs hmr₂]
      have heq : uUnit (y₂.1 + 1) = y₁ := by apply Subtype.ext; dsimp [y₂, y₁, uUnit]; ring
      rw [heq]
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hy1_r₂ ↦ hreq ?_⟩
      exact θ.part.eq_of_mem_parts hr₂ hr₁ hy1_r₂ (θ.mem_blockOf _)
  classical
  dsimp [inputsOnlyDamaged]
  rw [Finset.mem_biUnion]
  exact ⟨r₂, Finset.mem_filter.2 ⟨hr₂, hmr₂⟩,
    Finset.mem_inter.2 ⟨θ.mem_blockOf _, hy2_dam_set⟩⟩

/-- An undamaged `.outputs` block `q` with nonempty cut set forces `2 ≤ (inputsOnlyDamaged θ).card`.
-/
lemma two_le_inputsOnlyDamaged_of_outputs_undamaged {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hq : q ∈ θ.part.parts) (hmq : θ.mode q = .outputs) (hne : (θ.cutSet q).Nonempty)
    (hundam : (q ∩ damagedSet N θ).card = 0) :
    2 ≤ (inputsOnlyDamaged θ).card := by
  obtain ⟨y, hy_cut, hy1_not_cut⟩ := exists_cutSet_start hq hne
  let y₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 1)
  let y₂ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 2)
  obtain ⟨hy1_not_q, hy2_not_q⟩ := outputs_undamaged_preceders hq hundam hy_cut
  have hy1_succ : uUnit (y₁.1 + 1) ∈ θ.cutSet q := by
    have heq : uUnit (y₁.1 + 1) = y := Subtype.ext (sub_add_cancel y.1 1)
    rwa [heq]
  have hy1_dam : y₁ ∈ inputsOnlyDamaged θ :=
    mem_inputsOnlyDamaged_of_before_cutSet hmq hy1_not_q hy1_not_cut hy1_succ
  by_cases hy2_cut : y₂ ∈ θ.cutSet q
  · obtain ⟨K, _, hK_all, hK_not⟩ := exists_min_walk_to_cutSet_start hq hy2_cut
    let y' : (Finset.univ : Finset (ZMod N)) := uUnit (y₂.1 - (K : ZMod N))
    let y'₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y'.1 - 1)
    have hy'_cut : y' ∈ θ.cutSet q := hK_all K le_rfl
    have hy'1_not_cut : y'₁ ∉ θ.cutSet q := by
      have heq : y'₁ = uUnit (y₂.1 - ((K + 1 : ℕ) : ZMod N)) := by
        apply Subtype.ext; dsimp [y'₁, y', uUnit]; push_cast; ring
      rwa [heq]
    obtain ⟨hy'1_not_q, _⟩ := outputs_undamaged_preceders hq hundam hy'_cut
    have hy'1_succ : uUnit (y'₁.1 + 1) ∈ θ.cutSet q := by
      have heq : uUnit (y'₁.1 + 1) = y' := Subtype.ext (sub_add_cancel y'.1 1)
      rwa [heq]
    have hy'1_dam : y'₁ ∈ inputsOnlyDamaged θ :=
      mem_inputsOnlyDamaged_of_before_cutSet hmq hy'1_not_q hy'1_not_cut hy'1_succ
    have hne_pair : y'₁ ≠ y₁ := by
      intro heq
      have hv : y.1 - ((K + 2 : ℕ) : ZMod N) = y.1 := by
        have hv0 : y'.1 - 1 = y.1 - 1 := congrArg Subtype.val heq
        calc y.1 - ((K + 2 : ℕ) : ZMod N) = (y'.1 - 1) + 1 := by
              dsimp [y', y₂, uUnit]; push_cast; ring
          _ = (y.1 - 1) + 1 := by rw [hv0]
          _ = y.1 := sub_add_cancel y.1 1
      have htot := card_q_add_cutSet_add_inputsOnlyDamaged_le hq hmq
      have hq_pos : 1 ≤ q.card := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hq)
      have hy1_pos : 1 ≤ (inputsOnlyDamaged θ).card := Finset.card_pos.2 ⟨y₁, hy1_dam⟩
      exact sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < K + 2) (by omega : K + 2 < N) hv
    have hsub : ({y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆ inputsOnlyDamaged θ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))).card :=
          (Finset.card_pair hne_pair).symm
      _ ≤ (inputsOnlyDamaged θ).card := Finset.card_le_card hsub
  · have hy2_dam := mem_inputsOnlyDamaged_sub_two_of_notMem_cutSet hmq hy_cut hy2_not_q hy2_cut
    have hne_pair : y₂ ≠ y₁ := fun h ↦
      sub_two_ne_sub_one_of_two_le (by omega) y.1 (congrArg Subtype.val h)
    have hsub : ({y₂, y₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆ inputsOnlyDamaged θ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({y₂, y₁} : Finset (Finset.univ : Finset (ZMod N))).card :=
          (Finset.card_pair hne_pair).symm
      _ ≤ (inputsOnlyDamaged θ).card := Finset.card_le_card hsub

/-- When `(inputsOnlyDamaged θ).card = 2`, the cut set of an undamaged `.outputs` block `q` is a
single contiguous cyclic arc preceded by `inputsOnlyDamaged θ`. -/
lemma cutSet_eq_arc_of_outputs_undamaged_of_card_eq_two {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {θ : FullCyclePartition N} {q : Finset (Finset.univ : Finset (ZMod N))}
    (hq : q ∈ θ.part.parts) (hmq : θ.mode q = .outputs) (hne : (θ.cutSet q).Nonempty)
    (hundam : (q ∩ damagedSet N θ).card = 0) (hcard2 : (inputsOnlyDamaged θ).card = 2) :
    ∃ y ∈ θ.cutSet q,
      inputsOnlyDamaged θ = {uUnit (y.1 - 2), uUnit (y.1 - 1)} ∧
      θ.cutSet q = (arcAt N y.1 (θ.cutSet q).card).image uUnit := by
  obtain ⟨y, hy_cut, hy1_not_cut⟩ := exists_cutSet_start hq hne
  let y₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 1)
  let y₂ : (Finset.univ : Finset (ZMod N)) := uUnit (y.1 - 2)
  obtain ⟨hy1_not_q, hy2_not_q⟩ := outputs_undamaged_preceders hq hundam hy_cut
  have hy1_succ : uUnit (y₁.1 + 1) ∈ θ.cutSet q := by
    have heq : uUnit (y₁.1 + 1) = y := Subtype.ext (sub_add_cancel y.1 1)
    rwa [heq]
  have hy1_dam : y₁ ∈ inputsOnlyDamaged θ :=
    mem_inputsOnlyDamaged_of_before_cutSet hmq hy1_not_q hy1_not_cut hy1_succ
  have hbound_cut : (θ.cutSet q).card ≤ N - 3 := by
    have htot := card_q_add_cutSet_add_inputsOnlyDamaged_le hq hmq
    have hq_pos : 1 ≤ q.card := Finset.card_pos.2 (θ.part.nonempty_of_mem_parts hq)
    omega
  have hy2_not_cut : y₂ ∉ θ.cutSet q := by
    intro hy2_cut
    obtain ⟨K, hK_lt, hK_all, hK_not⟩ := exists_min_walk_to_cutSet_start hq hy2_cut
    let y' : (Finset.univ : Finset (ZMod N)) := uUnit (y₂.1 - (K : ZMod N))
    let y'₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y'.1 - 1)
    let y'₂ : (Finset.univ : Finset (ZMod N)) := uUnit (y'.1 - 2)
    have hy'_cut : y' ∈ θ.cutSet q := hK_all K le_rfl
    have hy'1_not_cut : y'₁ ∉ θ.cutSet q := by
      have heq : y'₁ = uUnit (y₂.1 - ((K + 1 : ℕ) : ZMod N)) := by
        apply Subtype.ext; dsimp [y'₁, y', uUnit]; push_cast; ring
      rwa [heq]
    obtain ⟨hy'1_not_q, hy'2_not_q⟩ := outputs_undamaged_preceders hq hundam hy'_cut
    have hy'1_succ : uUnit (y'₁.1 + 1) ∈ θ.cutSet q := by
      have heq : uUnit (y'₁.1 + 1) = y' := Subtype.ext (sub_add_cancel y'.1 1)
      rwa [heq]
    have hy'1_dam : y'₁ ∈ inputsOnlyDamaged θ :=
      mem_inputsOnlyDamaged_of_before_cutSet hmq hy'1_not_q hy'1_not_cut hy'1_succ
    have hy'1_val : y'₁.1 = y.1 - ((K + 3 : ℕ) : ZMod N) := by
      dsimp [y'₁, y', y₂, uUnit]; push_cast; ring
    have hne_y'1_y1 : y'₁ ≠ y₁ := by
      intro heq
      have hv : y.1 - ((K + 3 : ℕ) : ZMod N) = y.1 - 1 := by
        rw [← hy'1_val]; exact congrArg Subtype.val heq
      apply sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < K + 2) (by omega : K + 2 < N)
      calc y.1 - ((K + 2 : ℕ) : ZMod N) = (y.1 - ((K + 3 : ℕ) : ZMod N)) + 1 := by
            push_cast; ring
        _ = (y.1 - 1) + 1 := by rw [hv]
        _ = y.1 := sub_add_cancel y.1 1
    by_cases hy'2_cut : y'₂ ∈ θ.cutSet q
    · classical
      obtain ⟨K', hK'_lt, hK'_all, hK'_not⟩ := exists_min_walk_to_cutSet_start hq hy'2_cut
      let y'' : (Finset.univ : Finset (ZMod N)) := uUnit (y'₂.1 - (K' : ZMod N))
      let y''₁ : (Finset.univ : Finset (ZMod N)) := uUnit (y''.1 - 1)
      have hy''_cut : y'' ∈ θ.cutSet q := hK'_all K' le_rfl
      have hy''1_not_cut : y''₁ ∉ θ.cutSet q := by
        have heq : y''₁ = uUnit (y'₂.1 - ((K' + 1 : ℕ) : ZMod N)) := by
          apply Subtype.ext; dsimp [y''₁, y'', uUnit]; push_cast; ring
        rwa [heq]
      obtain ⟨hy''1_not_q, _⟩ := outputs_undamaged_preceders hq hundam hy''_cut
      have hy''1_succ : uUnit (y''₁.1 + 1) ∈ θ.cutSet q := by
        have heq : uUnit (y''₁.1 + 1) = y'' := Subtype.ext (sub_add_cancel y''.1 1)
        rwa [heq]
      have hy''1_dam : y''₁ ∈ inputsOnlyDamaged θ :=
        mem_inputsOnlyDamaged_of_before_cutSet hmq hy''1_not_q hy''1_not_cut hy''1_succ
      have hy''1_val : y''₁.1 = y.1 - ((K + K' + 5 : ℕ) : ZMod N) := by
        dsimp [y''₁, y'', y'₂, y', y₂, uUnit]; push_cast; ring
      have hKK' : K + K' + 5 ≤ N := by
        let S₁ := (Finset.range (K + 1)).image (fun m : ℕ ↦ uUnit (y₂.1 - (m : ZMod N)))
        let S₂ := (Finset.range (K' + 1)).image (fun m : ℕ ↦ uUnit (y'₂.1 - (m : ZMod N)))
        have hS₁_sub : S₁ ⊆ θ.cutSet q := by
          intro z hz; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
          exact hK_all m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        have hS₂_sub : S₂ ⊆ θ.cutSet q := by
          intro z hz; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz
          exact hK'_all m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        have hdisj_S : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          by_contra hnot_disj
          push Not at hnot_disj
          obtain ⟨z₀, hz₀_1, hz₀_2⟩ := hnot_disj
          obtain ⟨m₂_0, hm₂_0, rfl⟩ := Finset.mem_image.1 hz₀_2
          have hex_m : ∃ m : ℕ, m < K' + 1 ∧ uUnit (y'₂.1 - (m : ZMod N)) ∈ S₁ :=
            ⟨m₂_0, Finset.mem_range.1 hm₂_0, hz₀_1⟩
          let m₂ := Nat.find hex_m
          obtain ⟨hm₂, hm₂_in⟩ := Nat.find_spec hex_m
          obtain ⟨m₁, hm₁, heq⟩ := Finset.mem_image.1 hm₂_in
          rw [Finset.mem_range] at hm₁
          have hv : y'₂.1 - (m₂ : ZMod N) = y₂.1 - (m₁ : ZMod N) := (congrArg Subtype.val heq).symm
          rcases h_m2 : m₂ with _ | m₂'
          · rw [h_m2] at hv
            apply sub_natCast_ne_self_of_pos_of_lt y₂.1
              (by omega : 0 < K + 2 - m₁) (by omega : K + 2 - m₁ < N)
            rw [Nat.cast_sub (by omega)]
            have hy'2_rel : y'₂.1 = y₂.1 - ((K : ZMod N) + 2) := by
              dsimp [y'₂, y', uUnit]; ring
            rw [hy'2_rel] at hv
            calc y₂.1 - (((K + 2 : ℕ) : ZMod N) - (m₁ : ZMod N))
                = (y₂.1 - ((K : ZMod N) + 2) - ((0 : ℕ) : ZMod N)) + (m₁ : ZMod N) := by
                  simp; ring
              _ = (y₂.1 - (m₁ : ZMod N)) + (m₁ : ZMod N) := by rw [hv]
              _ = y₂.1 := sub_add_cancel _ _
          · have hm₂' : m₂ < K' + 1 := hm₂
            rw [h_m2] at hv hm₂'
            rcases m₁ with _ | m₁'
            · apply hy1_not_cut
              have heq_y1 : uUnit (y.1 - 1) = uUnit (y'₂.1 - (m₂' : ZMod N)) := by
                apply Subtype.ext
                dsimp [uUnit]
                have hy2_rel : y₂.1 = y.1 - 2 := rfl
                have hstep : y'₂.1 - (m₂' : ZMod N) = (y'₂.1 - ((m₂' + 1 : ℕ) : ZMod N)) + 1 := by
                  push_cast; ring
                rw [hstep, hv, hy2_rel]
                simp; ring
              rw [heq_y1]
              exact hK'_all m₂' (by omega)
            · refine Nat.find_min hex_m (by rw [h_m2]; omega : m₂' < m₂) ⟨by omega, ?_⟩
              refine Finset.mem_image.2 ⟨m₁', Finset.mem_range.2 (by omega), ?_⟩
              apply Subtype.ext
              dsimp [uUnit]
              have hstep2 : y'₂.1 - (m₂' : ZMod N) =
                  (y'₂.1 - ((m₂' + 1 : ℕ) : ZMod N)) + 1 := by push_cast; ring
              have hstep1 : y₂.1 - (m₁' : ZMod N) =
                  (y₂.1 - ((m₁' + 1 : ℕ) : ZMod N)) + 1 := by push_cast; ring
              rw [hstep2, hstep1, hv]
        have hunion := Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
        rw [Finset.card_union_of_disjoint hdisj_S,
          card_sub_walk_eq y₂.1 (by omega), card_sub_walk_eq y'₂.1 (by omega)] at hunion
        omega
      have hne_y''_y' : y''₁ ≠ y'₁ := by
        intro heq
        have hv : y.1 - ((K + K' + 5 : ℕ) : ZMod N) = y.1 - ((K + 3 : ℕ) : ZMod N) := by
          rw [← hy''1_val, ← hy'1_val]; exact congrArg Subtype.val heq
        apply sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < K' + 2) (by omega : K' + 2 < N)
        calc y.1 - ((K' + 2 : ℕ) : ZMod N)
            = (y.1 - ((K + K' + 5 : ℕ) : ZMod N)) + ((K + 3 : ℕ) : ZMod N) := by
              push_cast; ring
          _ = (y.1 - ((K + 3 : ℕ) : ZMod N)) + ((K + 3 : ℕ) : ZMod N) := by rw [hv]
          _ = y.1 := sub_add_cancel _ _
      have hne_y''_y : y''₁ ≠ y₁ := by
        intro heq
        have hv : y.1 - ((K + K' + 5 : ℕ) : ZMod N) = y.1 - 1 := by
          rw [← hy''1_val]; exact congrArg Subtype.val heq
        apply sub_natCast_ne_self_of_pos_of_lt y.1
          (by omega : 0 < K + K' + 4) (by omega : K + K' + 4 < N)
        calc y.1 - ((K + K' + 4 : ℕ) : ZMod N)
            = (y.1 - ((K + K' + 5 : ℕ) : ZMod N)) + 1 := by push_cast; ring
          _ = (y.1 - 1) + 1 := by rw [hv]
          _ = y.1 := sub_add_cancel _ _
      have hsub3 : ({y''₁, y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆
          inputsOnlyDamaged θ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hnot1 : y''₁ ∉ ({y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))) := by
        simp [hne_y''_y', hne_y''_y]
      have h3 : 3 ≤ (inputsOnlyDamaged θ).card := by
        calc 3 = ({y''₁, y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))).card := by
              rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne_y'1_y1]
          _ ≤ (inputsOnlyDamaged θ).card := Finset.card_le_card hsub3
      omega
    · have hy'2_dam :=
        mem_inputsOnlyDamaged_sub_two_of_notMem_cutSet hmq hy'_cut hy'2_not_q hy'2_cut
      have hy'2_val : y'₂.1 = y.1 - ((K + 4 : ℕ) : ZMod N) := by
        dsimp [y'₂, y', y₂, uUnit]; push_cast; ring
      have hne_y'2_y1 : y'₂ ≠ y₁ := by
        intro heq
        have hv : y.1 - ((K + 4 : ℕ) : ZMod N) = y.1 - 1 := by
          rw [← hy'2_val]; exact congrArg Subtype.val heq
        apply sub_natCast_ne_self_of_pos_of_lt y.1 (by omega : 0 < K + 3) (by omega : K + 3 < N)
        calc y.1 - ((K + 3 : ℕ) : ZMod N)
            = (y.1 - ((K + 4 : ℕ) : ZMod N)) + 1 := by push_cast; ring
          _ = (y.1 - 1) + 1 := by rw [hv]
          _ = y.1 := sub_add_cancel y.1 1
      have hsub3 : ({y'₂, y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆
          inputsOnlyDamaged θ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hne_y'2_y'1 : y'₂ ≠ y'₁ := fun h ↦
        sub_two_ne_sub_one_of_two_le (by omega) y'.1 (congrArg Subtype.val h)
      have hnot1 : y'₂ ∉ ({y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))) := by
        simp [hne_y'2_y'1, hne_y'2_y1]
      have h3 : 3 ≤ (inputsOnlyDamaged θ).card := by
        calc 3 = ({y'₂, y'₁, y₁} : Finset (Finset.univ : Finset (ZMod N))).card := by
              rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hne_y'1_y1]
          _ ≤ (inputsOnlyDamaged θ).card := Finset.card_le_card hsub3
      omega
  have hy2_dam := mem_inputsOnlyDamaged_sub_two_of_notMem_cutSet hmq hy_cut hy2_not_q hy2_not_cut
  have hne_pair : y₂ ≠ y₁ := fun h ↦
    sub_two_ne_sub_one_of_two_le (by omega) y.1 (congrArg Subtype.val h)
  have hsub2 : ({y₂, y₁} : Finset (Finset.univ : Finset (ZMod N))) ⊆ inputsOnlyDamaged θ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq_dam : inputsOnlyDamaged θ = {y₂, y₁} :=
    (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne_pair, hcard2])).symm
  have hfwd : ∀ m < (θ.cutSet q).card, uUnit (y.1 + (m : ZMod N)) ∈ θ.cutSet q := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | m
      · have h0 : uUnit (y.1 + ((0 : ℕ) : ZMod N)) = y := by apply Subtype.ext; simp [uUnit]
        rwa [h0]
      · have hprev : uUnit (y.1 + (m : ZMod N)) ∈ θ.cutSet q := ih m (by omega) (by omega)
        by_contra hnext_not
        let seg := (Finset.range (m + 1)).image (fun k : ℕ ↦ uUnit (y.1 + (k : ZMod N)))
        have hseg_sub : seg ⊆ θ.cutSet q := by
          intro z hz; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
          have hk_lt : k < m + 1 := Finset.mem_range.1 hk
          exact ih k hk_lt (by omega)
        have hseg_card : seg.card = m + 1 := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
          have hv : y.1 + (k₁ : ZMod N) = y.1 + (k₂ : ZMod N) := congrArg Subtype.val heq
          have hcast : (k₁ : ZMod N) = (k₂ : ZMod N) := add_left_cancel hv
          rw [ZMod.natCast_eq_natCast_iff'] at hcast
          rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcast
        have hrem_ne : (θ.cutSet q \ seg).Nonempty :=
          Finset.card_pos.1 (by rw [Finset.card_sdiff_of_subset hseg_sub]; omega)
        obtain ⟨x₀, hx₀⟩ := hrem_ne
        obtain ⟨hx₀_cut, hx₀_not_seg⟩ := Finset.mem_sdiff.1 hx₀
        obtain ⟨K, _, hK_all, hK_not⟩ := exists_min_walk_to_cutSet_start hq hx₀_cut
        let y' := uUnit (x₀.1 - (K : ZMod N))
        let y'₁ := uUnit (y'.1 - 1)
        have hy'_cut : y' ∈ θ.cutSet q := hK_all K le_rfl
        have hy'1_not_cut : y'₁ ∉ θ.cutSet q := by
          have heq : y'₁ = uUnit (x₀.1 - ((K + 1 : ℕ) : ZMod N)) := by
            apply Subtype.ext; dsimp [y'₁, y', uUnit]; push_cast; ring
          rwa [heq]
        obtain ⟨hy'1_not_q, _⟩ := outputs_undamaged_preceders hq hundam hy'_cut
        have hy'1_succ : uUnit (y'₁.1 + 1) ∈ θ.cutSet q := by
          have heq : uUnit (y'₁.1 + 1) = y' := Subtype.ext (sub_add_cancel y'.1 1)
          rwa [heq]
        have hy'1_in : y'₁ ∈ ({y₂, y₁} : Finset (Finset.univ : Finset (ZMod N))) :=
          heq_dam ▸ mem_inputsOnlyDamaged_of_before_cutSet hmq hy'1_not_q hy'1_not_cut hy'1_succ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'1_in
        rcases hy'1_in with h_eq2 | h_eq1
        · have hy'_eq_y1 : y' = uUnit (y.1 - 1) := by
            apply Subtype.ext
            have hv0 : y'.1 - 1 = y.1 - 2 := congrArg Subtype.val h_eq2
            dsimp [uUnit]
            calc y'.1 = (y'.1 - 1) + 1 := (sub_add_cancel y'.1 1).symm
              _ = (y.1 - 2) + 1 := by rw [hv0]
              _ = y.1 - 1 := by ring
          apply hy1_not_cut
          rw [← hy'_eq_y1]
          exact hy'_cut
        · have hy'_eq_y : y' = y := by
            apply Subtype.ext
            have hv0 : y'.1 - 1 = y.1 - 1 := congrArg Subtype.val h_eq1
            calc y'.1 = (y'.1 - 1) + 1 := (sub_add_cancel y'.1 1).symm
              _ = (y.1 - 1) + 1 := by rw [hv0]
              _ = y.1 := sub_add_cancel y.1 1
          have hK_le : K ≤ m := by
            by_contra hgt
            have hmem_m1 := hK_all (K - (m + 1)) (by omega)
            have heq_m1 : uUnit (x₀.1 - ((K - (m + 1) : ℕ) : ZMod N)) =
                uUnit (y.1 + ((m + 1 : ℕ) : ZMod N)) := by
              apply Subtype.ext
              rw [Nat.cast_sub (by omega)]
              have hy_val : y.1 = x₀.1 - (K : ZMod N) := congrArg Subtype.val hy'_eq_y.symm
              dsimp [uUnit]; push_cast; rw [hy_val]; ring
            rw [heq_m1] at hmem_m1
            exact hnext_not hmem_m1
          apply hx₀_not_seg
          refine Finset.mem_image.2 ⟨K, Finset.mem_range.2 (by omega), ?_⟩
          apply Subtype.ext
          have hy_val : y.1 = x₀.1 - (K : ZMod N) := congrArg Subtype.val hy'_eq_y.symm
          dsimp [uUnit]; rw [hy_val]; ring
  have harc_sub : (arcAt N y.1 (θ.cutSet q).card).image uUnit ⊆ θ.cutSet q := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [mem_arcAt_iff] at hw
    obtain ⟨m, hm, rfl⟩ := hw
    exact hfwd m hm
  have harc_card : ((arcAt N y.1 (θ.cutSet q).card).image uUnit).card = (θ.cutSet q).card := by
    rw [Finset.card_image_of_injective _ (uUnit_injective N),
      card_arcAt_of_le y.1 (by omega)]
  exact ⟨y, hy_cut, heq_dam, (Finset.eq_of_subset_of_card_le harc_sub (by omega)).symm⟩

/-- Two distinct undamaged `.outputs` blocks cannot coexist when `(inputsOnlyDamaged θ).card = 2`.
-/
lemma not_two_outputs_undamaged_of_card_inputsOnlyDamaged_eq_two {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) {θ : FullCyclePartition N}
    {q₁ q₂ : Finset (Finset.univ : Finset (ZMod N))}
    (hq₁ : q₁ ∈ θ.part.parts) (hq₂ : q₂ ∈ θ.part.parts) (hne12 : q₁ ≠ q₂)
    (hm₁ : θ.mode q₁ = .outputs) (hm₂ : θ.mode q₂ = .outputs)
    (hundam₁ : (q₁ ∩ damagedSet N θ).card = 0)
    (hundam₂ : (q₂ ∩ damagedSet N θ).card = 0)
    (hcard2 : (inputsOnlyDamaged θ).card = 2) :
    False := by
  have hq₂_sub₁ : q₂ ⊆ θ.cutSet q₁ := by
    intro z hz; rw [θ.cutSet_outputs hm₁]
    exact Finset.mem_biUnion.2
      ⟨q₂, Finset.mem_erase.2 ⟨hne12.symm, hq₂⟩, by rw [hm₂]; exact hz⟩
  have hq₁_sub₂ : q₁ ⊆ θ.cutSet q₂ := by
    intro z hz; rw [θ.cutSet_outputs hm₂]
    exact Finset.mem_biUnion.2
      ⟨q₁, Finset.mem_erase.2 ⟨hne12, hq₁⟩, by rw [hm₁]; exact hz⟩
  obtain ⟨y₁, hy₁_cut, hdam₁, harc₁⟩ :=
    cutSet_eq_arc_of_outputs_undamaged_of_card_eq_two hN hq₁ hm₁
      ((θ.part.nonempty_of_mem_parts hq₂).mono hq₂_sub₁) hundam₁ hcard2
  obtain ⟨y₂, hy₂_cut, hdam₂, harc₂⟩ :=
    cutSet_eq_arc_of_outputs_undamaged_of_card_eq_two hN hq₂ hm₂
      ((θ.part.nonempty_of_mem_parts hq₁).mono hq₁_sub₂) hundam₂ hcard2
  have hy₁_not_dam : y₁ ∉ inputsOnlyDamaged θ :=
    Finset.disjoint_left.1 (disjoint_cutSet_inputsOnlyDamaged hm₁) hy₁_cut
  have hy_eq : y₁ = y₂ := by
    have hmem : uUnit (y₁.1 - 1) ∈ ({uUnit (y₂.1 - 2), uUnit (y₂.1 - 1)} :
        Finset (Finset.univ : Finset (ZMod N))) := by
      rw [← hdam₂, hdam₁]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h12 | h11
    · exfalso
      apply hy₁_not_dam
      rw [hdam₂]
      have hy1_eq : y₁ = uUnit (y₂.1 - 1) := by
        apply Subtype.ext
        have hv : y₁.1 - 1 = y₂.1 - 2 := congrArg Subtype.val h12
        calc y₁.1 = (y₁.1 - 1) + 1 := (sub_add_cancel y₁.1 1).symm
          _ = (y₂.1 - 2) + 1 := by rw [hv]
          _ = y₂.1 - 1 := by ring
      rw [hy1_eq]; simp
    · apply Subtype.ext
      have hv : y₁.1 - 1 = y₂.1 - 1 := congrArg Subtype.val h11
      calc y₁.1 = (y₁.1 - 1) + 1 := (sub_add_cancel y₁.1 1).symm
        _ = (y₂.1 - 1) + 1 := by rw [hv]
        _ = y₂.1 := sub_add_cancel y₂.1 1
  subst hy_eq
  rcases le_total (θ.cutSet q₁).card (θ.cutSet q₂).card with hle | hle
  · have hsub : θ.cutSet q₁ ⊆ θ.cutSet q₂ := by
      rw [harc₁, harc₂]; exact Finset.image_subset_image (arcAt_mono N y₁.1 hle)
    obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hq₂
    exact θ.notMem_cutSet_self q₂ hx (hsub (hq₂_sub₁ hx))
  · have hsub : θ.cutSet q₂ ⊆ θ.cutSet q₁ := by
      rw [harc₁, harc₂]; exact Finset.image_subset_image (arcAt_mono N y₁.1 hle)
    obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hq₁
    exact θ.notMem_cutSet_self q₁ hx (hsub (hq₁_sub₂ hx))

/-- If `q` has mode `.outputs` and every other block has mode `.inputs`, then `θ.cutSet q = ∅`.
-/
lemma cutSet_outputs_eq_empty {N : ℕ} [NeZero N] {θ : FullCyclePartition N}
    {q : Finset (Finset.univ : Finset (ZMod N))} (hmq : θ.mode q = .outputs)
    (hother : ∀ s ∈ θ.part.parts, s ≠ q → θ.mode s = .inputs) :
    θ.cutSet q = ∅ := by
  rw [θ.cutSet_outputs hmq, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨s, hs, hs_mem⟩ := Finset.mem_biUnion.1 hz
  obtain ⟨hs_ne, hs_part⟩ := Finset.mem_erase.1 hs
  rw [hother s hs_part hs_ne] at hs_mem
  exact Finset.notMem_empty _ hs_mem

private lemma partition_mode_split {N : ℕ} [NeZero N] (θ : FullCyclePartition N)
    {I_parts O_parts : Finset (Finset (Finset.univ : Finset (ZMod N)))}
    (hI_def : I_parts = θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs)
    (hO_def : O_parts = θ.part.parts.filter fun p ↦ θ.mode p = .outputs) :
    I_parts.card + O_parts.card = θ.part.parts.card ∧
      damagedCount N Finset.univ θ =
        (∑ p ∈ I_parts, (p ∩ damagedSet N θ).card) +
          (∑ q ∈ O_parts, (q ∩ damagedSet N θ).card) ∧
      I_parts.card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card := by
  classical
  subst hI_def hO_def
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm]; exact Finset.card_filter_add_card_filter_not (fun p ↦ θ.mode p = .outputs)
  · rw [damagedCount_eq_sum_blocks, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not θ.part.parts
      (fun p ↦ θ.mode p = .outputs) (fun p ↦ (p ∩ damagedSet N θ).card)).symm
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ one_le_blockDamaged_of_cutSet_eq_sdiff θ
      (Finset.mem_filter.1 hp).1
      (cutSet_eq_sdiff_of_mode_ne_outputs θ (Finset.mem_filter.1 hp).2)

/-- Any partition damaging at most `2` units has strictly fewer than `2` `.outputs` blocks. -/
lemma card_outputs_lt_two_of_damagedCount_le_two {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {θ : FullCyclePartition N} (hd : damagedCount N Finset.univ θ ≤ 2) :
    (θ.part.parts.filter fun p ↦ θ.mode p = .outputs).card < 2 := by
  classical
  obtain ⟨hsum_parts, hdam_split, hI_le⟩ := partition_mode_split θ rfl rfl
  set I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  set O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  have hJ_le : (inputsOnlyDamaged θ).card ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card := by
    rw [card_inputsOnlyDamaged_eq_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ ?_) (fun _ _ _ ↦ Nat.zero_le _)
    obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_filter.2 ⟨hr_part, by rw [hmr]; decide⟩
  by_contra hO2
  change ¬ O_parts.card < 2 at hO2
  by_cases hI0 : I_parts.card = 0
  · have hallO : ∀ p ∈ θ.part.parts, θ.mode p = .outputs := fun p hp ↦ by
      by_contra hm
      have hpos : 0 < I_parts.card := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, hm⟩⟩
      omega
    have hO_le : O_parts.card ≤ ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card := by
      calc O_parts.card = ∑ _q ∈ O_parts, 1 := by simp
        _ ≤ ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card :=
          Finset.sum_le_sum fun q hq ↦ one_le_blockDamaged_of_cutSet_eq_sdiff θ
            (Finset.mem_filter.1 hq).1
            (cutSet_eq_sdiff_of_forall_outputs hallO (Finset.mem_filter.1 hq).1)
    have hO_eq2 : O_parts.card = 2 := by omega
    obtain ⟨q₁, q₂, hne12, hO_eq⟩ := Finset.card_eq_two.1 hO_eq2
    obtain ⟨hq₁_part, _⟩ := Finset.mem_filter.1 (by rw [hO_eq]; simp : q₁ ∈ O_parts)
    obtain ⟨hq₂_part, _⟩ := Finset.mem_filter.1 (by rw [hO_eq]; simp : q₂ ∈ O_parts)
    have hsumI : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card = 0 :=
      Finset.sum_eq_zero fun p hp ↦
        (Nat.not_lt_of_ge (Finset.card_pos.2 ⟨p, hp⟩) (by omega)).elim
    have hsumO' : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card =
        (q₁ ∩ damagedSet N θ).card + (q₂ ∩ damagedSet N θ).card := by
      rw [hO_eq, Finset.sum_pair hne12]
    have hd₁ := one_le_blockDamaged_of_cutSet_eq_sdiff θ hq₁_part
      (cutSet_eq_sdiff_of_forall_outputs hallO hq₁_part)
    have hd₂ := one_le_blockDamaged_of_cutSet_eq_sdiff θ hq₂_part
      (cutSet_eq_sdiff_of_forall_outputs hallO hq₂_part)
    have hq₁_c1 := card_eq_one_of_blockDamaged_eq_one hN hq₁_part
      (cutSet_eq_sdiff_of_forall_outputs hallO hq₁_part) (by omega)
    have hq₂_c1 := card_eq_one_of_blockDamaged_eq_one hN hq₂_part
      (cutSet_eq_sdiff_of_forall_outputs hallO hq₂_part) (by omega)
    have hsum_all := θ.part.sum_card_parts
    have hparts_eq : θ.part.parts = O_parts := by
      ext p; simp only [O_parts, Finset.mem_filter]
      exact ⟨fun hp ↦ ⟨hp, hallO p hp⟩, fun h ↦ h.1⟩
    rw [hparts_eq, hO_eq, Finset.sum_pair hne12, card_univ_fullCycle] at hsum_all
    omega
  · have hI1 : 1 ≤ ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card := by omega
    obtain ⟨q₁, hq₁_mem, hq₁_undam⟩ :
        ∃ q₁ ∈ O_parts, (q₁ ∩ damagedSet N θ).card = 0 := by
      by_contra hall_pos; push Not at hall_pos
      have hge2 : 2 ≤ ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card := by
        calc 2 ≤ O_parts.card := by omega
          _ = ∑ _q ∈ O_parts, 1 := by simp
          _ ≤ ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card :=
            Finset.sum_le_sum fun q hq ↦ Nat.pos_of_ne_zero (hall_pos q hq)
      omega
    obtain ⟨hq₁_part, hm₁⟩ := Finset.mem_filter.1 hq₁_mem
    obtain ⟨q₂, hq₂⟩ := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem hq₁_mem]; omega : 0 < (O_parts.erase q₁).card)
    obtain ⟨hq₂_ne, hq₂_mem⟩ := Finset.mem_erase.1 hq₂
    obtain ⟨hq₂_part, hm₂⟩ := Finset.mem_filter.1 hq₂_mem
    obtain ⟨x₂, hx₂⟩ := θ.part.nonempty_of_mem_parts hq₂_part
    have hcut₁_ne : (θ.cutSet q₁).Nonempty := ⟨x₂, by
      rw [θ.cutSet_outputs hm₁]
      exact Finset.mem_biUnion.2
        ⟨q₂, Finset.mem_erase.2 ⟨hq₂_ne, hq₂_part⟩, by rw [hm₂]; exact hx₂⟩⟩
    have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged hN hq₁_part hm₁ hcut₁_ne hq₁_undam
    have hJ_eq2 : (inputsOnlyDamaged θ).card = 2 := by omega
    have hO_sum0 : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 := by omega
    have hq₂_undam : (q₂ ∩ damagedSet N θ).card = 0 :=
      Nat.eq_zero_of_le_zero (hO_sum0 ▸
        Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card)
          (fun _ _ ↦ Nat.zero_le _) hq₂_mem)
    exact not_two_outputs_undamaged_of_card_inputsOnlyDamaged_eq_two hN
      hq₁_part hq₂_part hq₂_ne.symm hm₁ hm₂ hq₁_undam hq₂_undam hJ_eq2

/-! ### 3. Damage-One (`lem:d1`) and Damage-Two (`lem:d2`) Floors -/

/-- Lemma `lem:d1`: any partition of the full cycle damaging exactly `1` unit has cut count
`N - 1`. -/
theorem sysCutCount_eq_of_damagedCount_one {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (θ : InformationTheory.SystemPartition
      (Finset.univ : Finset (Finset.univ : Finset (ZMod N))))
    (hd : damagedCount N Finset.univ θ = 1) :
    θ.cutCount = N - 1 := by
  classical
  obtain ⟨hsum_parts, hdam_split, hI_le⟩ := partition_mode_split θ rfl rfl
  set I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  set O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  have hO_lt_two : O_parts.card < 2 :=
    card_outputs_lt_two_of_damagedCount_le_two hN (by omega)
  have hO1 : O_parts.card = 1 := by have := θ.two_le_parts; omega
  have hI1 : I_parts.card = 1 := by have := θ.two_le_parts; omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.1 hO1
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hI1
  obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 (hr_eq ▸ Finset.mem_singleton_self r)
  obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 (hq_eq ▸ Finset.mem_singleton_self q)
  have hsumI : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card = (r ∩ damagedSet N θ).card := by
    rw [hr_eq, Finset.sum_singleton]
  have hsumO : ∑ p ∈ O_parts, (p ∩ damagedSet N θ).card = (q ∩ damagedSet N θ).card := by
    rw [hq_eq, Finset.sum_singleton]
  have hr_dam1 : (r ∩ damagedSet N θ).card = 1 := by omega
  have hq_undam : (q ∩ damagedSet N θ).card = 0 := by omega
  have hr_card1 := card_eq_one_of_blockDamaged_eq_one hN hr_part
    (cutSet_eq_sdiff_of_mode_ne_outputs θ hmr) hr_dam1
  have hmr_inputs : θ.mode r = .inputs := by
    cases hmr' : θ.mode r
    · rfl
    · exact (hmr hmr').elim
    · exfalso
      obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hr_part
      have hr_ne_q : r ≠ q := fun h ↦ by rw [h, hmq] at hmr'; cases hmr'
      have hcut_ne : (θ.cutSet q).Nonempty := ⟨x, by
        rw [θ.cutSet_outputs hmq]
        exact Finset.mem_biUnion.2
          ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr_part⟩, by rw [hmr']; exact hx⟩⟩
      have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged hN hq_part hmq hcut_ne hq_undam
      have hJ0 : inputsOnlyDamaged θ = ∅ := by
        dsimp [inputsOnlyDamaged]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.1 hz
        obtain ⟨hs_part, hms⟩ := Finset.mem_filter.1 hs
        have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
        rw [hr_eq, Finset.mem_singleton] at hs_mem
        subst hs_mem; rw [hmr'] at hms; cases hms
      rw [hJ0, Finset.card_empty] at h2J
      omega
  have hq_cut_empty : θ.cutSet q = ∅ := cutSet_outputs_eq_empty hmq fun s hs_part hs_ne ↦ by
    by_cases hso : θ.mode s = .outputs
    · exact (hs_ne (Finset.mem_singleton.1 (hq_eq ▸ Finset.mem_filter.2 ⟨hs_part, hso⟩))).elim
    · have hs_mem' : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
      rw [hr_eq, Finset.mem_singleton] at hs_mem'; exact hs_mem' ▸ hmr_inputs
  rw [InformationTheory.SystemPartition.cutCount_def, ← Finset.sum_filter_add_sum_filter_not
    θ.part.parts (fun p ↦ θ.mode p = .outputs)]
  change (∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
      (∑ p ∈ I_parts, p.card * (θ.cutSet p).card) = N - 1
  rw [hq_eq, hr_eq, Finset.sum_singleton, Finset.sum_singleton, hq_cut_empty, Finset.card_empty,
    mul_zero, zero_add, card_cutSet_of_mode_ne_outputs θ hmr, hr_card1, one_mul]

/-- Lemma `lem:d2`: any partition of the full cycle damaging exactly `2` units satisfies either
`θ.cutCount = 2 * (N - 1)` or `4 * θ.cutCount ≤ N ^ 2`. -/
theorem sysCutCount_of_damagedCount_two {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (θ : InformationTheory.SystemPartition
      (Finset.univ : Finset (Finset.univ : Finset (ZMod N))))
    (hd : damagedCount N Finset.univ θ = 2) :
    θ.cutCount = 2 * (N - 1) ∨ 4 * θ.cutCount ≤ N ^ 2 := by
  classical
  obtain ⟨hsum_parts, hdam_split, hI_le⟩ := partition_mode_split θ rfl rfl
  set I_parts := θ.part.parts.filter fun p ↦ θ.mode p ≠ .outputs
  set O_parts := θ.part.parts.filter fun p ↦ θ.mode p = .outputs
  have hO_lt_two : O_parts.card < 2 :=
    card_outputs_lt_two_of_damagedCount_le_two hN (by omega)
  by_cases hI2 : I_parts.card = 2
  · obtain ⟨r₁, r₂, hne12, hI_eq⟩ := Finset.card_eq_two.1 hI2
    obtain ⟨hr₁_part, hm₁⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₁ ∈ I_parts)
    obtain ⟨hr₂_part, hm₂⟩ := Finset.mem_filter.1 (by rw [hI_eq]; simp : r₂ ∈ I_parts)
    have hsumI' : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card =
        (r₁ ∩ damagedSet N θ).card + (r₂ ∩ damagedSet N θ).card := by
      rw [hI_eq, Finset.sum_pair hne12]
    have hd₁ := one_le_blockDamaged_of_cutSet_eq_sdiff θ hr₁_part
      (cutSet_eq_sdiff_of_mode_ne_outputs θ hm₁)
    have hd₂ := one_le_blockDamaged_of_cutSet_eq_sdiff θ hr₂_part
      (cutSet_eq_sdiff_of_mode_ne_outputs θ hm₂)
    have hr₁_c1 := card_eq_one_of_blockDamaged_eq_one hN hr₁_part
      (cutSet_eq_sdiff_of_mode_ne_outputs θ hm₁) (by omega)
    have hr₂_c1 := card_eq_one_of_blockDamaged_eq_one hN hr₂_part
      (cutSet_eq_sdiff_of_mode_ne_outputs θ hm₂) (by omega)
    have hO_sum0 : ∑ q ∈ O_parts, (q ∩ damagedSet N θ).card = 0 := by omega
    have hO_cut0 : ∀ q ∈ O_parts, θ.cutSet q = ∅ := by
      intro q hq
      obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 hq
      have hq_undam : (q ∩ damagedSet N θ).card = 0 :=
        Nat.eq_zero_of_le_zero (hO_sum0 ▸
          Finset.single_le_sum (f := fun s ↦ (s ∩ damagedSet N θ).card)
            (fun _ _ ↦ Nat.zero_le _) hq)
      by_contra hne_cut
      have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged hN hq_part hmq
        (Finset.nonempty_iff_ne_empty.2 hne_cut) hq_undam
      have hm_in₁ : θ.mode r₁ = .inputs := by
        by_contra hnot
        have hsub : inputsOnlyDamaged θ ⊆ r₂ ∩ damagedSet N θ := by
          dsimp [inputsOnlyDamaged]; intro z hz
          obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.1 hz
          obtain ⟨hs_part, hms⟩ := Finset.mem_filter.1 hs
          have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
          rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with rfl | rfl
          · exact (hnot hms).elim
          · exact hzs
        have hle := Finset.card_le_card hsub; omega
      have hm_in₂ : θ.mode r₂ = .inputs := by
        by_contra hnot
        have hsub : inputsOnlyDamaged θ ⊆ r₁ ∩ damagedSet N θ := by
          dsimp [inputsOnlyDamaged]; intro z hz
          obtain ⟨s, hs, hzs⟩ := Finset.mem_biUnion.1 hz
          obtain ⟨hs_part, hms⟩ := Finset.mem_filter.1 hs
          have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
          rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem
          rcases hs_mem with rfl | rfl
          · exact hzs
          · exact (hnot hms).elim
        have hle := Finset.card_le_card hsub; omega
      apply hne_cut
      refine cutSet_outputs_eq_empty hmq fun s hs_part hs_ne ↦ ?_
      by_cases hso : θ.mode s = .outputs
      · exact (hs_ne (Finset.card_le_one.1 (by omega : O_parts.card ≤ 1)
          s (Finset.mem_filter.2 ⟨hs_part, hso⟩) q hq)).elim
      · have hs_mem' : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
        rw [hI_eq, Finset.mem_insert, Finset.mem_singleton] at hs_mem'
        rcases hs_mem' with rfl | rfl
        · exact hm_in₁
        · exact hm_in₂
    left
    rw [InformationTheory.SystemPartition.cutCount_def, ← Finset.sum_filter_add_sum_filter_not
      θ.part.parts (fun p ↦ θ.mode p = .outputs)]
    change (∑ q ∈ O_parts, q.card * (θ.cutSet q).card) +
        (∑ p ∈ I_parts, p.card * (θ.cutSet p).card) = 2 * (N - 1)
    have hO_zero : ∑ q ∈ O_parts, q.card * (θ.cutSet q).card = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by rw [hO_cut0 q hq, Finset.card_empty, mul_zero]
    rw [hO_zero, zero_add, hI_eq, Finset.sum_pair hne12,
      card_cutSet_of_mode_ne_outputs θ hm₁, card_cutSet_of_mode_ne_outputs θ hm₂,
      hr₁_c1, hr₂_c1]
    omega
  · have hI1 : I_parts.card = 1 := by have := θ.two_le_parts; omega
    have hO1 : O_parts.card = 1 := by have := θ.two_le_parts; omega
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.1 hI1
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.1 hO1
    obtain ⟨hr_part, hmr⟩ := Finset.mem_filter.1 (hr_eq ▸ Finset.mem_singleton_self r)
    obtain ⟨hq_part, hmq⟩ := Finset.mem_filter.1 (hq_eq ▸ Finset.mem_singleton_self q)
    have hsum_all := θ.part.sum_card_parts
    rw [← Finset.sum_filter_add_sum_filter_not θ.part.parts (fun p ↦ θ.mode p = .outputs)]
      at hsum_all
    change (∑ p ∈ O_parts, p.card) + (∑ p ∈ I_parts, p.card) =
        (Finset.univ : Finset (Finset.univ : Finset (ZMod N))).card at hsum_all
    rw [hq_eq, hr_eq, Finset.sum_singleton, Finset.sum_singleton, card_univ_fullCycle] at hsum_all
    cases hmr' : θ.mode r
    · right
      have hq_cut0 : θ.cutSet q = ∅ := cutSet_outputs_eq_empty hmq fun s hs_part hs_ne ↦ by
        by_cases hso : θ.mode s = .outputs
        · exact (hs_ne (Finset.mem_singleton.1 (hq_eq ▸ Finset.mem_filter.2 ⟨hs_part, hso⟩))).elim
        · have hs_mem' : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
          rw [hr_eq, Finset.mem_singleton] at hs_mem'; exact hs_mem' ▸ hmr'
      rw [InformationTheory.SystemPartition.cutCount_def, ← Finset.sum_filter_add_sum_filter_not
        θ.part.parts (fun p ↦ θ.mode p = .outputs)]
      change 4 * ((∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
          (∑ p ∈ I_parts, p.card * (θ.cutSet p).card)) ≤ N ^ 2
      rw [hq_eq, hr_eq, Finset.sum_singleton, Finset.sum_singleton, hq_cut0, Finset.card_empty,
        mul_zero, zero_add, card_cutSet_of_mode_ne_outputs θ hmr]
      have hq_eq_sub : N - r.card = q.card := by omega
      rw [hq_eq_sub]
      have hsum_z : (q.card : ℤ) + (r.card : ℤ) = (N : ℤ) := by exact_mod_cast hsum_all
      zify
      nlinarith [sq_nonneg ((r.card : ℤ) - (q.card : ℤ))]
    · exact (hmr hmr').elim
    · left
      obtain ⟨x, hx⟩ := θ.part.nonempty_of_mem_parts hr_part
      have hr_ne_q : r ≠ q := fun h ↦ by rw [h, hmq] at hmr'; cases hmr'
      have hcut_ne : (θ.cutSet q).Nonempty := ⟨x, by
        rw [θ.cutSet_outputs hmq]
        exact Finset.mem_biUnion.2
          ⟨r, Finset.mem_erase.2 ⟨hr_ne_q, hr_part⟩, by rw [hmr']; exact hx⟩⟩
      have hq_dam1 : 1 ≤ (q ∩ damagedSet N θ).card := by
        by_contra h0
        have h2J := two_le_inputsOnlyDamaged_of_outputs_undamaged hN hq_part hmq hcut_ne (by omega)
        have hJ0 : inputsOnlyDamaged θ = ∅ := by
          dsimp [inputsOnlyDamaged]; rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz; obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.1 hz
          obtain ⟨hs_part, hms⟩ := Finset.mem_filter.1 hs
          have hs_mem : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, by rw [hms]; decide⟩
          rw [hr_eq, Finset.mem_singleton] at hs_mem; subst hs_mem
          rw [hmr'] at hms; cases hms
        rw [hJ0, Finset.card_empty] at h2J; omega
      have hsumI : ∑ p ∈ I_parts, (p ∩ damagedSet N θ).card = (r ∩ damagedSet N θ).card := by
        rw [hr_eq, Finset.sum_singleton]
      have hsumO : ∑ p ∈ O_parts, (p ∩ damagedSet N θ).card = (q ∩ damagedSet N θ).card := by
        rw [hq_eq, Finset.sum_singleton]
      have hr_ge1 := one_le_blockDamaged_of_cutSet_eq_sdiff θ hr_part
        (cutSet_eq_sdiff_of_mode_ne_outputs θ hmr)
      have hr_c1 := card_eq_one_of_blockDamaged_eq_one hN hr_part
        (cutSet_eq_sdiff_of_mode_ne_outputs θ hmr) (by omega)
      have hcut_q_le : (θ.cutSet q).card ≤ 1 := by
        have hsub : θ.cutSet q ⊆ r := by
          intro z hz; rw [θ.cutSet_outputs hmq] at hz
          obtain ⟨s, hs, hs_mem⟩ := Finset.mem_biUnion.1 hz
          obtain ⟨hs_ne, hs_part⟩ := Finset.mem_erase.1 hs
          by_cases hso : θ.mode s = .outputs
          · have hs_mem' : s ∈ O_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
            rw [hq_eq, Finset.mem_singleton] at hs_mem'; exact (hs_ne hs_mem').elim
          · have hs_mem' : s ∈ I_parts := Finset.mem_filter.2 ⟨hs_part, hso⟩
            rw [hr_eq, Finset.mem_singleton] at hs_mem'; subst hs_mem'
            rw [hmr'] at hs_mem; exact hs_mem
        exact hr_c1 ▸ Finset.card_le_card hsub
      have hcut_q1 : (θ.cutSet q).card = 1 := by
        have := Finset.card_pos.2 hcut_ne; omega
      rw [InformationTheory.SystemPartition.cutCount_def, ← Finset.sum_filter_add_sum_filter_not
        θ.part.parts (fun p ↦ θ.mode p = .outputs)]
      change (∑ p ∈ O_parts, p.card * (θ.cutSet p).card) +
          (∑ p ∈ I_parts, p.card * (θ.cutSet p).card) = 2 * (N - 1)
      rw [hq_eq, hr_eq, Finset.sum_singleton, Finset.sum_singleton, hcut_q1, mul_one,
        card_cutSet_of_mode_ne_outputs θ hmr, hr_c1, one_mul]
      omega

end Papers.arxiv_2610_02219
