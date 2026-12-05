module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kai Liang, "Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values",
arXiv:2608.17654 (revised August 2026 preprint), https://arxiv.org/abs/2608.17654.
Original paper copyright (c) 2026 Kai Liang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.SubtractionGame.Periodicity
public import Papers.arxiv_2608_17654.Defs

/-!
# Main Level-Set Classification, Outcome Periodicity, and Indicator Periodicity Equivalence

This module proves the complete Sprague–Grundy level-set classification, exact outcome-sequence
periodicity, and Sprague–Grundy eventual-periodicity equivalence for the family of subtraction sets
$S = \{1, 4, 5, 10\} \cup S^{>10}$ with $S^{>10} \subseteq (3\mathbb{N} + 1)^{>10}$ from Kai Liang,
*Infinite Subtraction Games with Periodic Outcomes and Aperiodic SG Values* (`arXiv:2608.17654`,
revised August 2026 preprint).

1. **Upper-tail modulo-`3` residue map (`specialTargetResidue`)**:
   maps $0 \mapsto 2$, $1 \mapsto 0$, and $g \ge 2 \mapsto 1$, with
   `mod_three_eq_specialTargetResidue` establishing $u \bmod 3 = \mathrm{specialTargetResidue}(g)$
   for all $u \in \mathcal{H}_g^{>10}$ ($g < 4$), alongside `not_modEq_self_specialTargetResidue`
   recording $g \not\equiv \mathrm{specialTargetResidue}(g) \pmod 3$ for every $g < 4$.
2. **Main level-set proposition (`sgLevelSet_specialSubSet`)**:
   proves by strong induction on heap size $u$ that `subtractionSG (specialSubSet Sgt) u = g`
   whenever `u ∈ targetLevelSet Sgt g`, deduces `sgLevelSet (specialSubSet Sgt) g =
   targetLevelSet Sgt g` for all `g : ℕ` together with explicit level-set formulas at
   `g = 0, 1, 2, 3, 4` and `g ≥ 5`, closed-form piecewise formulas above `10`
   (`subtractionSG_specialSubSet_of_ten_lt`, `subtractionSG_specialSubSet_of_ten_lt_natSetAdd`),
   and the uniform upper bound `subtractionSG_specialSubSet_le_four`.
3. **Exact outcome periodicity (`period = 3`, `preperiod = 6`)**:
   for every `Sgt ⊆ modOneGtTen`, proves `subtractionOutcome (specialSubSet Sgt) u = .P ↔
   u % 3 = 2` for all `u ≥ 6`, `IsEventuallyPeriodicFrom (subtractionOutcome (specialSubSet Sgt))
   6 3`, minimal eventual period `3`, and minimal eventual preperiod `6`.
4. **Boolean indicator sequence (`setIndicatorBool`) and Sprague–Grundy periodicity equivalence**:
   proves that `subtractionSG (specialSubSet Sgt)` is eventually periodic if and only if
   `setIndicatorBool Sgt` (equivalently `setIndicatorBool (specialSubSet Sgt)`) is eventually
   periodic, and establishes the exact period identity
   `minimalEventualPeriod (subtractionSG (specialSubSet Sgt)) =
   Nat.lcm 3 (minimalEventualPeriod (setIndicatorBool Sgt))`.

## Main declarations

- `Papers.arxiv_2608_17654.specialTargetResidue`,
  `Papers.arxiv_2608_17654.mod_three_eq_specialTargetResidue`,
  `Papers.arxiv_2608_17654.not_modEq_self_specialTargetResidue`
- `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_eq_of_mem_targetLevelSet`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_zero`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_one`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_two`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_three`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_four`,
  `Papers.arxiv_2608_17654.sgLevelSet_specialSubSet_of_five_le`,
  `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_of_ten_lt`,
  `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_of_ten_lt_natSetAdd`,
  `Papers.arxiv_2608_17654.subtractionSG_specialSubSet_le_four`
- `Papers.arxiv_2608_17654.subtractionOutcome_specialSubSet_eq_P_iff_of_six_le`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_subtractionOutcome_specialSubSet`,
  `Papers.arxiv_2608_17654.minimalEventualPeriod_subtractionOutcome_specialSubSet`,
  `Papers.arxiv_2608_17654.minimalEventualPreperiod_subtractionOutcome_specialSubSet`
- `Papers.arxiv_2608_17654.setIndicatorBool`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_setIndicatorBool_specialSubSet_iff`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff`,
  `Papers.arxiv_2608_17654.isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff'`,
  `Papers.arxiv_2608_17654.minimalEventualPeriod_subtractionSG_specialSubSet`

## Source correspondence

- Section 4, Proposition `\label{main_prop}` and proof (`main_preprint.tex` lines 220–317):
  `specialTargetResidue`, `mod_three_eq_specialTargetResidue`,
  `not_modEq_self_specialTargetResidue`, `subtractionSG_specialSubSet_eq_of_mem_targetLevelSet`,
  `sgLevelSet_specialSubSet`, `subtractionSG_specialSubSet_of_ten_lt`,
  `subtractionSG_specialSubSet_le_four`.
- Section 4, Corollary proof outcome-periodicity and indicator-sequence steps (`main_preprint.tex`
  lines 325–337):
  `subtractionOutcome_specialSubSet_eq_P_iff_of_six_le`,
  `isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet`,
  `minimalEventualPeriod_subtractionOutcome_specialSubSet`,
  `minimalEventualPreperiod_subtractionOutcome_specialSubSet`, `setIndicatorBool`,
  `isEventuallyPeriodicSeq_setIndicatorBool_specialSubSet_iff`,
  `isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff`,
  `minimalEventualPeriod_subtractionSG_specialSubSet`.

## Formalization Notes

- In the proof of Proposition `\label{main_prop}` (`main_preprint.tex` line 283, `arXiv:2608.17654`,
  revised August 2026 preprint), the display describing the common residue modulo `3` of elements
  of $\mathcal{H}_g^{>10}$ for $g < 4$ writes $g \equiv m \pmod 3$ as a typographical substitution
  for $u \equiv m \pmod 3$ ($u \in \mathcal{H}_g^{>10}$). Theorem
  `not_modEq_self_specialTargetResidue` verifies $g \not\equiv m \pmod 3$ for every $g < 4$, and
  `mod_three_eq_specialTargetResidue` proves the intended congruence
  `u % 3 = specialTargetResidue g` for all `u ∈ targetLevelSetGtTen Sgt g`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17654

open Combinatorics

/-! ### 1. Upper-tail modulo-`3` residue map and line-283 formalization note -/

section TargetResidue

/-- Common modulo-`3` residue of all positions in `targetLevelSetGtTen Sgt g` for `g < 4`: sends
`0 ↦ 2`, `1 ↦ 0`, and every `g ≥ 2` to `1`. -/
def specialTargetResidue : ℕ → ℕ
  | 0 => 2
  | 1 => 0
  | _ => 1

/-- Definitional unfolding of `specialTargetResidue`. -/
theorem specialTargetResidue_def (g : ℕ) :
    specialTargetResidue g =
      match g with
      | 0 => 2
      | 1 => 0
      | _ => 1 := rfl

@[simp, grind =]
theorem specialTargetResidue_zero : specialTargetResidue 0 = 2 := rfl

@[simp, grind =]
theorem specialTargetResidue_one : specialTargetResidue 1 = 0 := rfl

@[simp, grind =]
theorem specialTargetResidue_two : specialTargetResidue 2 = 1 := rfl

@[simp, grind =]
theorem specialTargetResidue_three : specialTargetResidue 3 = 1 := rfl

/-- For `2 ≤ g`, `specialTargetResidue g` equals `1`. -/
theorem specialTargetResidue_of_two_le {g : ℕ} (hg : 2 ≤ g) : specialTargetResidue g = 1 := by
  match g with
  | 0 | 1 => omega
  | _ + 2 => rfl

/-- When `Sgt ⊆ modOneGtTen` and `g < 4`, every position `u ∈ targetLevelSetGtTen Sgt g` has
modulo-`3` residue `specialTargetResidue g`. -/
theorem mod_three_eq_specialTargetResidue {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {g u : ℕ} (hg : g < 4) (hu : u ∈ targetLevelSetGtTen Sgt g) :
    u % 3 = specialTargetResidue g := by
  interval_cases g
  · rw [targetLevelSetGtTen_zero, Set.mem_ofPred_eq] at hu
    exact hu.2
  · rw [targetLevelSetGtTen_one, Set.mem_ofPred_eq] at hu
    exact hu.2
  · rw [targetLevelSetGtTen_two, Set.mem_sdiff, Set.mem_ofPred_eq] at hu
    exact hu.1.2
  · exact (mem_modOneGtTen_iff.mp (targetLevelSetGtTen_three_subset_modOneGtTen hSgt hu)).2

/-- Formal witness for the typographical substitution $g \equiv m$ in place of $u \equiv m$: for
every `g < 4`, `g` is not congruent to `specialTargetResidue g` modulo `3`. -/
theorem not_modEq_self_specialTargetResidue {g : ℕ} (hg : g < 4) :
    ¬ (g ≡ specialTargetResidue g [MOD 3]) := by
  interval_cases g <;> decide

end TargetResidue

/-! ### 2. Main level-set proposition for `specialSubSet Sgt` -/

section MainProposition

private lemma not_mem_targetLevelSet_of_sub_mem {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {g u v : ℕ} (hg : g < 4) (hu : u ∈ targetLevelSetGtTen Sgt g)
    (hv : v ∈ targetLevelSet Sgt g) (hvu : v < u) (hsub : u - v ∈ specialSubSet Sgt) :
    False := by
  have h10 : 10 < u := ten_lt_of_mem_targetLevelSetGtTen hu
  have hu_mod : u % 3 = specialTargetResidue g := mod_three_eq_specialTargetResidue hSgt hg hu
  have hs_ne0 : (u - v) % 3 ≠ 0 := specialSubSet_mod_three_ne_zero hSgt hsub
  have hv_mod_ne : v % 3 ≠ specialTargetResidue g := by
    intro hv_mod
    apply hs_ne0
    omega
  have hv_le : v ≤ 10 := by
    by_contra hv_gt
    push Not at hv_gt
    have hv_gt_mem := (mem_targetLevelSet_iff_of_ten_lt hv_gt).mp hv
    exact hv_mod_ne (mod_three_eq_specialTargetResidue hSgt hg hv_gt_mem)
  have hv_not_gt : v ∉ targetLevelSetGtTen Sgt g := fun h ↦
    Nat.not_lt.mpr hv_le (ten_lt_of_mem_targetLevelSetGtTen h)
  have h5_of_sub_mod_two : (u - v) % 3 = 2 → u - v = 5 := fun hmod2 ↦ by
    rcases specialSubSet_mod_three hSgt hsub with ⟨h5, -⟩ | ⟨-, h1⟩
    · exact h5
    · omega
  interval_cases g
  · rw [targetLevelSet_zero, Set.mem_union, or_iff_left hv_not_gt] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [specialTargetResidue_zero] at hu_mod hv_mod_ne
    have hv0 : v = 0 := by omega
    have hs5 : u - v = 5 := h5_of_sub_mod_two (by omega)
    omega
  · rw [targetLevelSet_one, Set.mem_union, or_iff_left hv_not_gt] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [specialTargetResidue_one] at hu_mod hv_mod_ne
    have hv1 : v = 1 := by omega
    have hs5 : u - v = 5 := h5_of_sub_mod_two (by omega)
    omega
  · rw [targetLevelSet_two, Set.mem_union, or_iff_left hv_not_gt] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [specialTargetResidue_two] at hu_mod hv_mod_ne
    have hv6 : v = 6 := by omega
    subst hv6
    rw [targetLevelSetGtTen_two, Set.mem_sdiff] at hu
    apply hu.2
    rw [mem_natSetAdd_iff]
    refine ⟨u - 6, ?_, by omega⟩
    rw [mem_natSetGe_iff]
    refine ⟨hsub, ?_⟩
    rw [mem_specialSubSet_iff] at hsub
    rcases hsub with h | h | h | h | h
    · omega
    · omega
    · omega
    · omega
    · have hgt := (mem_modOneGtTen_iff.mp (hSgt h)).1
      omega
  · rw [targetLevelSet_three, Set.mem_union, or_iff_left hv_not_gt] at hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    simp only [specialTargetResidue_three] at hu_mod hv_mod_ne
    have hv5 : v = 5 := by omega
    have hs5 : u - v = 5 := h5_of_sub_mod_two (by omega)
    omega

private lemma sub_five_mem_subtractionNext_targetLevelSet_zero {Sgt : Set ℕ} {u : ℕ}
    (h10 : 10 < u) (hmod1 : u % 3 = 1) :
    u - 5 ∈ subtractionNext (specialSubSet Sgt) u ∧ u - 5 ∈ targetLevelSet Sgt 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_subtractionNext_iff]
    refine ⟨by omega, ?_⟩
    have hsub : u - (u - 5) = 5 := by omega
    rw [hsub]
    simp
  · rw [targetLevelSet_zero, targetLevelSetGtTen_zero, Set.mem_union]
    rcases eq_or_ne u 13 with rfl | hne
    · exact Or.inl (by simp)
    · exact Or.inr ⟨by omega, by omega⟩

private lemma sub_one_mem_subtractionNext_of_ten_lt (Sgt : Set ℕ) {u : ℕ} (h10 : 10 < u) :
    u - 1 ∈ subtractionNext (specialSubSet Sgt) u := by
  rw [mem_subtractionNext_iff]
  refine ⟨by omega, ?_⟩
  have hsub : u - (u - 1) = 1 := by omega
  rw [hsub]
  simp

private lemma exists_mem_subtractionNext_targetLevelSet {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {g g' u : ℕ} (hg : g < 4) (hg' : g' < g) (hu : u ∈ targetLevelSetGtTen Sgt g) :
    ∃ v ∈ subtractionNext (specialSubSet Sgt) u, v ∈ targetLevelSet Sgt g' := by
  have h10 : 10 < u := ten_lt_of_mem_targetLevelSetGtTen hu
  have hu_mod : u % 3 = specialTargetResidue g := mod_three_eq_specialTargetResidue hSgt hg hu
  interval_cases g <;> interval_cases g'
  · simp only [specialTargetResidue_one] at hu_mod
    refine ⟨u - 1, sub_one_mem_subtractionNext_of_ten_lt Sgt h10, ?_⟩
    rw [targetLevelSet_zero, targetLevelSetGtTen_zero]
    exact Or.inr ⟨by omega, by omega⟩
  · simp only [specialTargetResidue_two] at hu_mod
    exact ⟨u - 5, sub_five_mem_subtractionNext_targetLevelSet_zero h10 hu_mod⟩
  · simp only [specialTargetResidue_two] at hu_mod
    refine ⟨u - 1, sub_one_mem_subtractionNext_of_ten_lt Sgt h10, ?_⟩
    rw [targetLevelSet_one, targetLevelSetGtTen_one]
    exact Or.inr ⟨by omega, by omega⟩
  · simp only [specialTargetResidue_three] at hu_mod
    exact ⟨u - 5, sub_five_mem_subtractionNext_targetLevelSet_zero h10 hu_mod⟩
  · simp only [specialTargetResidue_three] at hu_mod
    refine ⟨u - 1, sub_one_mem_subtractionNext_of_ten_lt Sgt h10, ?_⟩
    rw [targetLevelSet_one, targetLevelSetGtTen_one]
    exact Or.inr ⟨by omega, by omega⟩
  · rw [targetLevelSetGtTen_three, mem_natSetAdd_iff] at hu
    rcases hu with ⟨s, hs, rfl⟩
    rcases mem_natSetGe_iff.mp hs with ⟨hs_mem, hs10⟩
    refine ⟨6, ?_, ?_⟩
    · rw [mem_subtractionNext_iff]
      refine ⟨by omega, ?_⟩
      simpa only [Nat.add_sub_cancel] using hs_mem
    · rw [targetLevelSet_two]
      exact Or.inl (by simp)

/-- Strong-inductive evaluation of Sprague–Grundy values for `specialSubSet Sgt`: whenever
`Sgt ⊆ modOneGtTen` and `u ∈ targetLevelSet Sgt g`, position `u` has Sprague–Grundy value `g`. -/
theorem subtractionSG_specialSubSet_eq_of_mem_targetLevelSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) {u g : ℕ} (hu : u ∈ targetLevelSet Sgt g) :
    subtractionSG (specialSubSet Sgt) u = g := by
  induction u using Nat.strongRecOn generalizing g with
  | ind u ih =>
    rcases le_or_gt u 10 with hle | hgt
    · exact (subtractionSG_specialSubSet_eq_iff_of_le_ten hSgt hle).mpr hu
    · have hu_gt : u ∈ targetLevelSetGtTen Sgt g :=
        (mem_targetLevelSet_iff_of_ten_lt hgt).mp hu
      have hg4 : g < 4 := by
        by_contra hge
        have hemp := targetLevelSetGtTen_of_four_le (Sgt := Sgt) (Nat.not_lt.mp hge)
        rw [hemp] at hu_gt
        exact hu_gt
      rw [subtractionSG_eq_iff]
      constructor
      · intro v hv hsg_eq
        rcases mem_subtractionNext_iff.mp hv with ⟨hvu, hsub⟩
        obtain ⟨k, hvk⟩ := exists_mem_targetLevelSet Sgt v
        have hkg : k = g := (ih v hvu hvk).symm.trans hsg_eq
        rw [hkg] at hvk
        exact not_mem_targetLevelSet_of_sub_mem hSgt hg4 hu_gt hvk hvu hsub
      · intro g' hg'
        obtain ⟨v, hv_next, hv_mem⟩ :=
          exists_mem_subtractionNext_targetLevelSet hSgt hg4 hg' hu_gt
        exact ⟨v, hv_next, ih v (mem_subtractionNext_iff.mp hv_next).1 hv_mem⟩

/-- **Complete Sprague–Grundy level-set classification for `specialSubSet Sgt`**: for any
`Sgt ⊆ modOneGtTen` and any `g : ℕ`, the Sprague–Grundy level set
`sgLevelSet (specialSubSet Sgt) g` equals `targetLevelSet Sgt g`. -/
theorem sgLevelSet_specialSubSet {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) (g : ℕ) :
    sgLevelSet (specialSubSet Sgt) g = targetLevelSet Sgt g := by
  ext u
  rw [mem_sgLevelSet_iff]
  constructor
  · intro hsg
    obtain ⟨g', hg'⟩ := exists_mem_targetLevelSet Sgt u
    have heq : g' = g :=
      (subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt hg').symm.trans hsg
    exact heq ▸ hg'
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt

/-- Explicit level-set formula for Sprague–Grundy value `0` under `specialSubSet Sgt`. -/
theorem sgLevelSet_specialSubSet_zero {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    sgLevelSet (specialSubSet Sgt) 0 = ({0, 2, 8} : Set ℕ) ∪ {u : ℕ | 10 < u ∧ u % 3 = 2} := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_zero, targetLevelSetGtTen_zero]

/-- Explicit level-set formula for Sprague–Grundy value `1` under `specialSubSet Sgt`. -/
theorem sgLevelSet_specialSubSet_one {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    sgLevelSet (specialSubSet Sgt) 1 = ({1, 3, 9} : Set ℕ) ∪ {u : ℕ | 10 < u ∧ u % 3 = 0} := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_one, targetLevelSetGtTen_one]

/-- Explicit level-set formula for Sprague–Grundy value `2` under `specialSubSet Sgt`. -/
theorem sgLevelSet_specialSubSet_two {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    sgLevelSet (specialSubSet Sgt) 2 =
      ({4, 6} : Set ℕ) ∪
        ({u : ℕ | 10 < u ∧ u % 3 = 1} \ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6) := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_two, targetLevelSetGtTen_two]

/-- Explicit level-set formula for Sprague–Grundy value `3` under `specialSubSet Sgt`. -/
theorem sgLevelSet_specialSubSet_three {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    sgLevelSet (specialSubSet Sgt) 3 =
      ({5, 7} : Set ℕ) ∪ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6 := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_three, targetLevelSetGtTen_three]

/-- Explicit level-set formula for Sprague–Grundy value `4` under `specialSubSet Sgt`: position
`10` is the unique position with Sprague–Grundy value `4`. -/
theorem sgLevelSet_specialSubSet_four {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) :
    sgLevelSet (specialSubSet Sgt) 4 = {10} := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_four]

/-- For every `g ≥ 5`, no position attains Sprague–Grundy value `g` under `specialSubSet Sgt`. -/
theorem sgLevelSet_specialSubSet_of_five_le {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) {g : ℕ}
    (hg : 5 ≤ g) : sgLevelSet (specialSubSet Sgt) g = ∅ := by
  rw [sgLevelSet_specialSubSet hSgt, targetLevelSet_of_five_le hg]

/-- Closed-form piecewise evaluation of `subtractionSG (specialSubSet Sgt) u` for `10 < u` in
terms of `natSetAdd (natSetGe (specialSubSet Sgt) 10) 6`. -/
theorem subtractionSG_specialSubSet_of_ten_lt_natSetAdd {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {u : ℕ} (hu : 10 < u) :
    subtractionSG (specialSubSet Sgt) u =
      if u % 3 = 2 then 0
      else if u % 3 = 0 then 1
      else @ite ℕ (u ∈ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6)
        (Classical.propDecidable _) 3 2 := by
  split_ifs with h2 h0 hmem
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr ⟨hu, h2⟩)
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr ⟨hu, h0⟩)
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr hmem)
  · have h1 : u % 3 = 1 := by omega
    exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr ⟨⟨hu, h1⟩, hmem⟩)

/-- Closed-form piecewise evaluation of `subtractionSG (specialSubSet Sgt) u` for `10 < u`: equals
`0` if `u % 3 = 2`, `1` if `u % 3 = 0`, `3` if `u - 6 ∈ specialSubSet Sgt`, and `2` otherwise. -/
theorem subtractionSG_specialSubSet_of_ten_lt {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {u : ℕ} (hu : 10 < u) :
    subtractionSG (specialSubSet Sgt) u =
      if u % 3 = 2 then 0
      else if u % 3 = 0 then 1
      else @ite ℕ (u - 6 ∈ specialSubSet Sgt) (Classical.propDecidable _) 3 2 := by
  have heq : (10 < u ∧ u % 3 = 1) →
      (u ∈ natSetAdd (natSetGe (specialSubSet Sgt) 10) 6 ↔ u - 6 ∈ specialSubSet Sgt) := by
    rintro ⟨_, h1⟩
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Nat.add_sub_cancel s 6 ▸ (mem_natSetGe_iff.mp hs).1
    · intro hsub
      rw [mem_natSetAdd_iff]
      refine ⟨u - 6, mem_natSetGe_iff.mpr ⟨hsub, ?_⟩, by omega⟩
      rw [mem_specialSubSet_iff] at hsub
      rcases hsub with h | h | h | h | h
      · omega
      · omega
      · omega
      · omega
      · have hgt := (mem_modOneGtTen_iff.mp (hSgt h)).1
        omega
  split_ifs with h2 h0 hsub
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr ⟨hu, h2⟩)
  · exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt (Or.inr ⟨hu, h0⟩)
  · have h1 : u % 3 = 1 := by omega
    exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt
      (Or.inr ((heq ⟨hu, h1⟩).mpr hsub))
  · have h1 : u % 3 = 1 := by omega
    exact subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt
      (Or.inr ⟨⟨hu, h1⟩, mt (heq ⟨hu, h1⟩).mp hsub⟩)

/-- Uniform Sprague–Grundy upper bound: for any `Sgt ⊆ modOneGtTen`, every position `u : ℕ` has
`subtractionSG (specialSubSet Sgt) u ≤ 4`. -/
theorem subtractionSG_specialSubSet_le_four {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen) (u : ℕ) :
    subtractionSG (specialSubSet Sgt) u ≤ 4 := by
  obtain ⟨g, hg⟩ := exists_mem_targetLevelSet Sgt u
  have hsg := subtractionSG_specialSubSet_eq_of_mem_targetLevelSet hSgt hg
  by_contra hgt
  have hg5 : 5 ≤ g := by omega
  rw [targetLevelSet_of_five_le hg5] at hg
  exact hg

end MainProposition

/-! ### 3. Exact outcome-sequence periodicity (`period = 3`, `preperiod = 6`) -/

section OutcomePeriodicity

/-- For any `Sgt ⊆ modOneGtTen` and heap size `u ≥ 6`, `u` is a `.P`-position of `specialSubSet Sgt`
if and only if `u % 3 = 2`. -/
theorem subtractionOutcome_specialSubSet_eq_P_iff_of_six_le {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) {u : ℕ} (hu : 6 ≤ u) :
    subtractionOutcome (specialSubSet Sgt) u = .P ↔ u % 3 = 2 := by
  rw [subtractionOutcome_eq_P_iff_subtractionSG_eq_zero, ← mem_sgLevelSet_iff,
    sgLevelSet_specialSubSet_zero hSgt]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  omega

/-- For any `Sgt ⊆ modOneGtTen`, the outcome sequence `subtractionOutcome (specialSubSet Sgt)` is
eventually periodic from preperiod `6` with period `3`. -/
theorem isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.IsEventuallyPeriodicFrom (subtractionOutcome (specialSubSet Sgt)) 6 3 := by
  rw [Function.isEventuallyPeriodicFrom_iff]
  refine ⟨by decide, fun i hi ↦ ?_⟩
  apply ImpartialOutcome.equivBool.injective
  rw [ImpartialOutcome.equivBool_apply, ImpartialOutcome.equivBool_apply]
  congr 1
  refine propext ?_
  rw [subtractionOutcome_specialSubSet_eq_P_iff_of_six_le hSgt (by omega),
    subtractionOutcome_specialSubSet_eq_P_iff_of_six_le hSgt hi]
  omega

/-- For any `Sgt ⊆ modOneGtTen`, the outcome sequence `subtractionOutcome (specialSubSet Sgt)` is
eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionOutcome_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.IsEventuallyPeriodicSeq (subtractionOutcome (specialSubSet Sgt)) :=
  (isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet hSgt).isEventuallyPeriodicSeq

/-- For any `Sgt ⊆ modOneGtTen`, the minimal eventual period of
`subtractionOutcome (specialSubSet Sgt)` is `3`. -/
theorem minimalEventualPeriod_subtractionOutcome_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.minimalEventualPeriod (subtractionOutcome (specialSubSet Sgt)) = 3 := by
  set a := subtractionOutcome (specialSubSet Sgt)
  have h63 : Function.IsEventuallyPeriodicFrom a 6 3 :=
    isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet hSgt
  have ha : Function.IsEventuallyPeriodicSeq a := h63.isEventuallyPeriodicSeq
  have hpos : 0 < Function.minimalEventualPeriod a :=
    Function.minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq ha
  have hdvd : Function.minimalEventualPeriod a ∣ 3 := Function.minimalEventualPeriod_dvd h63
  have hle : Function.minimalEventualPeriod a ≤ 3 := Function.minimalEventualPeriod_le h63
  have hne1 : Function.minimalEventualPeriod a ≠ 1 := by
    intro h1
    obtain ⟨p, hp⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod ha
    rw [h1, Function.isEventuallyPeriodicFrom_iff] at hp
    let m : ℕ := 3 * (p + 2) + 2
    have hmP : a m = .P :=
      (subtractionOutcome_specialSubSet_eq_P_iff_of_six_le hSgt (by omega)).mpr (by omega)
    have hm1P : a (m + 1) = .P := (hp.2 m (by omega)).trans hmP
    have hm1_mod : (m + 1) % 3 = 2 :=
      (subtractionOutcome_specialSubSet_eq_P_iff_of_six_le hSgt (by omega)).mp hm1P
    omega
  have hne2 : Function.minimalEventualPeriod a ≠ 2 := fun h2 ↦ by
    rw [h2] at hdvd
    revert hdvd
    decide
  omega

/-- For any `Sgt ⊆ modOneGtTen`, the minimal eventual preperiod of
`subtractionOutcome (specialSubSet Sgt)` is `6` (sharp at `u = 5`, where `subtractionSG = 3` gives
outcome `.N` whereas `u = 8` has outcome `.P`). -/
theorem minimalEventualPreperiod_subtractionOutcome_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.minimalEventualPreperiod (subtractionOutcome (specialSubSet Sgt)) = 6 := by
  set a := subtractionOutcome (specialSubSet Sgt)
  have h63 : Function.IsEventuallyPeriodicFrom a 6 3 :=
    isEventuallyPeriodicFrom_subtractionOutcome_specialSubSet hSgt
  have ha : Function.IsEventuallyPeriodicSeq a := h63.isEventuallyPeriodicSeq
  have hle : Function.minimalEventualPreperiod a ≤ 6 := Function.minimalEventualPreperiod_le h63
  by_contra hne
  have hle5 : Function.minimalEventualPreperiod a ≤ 5 := by omega
  have h0 := Function.isEventuallyPeriodicFrom_minimalEventualPreperiod_minimalEventualPeriod ha
  rw [minimalEventualPeriod_subtractionOutcome_specialSubSet hSgt] at h0
  have h53 : Function.IsEventuallyPeriodicFrom a 5 3 := h0.mono_preperiod hle5
  have heq : a 8 = a 5 := h53.2 5 (le_refl 5)
  have h8 : a 8 = .P :=
    (subtractionOutcome_specialSubSet_eq_P_iff_of_six_le hSgt (by decide)).mpr (by decide)
  have h5_sg : subtractionSG (specialSubSet Sgt) 5 = 3 := by
    rw [subtractionSG_specialSubSet_le_ten hSgt (by decide), subtractionSG_baseFour_five]
  have h5 : a 5 = .N :=
    subtractionOutcome_eq_N_iff_subtractionSG_ne_zero.mpr (by omega)
  rw [h8, h5] at heq
  exact ImpartialOutcome.noConfusion heq

end OutcomePeriodicity

/-! ### 4. Boolean set indicator and Sprague–Grundy periodicity equivalence -/

section IndicatorEquivalence

/-- Classical Boolean indicator sequence of a subset `A : Set ℕ`, taking value `true` on `A` and
`false` on `Aᶜ`. -/
noncomputable def setIndicatorBool (A : Set ℕ) (n : ℕ) : Bool :=
  @ite Bool (n ∈ A) (Classical.propDecidable _) true false

/-- Definitional unfolding of `setIndicatorBool`. -/
theorem setIndicatorBool_def (A : Set ℕ) (n : ℕ) :
    setIndicatorBool A n = @ite Bool (n ∈ A) (Classical.propDecidable _) true false := rfl

@[simp, grind =]
theorem setIndicatorBool_eq_true_iff {A : Set ℕ} {n : ℕ} :
    setIndicatorBool A n = true ↔ n ∈ A := by
  rw [setIndicatorBool_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
theorem setIndicatorBool_eq_false_iff {A : Set ℕ} {n : ℕ} :
    setIndicatorBool A n = false ↔ n ∉ A := by
  rw [setIndicatorBool_def]
  split_ifs with h <;> simp [h]

/-- For `n ∈ A`, `setIndicatorBool A n` evaluates to `true`. -/
theorem setIndicatorBool_of_mem {A : Set ℕ} {n : ℕ} (h : n ∈ A) :
    setIndicatorBool A n = true :=
  setIndicatorBool_eq_true_iff.mpr h

/-- For `n ∉ A`, `setIndicatorBool A n` evaluates to `false`. -/
theorem setIndicatorBool_of_notMem {A : Set ℕ} {n : ℕ} (h : n ∉ A) :
    setIndicatorBool A n = false :=
  setIndicatorBool_eq_false_iff.mpr h

/-- Unbounded-gap non-periodicity criterion phrased directly on `setIndicatorBool A`: if `A` is
infinite and avoids arbitrarily long contiguous intervals, then `setIndicatorBool A` is not
eventually periodic. -/
theorem not_isEventuallyPeriodicSeq_setIndicatorBool_of_unbounded_gaps {A : Set ℕ}
    (hinf : A.Infinite) (hgap : ∀ G : ℕ, ∃ n : ℕ, ∀ j < G, n + j ∉ A) :
    ¬ Function.IsEventuallyPeriodicSeq (setIndicatorBool A) :=
  Function.not_isEventuallyPeriodicSeq_indicator_of_unbounded_gaps hinf hgap

/-- Above `10`, `setIndicatorBool (specialSubSet Sgt) n` agrees with `setIndicatorBool Sgt n`
because `{1, 4, 5, 10}` lies entirely in `[0, 10]`. -/
theorem setIndicatorBool_specialSubSet_eq_of_ten_lt (Sgt : Set ℕ) {n : ℕ} (hn : 10 < n) :
    setIndicatorBool (specialSubSet Sgt) n = setIndicatorBool Sgt n := by
  rw [Bool.eq_iff_iff, setIndicatorBool_eq_true_iff, setIndicatorBool_eq_true_iff,
    mem_specialSubSet_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | hs)
    · omega
    · omega
    · omega
    · omega
    · exact hs
  · exact fun hs ↦ Or.inr (Or.inr (Or.inr (Or.inr hs)))

/-- Eventual periodicity of `setIndicatorBool (specialSubSet Sgt)` is equivalent to eventual
periodicity of `setIndicatorBool Sgt`. -/
theorem isEventuallyPeriodicSeq_setIndicatorBool_specialSubSet_iff {Sgt : Set ℕ} :
    Function.IsEventuallyPeriodicSeq (setIndicatorBool (specialSubSet Sgt)) ↔
      Function.IsEventuallyPeriodicSeq (setIndicatorBool Sgt) := by
  simp only [Function.isEventuallyPeriodicSeq_iff_exists_from]
  constructor
  · rintro ⟨p, t, hp⟩
    rw [Function.isEventuallyPeriodicFrom_iff] at hp
    refine ⟨max p 11, t, Function.isEventuallyPeriodicFrom_iff.mpr ⟨hp.1, fun i hi ↦ ?_⟩⟩
    rw [← setIndicatorBool_specialSubSet_eq_of_ten_lt Sgt (by omega),
      ← setIndicatorBool_specialSubSet_eq_of_ten_lt Sgt (by omega)]
    exact hp.2 i (le_of_max_le_left hi)
  · rintro ⟨p, t, hp⟩
    rw [Function.isEventuallyPeriodicFrom_iff] at hp
    refine ⟨max p 11, t, Function.isEventuallyPeriodicFrom_iff.mpr ⟨hp.1, fun i hi ↦ ?_⟩⟩
    rw [setIndicatorBool_specialSubSet_eq_of_ten_lt Sgt (by omega),
      setIndicatorBool_specialSubSet_eq_of_ten_lt Sgt (by omega)]
    exact hp.2 i (le_of_max_le_left hi)

/-- For `Sgt ⊆ modOneGtTen` and `u ≥ 17`, `subtractionSG (specialSubSet Sgt) u` is determined by
`u % 3` and `setIndicatorBool Sgt (u - 6)`. -/
theorem subtractionSG_specialSubSet_of_seventeen_le {Sgt : Set ℕ} (hSgt : Sgt ⊆ modOneGtTen)
    {u : ℕ} (hu : 17 ≤ u) :
    subtractionSG (specialSubSet Sgt) u =
      if u % 3 = 2 then 0
      else if u % 3 = 0 then 1
      else if setIndicatorBool Sgt (u - 6) then 3 else 2 := by
  have heq : (u - 6 ∈ specialSubSet Sgt) ↔ setIndicatorBool Sgt (u - 6) = true := by
    rw [← setIndicatorBool_specialSubSet_eq_of_ten_lt Sgt (by omega), setIndicatorBool_eq_true_iff]
  split_ifs with h2 h0 hind
  · rw [subtractionSG_specialSubSet_of_ten_lt hSgt (by omega)]
    simp only [h2, ↓reduceIte]
  · rw [subtractionSG_specialSubSet_of_ten_lt hSgt (by omega)]
    simp [h0]
  · rw [subtractionSG_specialSubSet_of_ten_lt hSgt (by omega)]
    have hsub : u - 6 ∈ specialSubSet Sgt := heq.mpr hind
    simp only [h2, h0, hsub, ↓reduceIte]
  · rw [subtractionSG_specialSubSet_of_ten_lt hSgt (by omega)]
    have hsub : u - 6 ∉ specialSubSet Sgt := mt heq.mp hind
    simp only [h2, h0, hsub, ↓reduceIte]

/-- Every eventual period `t` of `subtractionSG (specialSubSet Sgt)` is a multiple of `3` when
`Sgt ⊆ modOneGtTen`. -/
theorem three_dvd_of_isEventuallyPeriodicFrom_subtractionSG_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) {p t : ℕ}
    (hper : Function.IsEventuallyPeriodicFrom (subtractionSG (specialSubSet Sgt)) p t) :
    3 ∣ t := by
  rw [Function.isEventuallyPeriodicFrom_iff] at hper
  let m : ℕ := 3 * (p + 4) + 2
  have hm0 : subtractionSG (specialSubSet Sgt) m = 0 := by
    rw [subtractionSG_specialSubSet_of_ten_lt hSgt (by omega)]
    have hm_mod : m % 3 = 2 := by omega
    simp only [hm_mod, ↓reduceIte]
  have hmt0 : subtractionSG (specialSubSet Sgt) (m + t) = 0 :=
    (hper.2 m (by omega)).trans hm0
  have hmt_mem : m + t ∈ sgLevelSet (specialSubSet Sgt) 0 := mem_sgLevelSet_iff.mpr hmt0
  rw [sgLevelSet_specialSubSet_zero hSgt] at hmt_mem
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmt_mem
  omega

/-- Any eventual period `t` of `subtractionSG (specialSubSet Sgt)` from preperiod `p` is also an
eventual period of `setIndicatorBool Sgt` from preperiod `max p 11`. -/
theorem isEventuallyPeriodicFrom_setIndicatorBool_of_subtractionSG_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) {p t : ℕ}
    (hper : Function.IsEventuallyPeriodicFrom (subtractionSG (specialSubSet Sgt)) p t) :
    Function.IsEventuallyPeriodicFrom (setIndicatorBool Sgt) (max p 11) t := by
  have hdvd : 3 ∣ t := three_dvd_of_isEventuallyPeriodicFrom_subtractionSG_specialSubSet hSgt hper
  rw [Function.isEventuallyPeriodicFrom_iff] at hper ⊢
  refine ⟨hper.1, fun i hi ↦ ?_⟩
  by_cases hmod : i % 3 = 1
  · have hmod_t : (i + t) % 3 = 1 := by omega
    have hsg_i : subtractionSG (specialSubSet Sgt) (i + 6) =
        if setIndicatorBool Sgt i then 3 else 2 := by
      rw [subtractionSG_specialSubSet_of_seventeen_le hSgt (by omega)]
      have hne2 : (i + 6) % 3 ≠ 2 := by omega
      have hne0 : (i + 6) % 3 ≠ 0 := by omega
      simp only [hne2, hne0, ↓reduceIte, Nat.add_sub_cancel]
    have hsg_it : subtractionSG (specialSubSet Sgt) (i + t + 6) =
        if setIndicatorBool Sgt (i + t) then 3 else 2 := by
      rw [subtractionSG_specialSubSet_of_seventeen_le hSgt (by omega)]
      have hne2 : (i + t + 6) % 3 ≠ 2 := by omega
      have hne0 : (i + t + 6) % 3 ≠ 0 := by omega
      simp only [hne2, hne0, ↓reduceIte, Nat.add_sub_cancel]
    have heq_sg : subtractionSG (specialSubSet Sgt) (i + t + 6) =
        subtractionSG (specialSubSet Sgt) (i + 6) := by
      have hidx : i + t + 6 = i + 6 + t := by omega
      rw [hidx]
      exact hper.2 (i + 6) (by omega)
    rw [hsg_it, hsg_i] at heq_sg
    cases hb₁ : setIndicatorBool Sgt (i + t) <;> cases hb₂ : setIndicatorBool Sgt i
    · rfl
    · rw [hb₁, hb₂] at heq_sg; nomatch heq_sg
    · rw [hb₁, hb₂] at heq_sg; nomatch heq_sg
    · rfl
  · have hnot_i : i ∉ Sgt := fun hmem ↦ hmod (mem_modOneGtTen_iff.mp (hSgt hmem)).2
    have hnot_it : i + t ∉ Sgt := fun hmem ↦ by
      have hit_mod := (mem_modOneGtTen_iff.mp (hSgt hmem)).2
      omega
    rw [setIndicatorBool_of_notMem hnot_it, setIndicatorBool_of_notMem hnot_i]

/-- Conversely, any eventual period `t` of `setIndicatorBool Sgt` that is divisible by `3` is an
eventual period of `subtractionSG (specialSubSet Sgt)` from preperiod `max (p + 6) 17`. -/
theorem isEventuallyPeriodicFrom_subtractionSG_specialSubSet_of_dvd {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) {p t : ℕ}
    (hper : Function.IsEventuallyPeriodicFrom (setIndicatorBool Sgt) p t) (hdvd : 3 ∣ t) :
    Function.IsEventuallyPeriodicFrom (subtractionSG (specialSubSet Sgt)) (max (p + 6) 17) t := by
  rw [Function.isEventuallyPeriodicFrom_iff] at hper ⊢
  refine ⟨hper.1, fun u hu ↦ ?_⟩
  rw [subtractionSG_specialSubSet_of_seventeen_le hSgt (by omega),
    subtractionSG_specialSubSet_of_seventeen_le hSgt (by omega)]
  have hmod2 : ((u + t) % 3 = 2) ↔ (u % 3 = 2) := by omega
  have hmod0 : ((u + t) % 3 = 0) ↔ (u % 3 = 0) := by omega
  have hind : setIndicatorBool Sgt (u + t - 6) = setIndicatorBool Sgt (u - 6) := by
    have hidx : u + t - 6 = u - 6 + t := by omega
    rw [hidx]
    exact hper.2 (u - 6) (by omega)
  simp only [hmod2, hmod0, hind]

/-- **Sprague–Grundy eventual periodicity criterion (`Sgt` form)**: for `Sgt ⊆ modOneGtTen`, the
Sprague–Grundy sequence `subtractionSG (specialSubSet Sgt)` is eventually periodic if and only if
the Boolean indicator sequence `setIndicatorBool Sgt` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.IsEventuallyPeriodicSeq (subtractionSG (specialSubSet Sgt)) ↔
      Function.IsEventuallyPeriodicSeq (setIndicatorBool Sgt) := by
  constructor
  · intro hsg
    obtain ⟨p, t, hper⟩ := Function.isEventuallyPeriodicSeq_iff_exists_from.mp hsg
    exact (isEventuallyPeriodicFrom_setIndicatorBool_of_subtractionSG_specialSubSet
      hSgt hper).isEventuallyPeriodicSeq
  · intro hind
    obtain ⟨p, t, hper⟩ := Function.isEventuallyPeriodicSeq_iff_exists_from.mp hind
    have hper3 : Function.IsEventuallyPeriodicFrom (setIndicatorBool Sgt) p (3 * t) :=
      hper.mul_period (by decide)
    exact (isEventuallyPeriodicFrom_subtractionSG_specialSubSet_of_dvd hSgt hper3
      (Nat.dvd_mul_right 3 t)).isEventuallyPeriodicSeq

/-- **Sprague–Grundy eventual periodicity criterion (`specialSubSet Sgt` form)**: for
`Sgt ⊆ modOneGtTen`, `subtractionSG (specialSubSet Sgt)` is eventually periodic if and only if
`setIndicatorBool (specialSubSet Sgt)` is eventually periodic. -/
theorem isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff' {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.IsEventuallyPeriodicSeq (subtractionSG (specialSubSet Sgt)) ↔
      Function.IsEventuallyPeriodicSeq (setIndicatorBool (specialSubSet Sgt)) :=
  (isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff hSgt).trans
    isEventuallyPeriodicSeq_setIndicatorBool_specialSubSet_iff.symm

/-- Exact minimal eventual period identity: for every `Sgt ⊆ modOneGtTen`, the minimal eventual
period of `subtractionSG (specialSubSet Sgt)` equals
`Nat.lcm 3 (Function.minimalEventualPeriod (setIndicatorBool Sgt))` (including `0 = 0` in the
aperiodic case). -/
theorem minimalEventualPeriod_subtractionSG_specialSubSet {Sgt : Set ℕ}
    (hSgt : Sgt ⊆ modOneGtTen) :
    Function.minimalEventualPeriod (subtractionSG (specialSubSet Sgt)) =
      Nat.lcm 3 (Function.minimalEventualPeriod (setIndicatorBool Sgt)) := by
  by_cases hind : Function.IsEventuallyPeriodicSeq (setIndicatorBool Sgt)
  · have hsg : Function.IsEventuallyPeriodicSeq (subtractionSG (specialSubSet Sgt)) :=
      (isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff hSgt).mpr hind
    set t₀ := Function.minimalEventualPeriod (setIndicatorBool Sgt)
    have ht₀_pos : 0 < t₀ := Function.minimalEventualPeriod_pos_of_isEventuallyPeriodicSeq hind
    obtain ⟨p₀, hp₀⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod hind
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_right 3 t₀
    have hk_pos : 0 < k := by
      have hlcm_pos : 0 < Nat.lcm 3 t₀ := Nat.lcm_pos (by decide) ht₀_pos
      rw [hk] at hlcm_pos
      exact Nat.pos_of_mul_pos_left hlcm_pos
    have hp_lcm : Function.IsEventuallyPeriodicFrom (setIndicatorBool Sgt) p₀ (Nat.lcm 3 t₀) := by
      rw [hk, Nat.mul_comm]
      exact hp₀.mul_period hk_pos
    have hsg_lcm := isEventuallyPeriodicFrom_subtractionSG_specialSubSet_of_dvd hSgt hp_lcm
      (Nat.dvd_lcm_left 3 t₀)
    have hdvd1 : Function.minimalEventualPeriod (subtractionSG (specialSubSet Sgt)) ∣
        Nat.lcm 3 t₀ := Function.minimalEventualPeriod_dvd hsg_lcm
    obtain ⟨P, hP⟩ := Function.exists_isEventuallyPeriodicFrom_minimalEventualPeriod hsg
    have hdvd3 : 3 ∣ Function.minimalEventualPeriod (subtractionSG (specialSubSet Sgt)) :=
      three_dvd_of_isEventuallyPeriodicFrom_subtractionSG_specialSubSet hSgt hP
    have hdvd_t₀ : t₀ ∣ Function.minimalEventualPeriod (subtractionSG (specialSubSet Sgt)) :=
      Function.minimalEventualPeriod_dvd
        (isEventuallyPeriodicFrom_setIndicatorBool_of_subtractionSG_specialSubSet hSgt hP)
    exact Nat.dvd_antisymm hdvd1 (Nat.lcm_dvd hdvd3 hdvd_t₀)
  · have hnot_sg : ¬ Function.IsEventuallyPeriodicSeq (subtractionSG (specialSubSet Sgt)) :=
      mt (isEventuallyPeriodicSeq_subtractionSG_specialSubSet_iff hSgt).mp hind
    rw [Function.minimalEventualPeriod_eq_zero_of_not hnot_sg,
      Function.minimalEventualPeriod_eq_zero_of_not hind, Nat.lcm_zero_right]

end IndicatorEquivalence

end Papers.arxiv_2608_17654
