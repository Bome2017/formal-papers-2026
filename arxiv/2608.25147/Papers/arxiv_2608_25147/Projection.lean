module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenxiao Tian, "Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions
at Height Five", arXiv:2608.25147, https://arxiv.org/abs/2608.25147. Original paper copyright
(c) 2026 Chenxiao Tian, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_25147.CoatomsTrace

/-!
# Section 6: Coordinate Projection and the Exact Height-Five Obstruction

This module formalizes Section 6 of Chenxiao Tian's preprint (`arXiv:2608.25147`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- coordinate-deletion projection `π_p(ℱ) = {A \ {p} : A ∈ ℱ}` preserves union-closure, the
  empty-set-free property (as counterexamples omit singletons `{p}`), and height `H(π_p(ℱ)) ≤ H(ℱ)`
  (Lemma 6.1);
- the lower-endpoint matching family `𝒥_p = {A ∈ ℱ : p ∉ A, A ∪ {p} ∈ ℱ}`, its count
  `c_p = |𝒥_p| ≥ 1`, and matched frequencies `j_p(z) = |{A ∈ 𝒥_p : z ∈ A}|`;
- exact projection size `|π_p(ℱ)| = 2t - c_p`, frequency `f_{π_p(ℱ)}(z) = t - δ_z - j_p(z)`, and
  the matching-deficit witness `c_p - 2 j_p(z) ≥ 2 δ_z + 1` (Proposition 6.2);
- the fiber lower bound `c_p ≥ 3` and rigidity at `c_p = 3` (Corollary 6.3);
- the critical projection transfer obstruction `HasCriticalProjectionTransfer ℱ`, its equivalence
  with `π_p(ℱ)` forming a smaller height-five counterexample, and its impossibility in any
  `5`-minimal counterexample (Problem 6.4);
- localization inside a nonfull critical pair `(x, y)`: `𝒥_p ↔ ℋ_p ∩ 𝒲`, `c_p = |ℋ_p ∩ 𝒲|`,
  `j_p(z)` on `T`, `j_p(q) = c_p` for `q ∈ P \ {p}`, and localization of every projection witness
  to `T` (Proposition 6.5).

## Main declarations

- `projFamily`, `IsHeightCounterexample.singleton_notMem`,
  `IsHeightCounterexample.isEmptyFree_projFamily`, `projFamily_isUnionClosed`,
  `familyHeight_projFamily_le`: coordinate-deletion projection and class preservation.
- `matchingLower`, `matchingCount`, `matchingFreq`,
  `IsMinimalCounterexample.maxAvoiding_mem_matchingLower`,
  `IsMinimalCounterexample.one_le_matchingCount`: matching edges `𝒥_p`, `c_p ≥ 1`, and `j_p(z)`.
- `card_projFamily_add_matchingCount`,
  `memberFreq_projFamily_add_matchingFreq`,
  `IsMinimalCounterexample.exists_projection_witness`: exact projection counts and witness.
- `IsMinimalCounterexample.one_le_matchingFreq_of_mem_groundSet`,
  `IsMinimalCounterexample.three_le_matchingCount`,
  `IsMinimalCounterexample.matchingCount_eq_three_witness`: `c_p ≥ 3` and rigidity at `c_p = 3`.
- `HasCriticalProjectionTransfer`,
  `IsMinimalCounterexample.projFamily_isHeightCounterexample_of_transfer`,
  `IsMinimalCounterexample.not_hasCriticalProjectionTransfer`: critical projection transfer.
- `IsMinimalCounterexample.matchingLower_eq_image_traceLayers`,
  `IsMinimalCounterexample.matchingCount_eq_card_traceLayers`,
  `IsMinimalCounterexample.matchingFreq_eq_traceLayers`,
  `IsMinimalCounterexample.matchingFreq_eq_matchingCount_of_mem_nonfullMissingSet`,
  `IsMinimalCounterexample.projection_witness_mem_doubleAvoidTop`: projection localization inside a
  nonfull critical pair.

## Source correspondence

- Section 6, Equation and Lemma 6.1: `projFamily`, `IsHeightCounterexample.singleton_notMem`,
  `projFamily_isUnionClosed`, `IsHeightCounterexample.isEmptyFree_projFamily`,
  `familyHeight_projFamily_le`.
- Section 6, Equations:
  `matchingLower`, `matchingCount`, `matchingFreq`,
  `IsMinimalCounterexample.maxAvoiding_mem_matchingLower`,
  `IsMinimalCounterexample.one_le_matchingCount`.
- Section 6, Proposition 6.2:
  `card_projFamily_add_matchingCount`,
  `IsMinimalCounterexample.card_projFamily_eq`,
  `memberFreq_projFamily_add_matchingFreq`,
  `IsMinimalCounterexample.memberFreq_projFamily_eq`,
  `IsMinimalCounterexample.exists_projection_witness`.
- Section 6, Corollary 6.3:
  `IsMinimalCounterexample.one_le_matchingFreq_of_mem_groundSet`,
  `IsMinimalCounterexample.three_le_matchingCount`,
  `IsMinimalCounterexample.matchingCount_eq_three_witness`.
- Section 6, Problem 6.4:
  `HasCriticalProjectionTransfer`,
  `IsMinimalCounterexample.projFamily_isHeightCounterexample_of_transfer`,
  `IsMinimalCounterexample.not_hasCriticalProjectionTransfer`.
- Section 6, Proposition 6.5:
  `IsMinimalCounterexample.matchingLower_eq_image_traceLayers`,
  `IsMinimalCounterexample.matchingCount_eq_card_traceLayers`,
  `IsMinimalCounterexample.matchingFreq_eq_traceLayers`,
  `IsMinimalCounterexample.matchingFreq_eq_matchingCount_of_mem_nonfullMissingSet`,
  `IsMinimalCounterexample.projection_witness_mem_doubleAvoidTop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25147

open Finset

variable {α : Type*}

/-! ### 1. Coordinate-deletion projection and Lemma 6.1 -/

section ProjectionClass

variable [DecidableEq α]

/-- The coordinate-deletion projection `π_p(ℱ) = {A \ {p} : A ∈ ℱ}`. -/
@[expose] def projFamily (ℱ : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  ℱ.image (fun A ↦ A.erase p)

lemma projFamily_def (ℱ : Finset (Finset α)) (p : α) :
    projFamily ℱ p = ℱ.image (fun A ↦ A.erase p) := by
  rfl

/-- Characterization of membership in `projFamily ℱ p`. -/
@[simp]
lemma mem_projFamily_iff {ℱ : Finset (Finset α)} {p : α} {B : Finset α} :
    B ∈ projFamily ℱ p ↔ ∃ A ∈ ℱ, A.erase p = B := by
  simp [projFamily]

/-- Projection preserves nonemptiness. -/
lemma projFamily_nonempty {ℱ : Finset (Finset α)} (hne : ℱ.Nonempty) (p : α) :
    (projFamily ℱ p).Nonempty :=
  hne.image _

/-- Projection preserves union-closure. -/
lemma projFamily_isUnionClosed {ℱ : Finset (Finset α)} (huc : ℱ.IsUnionClosed) (p : α) :
    (projFamily ℱ p).IsUnionClosed :=
  huc.image_erase p

/-- Projection does not increase inclusion-chain height: `H(π_p(ℱ)) ≤ H(ℱ)`. -/
lemma familyHeight_projFamily_le {ℱ : Finset (Finset α)} (huc : ℱ.IsUnionClosed) (p : α) :
    familyHeight (projFamily ℱ p) ≤ familyHeight ℱ :=
  familyHeight_image_erase_le huc p

/-- The ground set of `π_p(ℱ)` is `(⋃ ℱ) \ {p}`. -/
lemma groundSet_projFamily (ℱ : Finset (Finset α)) (p : α) :
    groundSet (projFamily ℱ p) = (groundSet ℱ).erase p := by
  ext x
  simp only [mem_groundSet_iff, mem_projFamily_iff, mem_erase]
  constructor
  · rintro ⟨B, ⟨A, hA, rfl⟩, hxB⟩
    rcases mem_erase.mp hxB with ⟨hxp, hxA⟩
    exact ⟨hxp, A, hA, hxA⟩
  · rintro ⟨hxp, A, hA, hxA⟩
    exact ⟨A.erase p, ⟨A, hA, rfl⟩, mem_erase.mpr ⟨hxp, hxA⟩⟩

/-- Every `h`-height counterexample avoids all singletons `{p}`. -/
theorem IsHeightCounterexample.singleton_notMem {h : ℕ} {ℱ : Finset (Finset α)}
    (hce : IsHeightCounterexample h ℱ) (p : α) : {p} ∉ ℱ := by
  intro hp
  have hpU : p ∈ groundSet ℱ := mem_groundSet_iff.mpr ⟨{p}, hp, mem_singleton_self p⟩
  have hfreq_le : 2 * ℱ.memberFreq p ≤ #ℱ := hce.2.2.2.2 p hpU
  have hinj : Set.InjOn (insert p) ((avoidSlice ℱ p : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA B hB heq
    rw [mem_coe, mem_avoidSlice_iff] at hA hB
    have h1 : (insert p A).erase p = (insert p B).erase p := congrArg (fun s ↦ s.erase p) heq
    rwa [erase_insert hA.2, erase_insert hB.2] at h1
  have himg_sub : (avoidSlice ℱ p).image (insert p) ⊆ (ℱ.memSlice p).erase {p} := by
    intro B hB
    rcases mem_image.mp hB with ⟨A, hA, rfl⟩
    rw [mem_avoidSlice_iff] at hA
    refine mem_erase.mpr ⟨?_, Finset.mem_memSlice.mpr ⟨?_, mem_insert_self p A⟩⟩
    · intro heq
      obtain ⟨q, hqA⟩ := hce.2.2.1 A hA.1
      have hqp : q ≠ p := fun h ↦ hA.2 (h ▸ hqA)
      have hq_in : q ∈ ({p} : Finset α) := heq ▸ mem_insert_of_mem hqA
      exact hqp (mem_singleton.mp hq_in)
    · simpa only [singleton_union] using hce.1.union_mem hp hA.1
  have hcard_le : #(avoidSlice ℱ p) ≤ #((ℱ.memSlice p).erase {p}) := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card himg_sub
  have hp_slice : ({p} : Finset α) ∈ ℱ.memSlice p :=
    Finset.mem_memSlice.mpr ⟨hp, mem_singleton_self p⟩
  rw [card_erase_of_mem hp_slice, ← memberFreq_eq_card_memSlice] at hcard_le
  have hpos : 0 < ℱ.memberFreq p := Finset.memberFreq_pos_iff.mpr (groundSet_def ℱ ▸ hpU)
  have hsum := memberFreq_add_card_avoidSlice ℱ p
  omega

/-- Every `h`-minimal counterexample avoids all singletons `{p}`. -/
lemma IsMinimalCounterexample.singleton_notMem {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (p : α) : {p} ∉ ℱ :=
  hmin.isHeightCounterexample.singleton_notMem p

/-- In any `h`-height counterexample, the projection `π_p(ℱ)` is empty-set-free. -/
theorem IsHeightCounterexample.isEmptyFree_projFamily {h : ℕ} {ℱ : Finset (Finset α)}
    (hce : IsHeightCounterexample h ℱ) (p : α) : IsEmptyFree (projFamily ℱ p) := by
  rw [isEmptyFree_iff_empty_notMem]
  intro hem
  rcases mem_projFamily_iff.mp hem with ⟨A, hA, hAp⟩
  have hA_ne : A.Nonempty := hce.2.2.1 A hA
  have hA_sub : A ⊆ {p} := fun x hx ↦ by
    by_contra hxp
    have hxm : x ∈ A.erase p := mem_erase.mpr ⟨mem_singleton.not.mp hxp, hx⟩
    rw [hAp] at hxm
    exact notMem_empty x hxm
  obtain ⟨x, hxA⟩ := hA_ne
  have hxp : x = p := mem_singleton.mp (hA_sub hxA)
  have hA_eq : A = {p} := by
    ext y
    refine ⟨fun hy ↦ hA_sub hy, fun hy ↦ ?_⟩
    rw [mem_singleton.mp hy, ← hxp]
    exact hxA
  exact hce.singleton_notMem p (hA_eq ▸ hA)

/-- In any `h`-minimal counterexample, the projection `π_p(ℱ)` is empty-set-free. -/
lemma IsMinimalCounterexample.isEmptyFree_projFamily {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (p : α) : IsEmptyFree (projFamily ℱ p) :=
  hmin.isHeightCounterexample.isEmptyFree_projFamily p

end ProjectionClass

/-! ### 2. Matching edges `𝒥_p`, counts `c_p`, and frequencies `j_p(z)` -/

section MatchingEdges

variable [DecidableEq α]

/-- The family `𝒥_p = {A ∈ ℱ : p ∉ A, A ∪ {p} ∈ ℱ}` of lower endpoints of `p`-matching
edges. -/
@[expose] def matchingLower (ℱ : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  ℱ.filter (fun A ↦ p ∉ A ∧ insert p A ∈ ℱ)

lemma matchingLower_def (ℱ : Finset (Finset α)) (p : α) :
    matchingLower ℱ p = ℱ.filter (fun A ↦ p ∉ A ∧ insert p A ∈ ℱ) := by
  rfl

/-- Membership in `matchingLower ℱ p` in simp-normal `insert` form. -/
@[simp]
lemma mem_matchingLower_iff {ℱ : Finset (Finset α)} {p : α} {A : Finset α} :
    A ∈ matchingLower ℱ p ↔ A ∈ ℱ ∧ p ∉ A ∧ insert p A ∈ ℱ := by
  simp [matchingLower]

/-- Membership in `matchingLower ℱ p` written with `A ∪ {p}`. -/
lemma mem_matchingLower_union_iff {ℱ : Finset (Finset α)} {p : α} {A : Finset α} :
    A ∈ matchingLower ℱ p ↔ A ∈ ℱ ∧ p ∉ A ∧ A ∪ {p} ∈ ℱ := by
  rw [mem_matchingLower_iff, union_singleton]

lemma matchingLower_subset_avoidSlice (ℱ : Finset (Finset α)) (p : α) :
    matchingLower ℱ p ⊆ avoidSlice ℱ p := fun _ hA ↦
  let ⟨hAℱ, hpA, _⟩ := mem_matchingLower_iff.mp hA
  mem_avoidSlice_iff.mpr ⟨hAℱ, hpA⟩

/-- The matching-edge count `c_p = |𝒥_p|`. -/
@[expose] def matchingCount (ℱ : Finset (Finset α)) (p : α) : ℕ :=
  #(matchingLower ℱ p)

lemma matchingCount_def (ℱ : Finset (Finset α)) (p : α) :
    matchingCount ℱ p = #(matchingLower ℱ p) := by
  rfl

/-- The matched frequency `j_p(z) = |{A ∈ 𝒥_p : z ∈ A}|`. -/
@[expose] def matchingFreq (ℱ : Finset (Finset α)) (p z : α) : ℕ :=
  #((matchingLower ℱ p).filter (z ∈ ·))

lemma matchingFreq_def (ℱ : Finset (Finset α)) (p z : α) :
    matchingFreq ℱ p z = #((matchingLower ℱ p).filter (z ∈ ·)) := by
  rfl

lemma matchingFreq_le_matchingCount (ℱ : Finset (Finset α)) (p z : α) :
    matchingFreq ℱ p z ≤ matchingCount ℱ p :=
  card_le_card (filter_subset _ _)

lemma matchingCount_le_card_avoidSlice (ℱ : Finset (Finset α)) (p : α) :
    matchingCount ℱ p ≤ #(avoidSlice ℱ p) :=
  card_le_card (matchingLower_subset_avoidSlice ℱ p)

lemma matchingFreq_self (ℱ : Finset (Finset α)) (p : α) :
    matchingFreq ℱ p p = 0 := by
  rw [matchingFreq_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro A hA
  rcases mem_filter.mp hA with ⟨hA', hpA⟩
  exact (mem_matchingLower_iff.mp hA').2.1 hpA

/-- In a `5`-minimal counterexample, `C_p = U \ {p}` belongs to `𝒥_p` for every `p ∈ K`. -/
theorem IsMinimalCounterexample.maxAvoiding_mem_matchingLower {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    maxAvoiding ℱ p ∈ matchingLower ℱ p := by
  have hpU : p ∈ groundSet ℱ := criticalSet_subset_groundSet ℱ hp
  have hCp_eq : maxAvoiding ℱ p = groundSet ℱ \ {p} :=
    hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hp
  have hins : insert p (maxAvoiding ℱ p) = groundSet ℱ := by
    rw [hCp_eq]
    exact insert_sdiff_self_of_mem hpU
  exact mem_matchingLower_iff.mpr
    ⟨hmin.maxAvoiding_mem p, notMem_maxAvoiding ℱ p,
      hins ▸ hmin.isUnionClosed.biUnion_self_mem hmin.nonempty⟩

/-- For every critical element `p ∈ K` in a `5`-minimal counterexample, `c_p ≥ 1`. -/
theorem IsMinimalCounterexample.one_le_matchingCount {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    1 ≤ matchingCount ℱ p :=
  card_pos.mpr ⟨maxAvoiding ℱ p, hmin.maxAvoiding_mem_matchingLower hp⟩

end MatchingEdges

/-! ### 3. Proposition 6.2: Exact projection counts and witness -/

section ProjectionCounts

variable [DecidableEq α]

private def matchingUpper (ℱ : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  (matchingLower ℱ p).image (insert p)

private lemma matchingUpper_subset (ℱ : Finset (Finset α)) (p : α) :
    matchingUpper ℱ p ⊆ ℱ := by
  intro B hB
  rcases mem_image.mp hB with ⟨A, hA, rfl⟩
  exact (mem_matchingLower_iff.mp hA).2.2

private lemma injOn_insert_matchingLower (ℱ : Finset (Finset α)) (p : α) :
    Set.InjOn (insert p) ((matchingLower ℱ p : Finset (Finset α)) : Set (Finset α)) := by
  intro A hA B hB heq
  rw [mem_coe, mem_matchingLower_iff] at hA hB
  have h1 : (insert p A).erase p = (insert p B).erase p := congrArg (fun s ↦ s.erase p) heq
  rwa [erase_insert hA.2.1, erase_insert hB.2.1] at h1

private lemma card_matchingUpper (ℱ : Finset (Finset α)) (p : α) :
    #(matchingUpper ℱ p) = matchingCount ℱ p :=
  card_image_of_injOn (injOn_insert_matchingLower ℱ p)

private lemma image_erase_sdiff_matchingUpper (ℱ : Finset (Finset α)) (p : α) :
    (ℱ \ matchingUpper ℱ p).image (fun A ↦ A.erase p) = projFamily ℱ p := by
  ext B
  simp only [mem_image, mem_sdiff, mem_projFamily_iff]
  constructor
  · rintro ⟨A, ⟨hAℱ, _⟩, rfl⟩
    exact ⟨A, hAℱ, rfl⟩
  · rintro ⟨A, hAℱ, rfl⟩
    by_cases hAu : A ∈ matchingUpper ℱ p
    · rcases mem_image.mp hAu with ⟨A₀, hA₀, rfl⟩
      have hA₀m := mem_matchingLower_iff.mp hA₀
      have hA₀_not_u : A₀ ∉ matchingUpper ℱ p := by
        intro hmem
        rcases mem_image.mp hmem with ⟨C, _, hCA₀⟩
        exact hA₀m.2.1 (hCA₀ ▸ mem_insert_self p C)
      refine ⟨A₀, ⟨hA₀m.1, hA₀_not_u⟩, ?_⟩
      rw [erase_insert hA₀m.2.1, erase_eq_of_notMem hA₀m.2.1]
    · exact ⟨A, ⟨hAℱ, hAu⟩, rfl⟩

private lemma injOn_erase_sdiff_matchingUpper (ℱ : Finset (Finset α)) (p : α) :
    Set.InjOn (fun A : Finset α ↦ A.erase p)
      ((ℱ \ matchingUpper ℱ p : Finset (Finset α)) : Set (Finset α)) := by
  intro A hA B hB heq
  rw [mem_coe, mem_sdiff] at hA hB
  dsimp only at heq
  by_cases hpA : p ∈ A <;> by_cases hpB : p ∈ B
  · rw [← insert_erase hpA, ← insert_erase hpB, heq]
  · exfalso
    have hins : insert p B = A := by
      rw [← erase_eq_of_notMem hpB, ← heq, insert_erase hpA]
    have hBm : B ∈ matchingLower ℱ p := mem_matchingLower_iff.mpr ⟨hB.1, hpB, hins ▸ hA.1⟩
    exact hA.2 (mem_image.mpr ⟨B, hBm, hins⟩)
  · exfalso
    have hins : insert p A = B := by
      rw [← erase_eq_of_notMem hpA, heq, insert_erase hpB]
    have hAm : A ∈ matchingLower ℱ p := mem_matchingLower_iff.mpr ⟨hA.1, hpA, hins ▸ hB.1⟩
    exact hB.2 (mem_image.mpr ⟨A, hAm, hins⟩)
  · rw [← erase_eq_of_notMem hpA, ← erase_eq_of_notMem hpB, heq]

/-- General projection cardinality identity: `|π_p(ℱ)| + c_p = |ℱ|`. -/
lemma card_projFamily_add_matchingCount (ℱ : Finset (Finset α)) (p : α) :
    #(projFamily ℱ p) + matchingCount ℱ p = #ℱ := by
  rw [← image_erase_sdiff_matchingUpper ℱ p,
    card_image_of_injOn (injOn_erase_sdiff_matchingUpper ℱ p),
    ← card_matchingUpper ℱ p]
  exact card_sdiff_add_card_eq_card (matchingUpper_subset ℱ p)

/-- For every critical coordinate `p`, `c_p ≤ |ℱ| / 2`. -/
lemma IsMinimalCounterexample.matchingCount_le_half_card {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    matchingCount ℱ p ≤ #ℱ / 2 := by
  have hle := matchingCount_le_card_avoidSlice ℱ p
  have hsum := memberFreq_add_card_avoidSlice ℱ p
  have hcard := hmin.card_eq_two_mul_half
  have hfp := (mem_criticalSet_iff.mp hp).2
  omega

/-- Projected family size `|π_p(ℱ)| = 2t - c_p` for `|ℱ| = 2t`. -/
lemma IsMinimalCounterexample.card_projFamily_eq {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (p : α) :
    #(projFamily ℱ p) = 2 * (#ℱ / 2) - matchingCount ℱ p := by
  have hsum := card_projFamily_add_matchingCount ℱ p
  have hcard := hmin.card_eq_two_mul_half
  omega

/-- Projected family size `|π_p(ℱ)| = |ℱ| - c_p`. -/
lemma card_projFamily_eq_sub (ℱ : Finset (Finset α)) (p : α) :
    #(projFamily ℱ p) = #ℱ - matchingCount ℱ p := by
  have hsum := card_projFamily_add_matchingCount ℱ p
  omega

/-- General projection frequency identity: for `z ≠ p`, `f_{π_p(ℱ)}(z) + j_p(z) = f(z)`. -/
lemma memberFreq_projFamily_add_matchingFreq (ℱ : Finset (Finset α)) {p z : α} (hzp : z ≠ p) :
    (projFamily ℱ p).memberFreq z + matchingFreq ℱ p z = ℱ.memberFreq z := by
  have himg : (ℱ.memSlice z \ matchingUpper ℱ p).image (fun A ↦ A.erase p) =
      (projFamily ℱ p).memSlice z := by
    ext B
    simp only [mem_image, mem_sdiff, Finset.mem_memSlice]
    constructor
    · rintro ⟨A, ⟨⟨hAℱ, hzA⟩, _⟩, rfl⟩
      exact ⟨mem_projFamily_iff.mpr ⟨A, hAℱ, rfl⟩, mem_erase.mpr ⟨hzp, hzA⟩⟩
    · rintro ⟨hBproj, hzB⟩
      rw [← image_erase_sdiff_matchingUpper ℱ p] at hBproj
      rcases mem_image.mp hBproj with ⟨A, hAsdiff, rfl⟩
      rw [mem_sdiff] at hAsdiff
      exact ⟨A, ⟨⟨hAsdiff.1, (mem_erase.mp hzB).2⟩, hAsdiff.2⟩, rfl⟩
  have hinj_slice : Set.InjOn (fun A : Finset α ↦ A.erase p)
      ((ℱ.memSlice z \ matchingUpper ℱ p : Finset (Finset α)) : Set (Finset α)) :=
    (injOn_erase_sdiff_matchingUpper ℱ p).mono fun A hA ↦ by
      rw [mem_coe, mem_sdiff, Finset.mem_memSlice] at hA
      rw [mem_coe, mem_sdiff]
      exact ⟨hA.1.1, hA.2⟩
  have hfreq_proj : (projFamily ℱ p).memberFreq z = #(ℱ.memSlice z \ matchingUpper ℱ p) := by
    rw [memberFreq_eq_card_memSlice, ← himg, card_image_of_injOn hinj_slice]
  have hinter : ℱ.memSlice z ∩ matchingUpper ℱ p =
      ((matchingLower ℱ p).filter (z ∈ ·)).image (insert p) := by
    ext B
    simp only [mem_inter, Finset.mem_memSlice, matchingUpper, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨_, hzB⟩, A, hA, rfl⟩
      exact ⟨A, ⟨hA, (mem_insert.mp hzB).resolve_left hzp⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hzA⟩, rfl⟩
      exact ⟨⟨(mem_matchingLower_iff.mp hA).2.2, mem_insert_of_mem hzA⟩, A, hA, rfl⟩
  have hcard_inter : #(ℱ.memSlice z ∩ matchingUpper ℱ p) = matchingFreq ℱ p z := by
    rw [hinter, card_image_of_injOn ((injOn_insert_matchingLower ℱ p).mono (filter_subset _ _)),
      matchingFreq_def]
  have hsplit := card_sdiff_add_card_inter (ℱ.memSlice z) (matchingUpper ℱ p)
  rw [← hfreq_proj, hcard_inter, ← memberFreq_eq_card_memSlice] at hsplit
  exact hsplit

lemma matchingFreq_le_memberFreq (ℱ : Finset (Finset α)) {p z : α} (hzp : z ≠ p) :
    matchingFreq ℱ p z ≤ ℱ.memberFreq z := by
  have h := memberFreq_projFamily_add_matchingFreq ℱ hzp
  omega

/-- Deficit form of projection frequency: `f_{π_p(ℱ)}(z) = t - δ_z - j_p(z)`. -/
lemma IsMinimalCounterexample.memberFreq_projFamily_eq {h : ℕ} {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample h ℱ) (p : α) {z : α} (hzp : z ≠ p) :
    (projFamily ℱ p).memberFreq z = #ℱ / 2 - deficit ℱ z - matchingFreq ℱ p z := by
  have hsum := memberFreq_projFamily_add_matchingFreq ℱ hzp
  have hdef := memberFreq_add_deficit_eq_half_card (hmin.memberFreq_le_half_card z)
  omega

/-- **Projection witness**: for every critical coordinate `p` in a `5`-minimal counterexample,
there exists `z ∈ U \ {p}` satisfying `2 * j_p(z) + 2 * δ_z + 1 ≤ c_p`. -/
theorem IsMinimalCounterexample.exists_projection_witness {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    ∃ z ∈ groundSet ℱ, z ≠ p ∧ 2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p :=
  by
  have hcp_pos : 1 ≤ matchingCount ℱ p := hmin.one_le_matchingCount hp
  have hcard_sum := card_projFamily_add_matchingCount ℱ p
  have hlt : #(projFamily ℱ p) < #ℱ := by omega
  obtain ⟨z, hzU', hz_gt⟩ := hmin.exists_two_mul_memberFreq_gt_of_card_lt
    (projFamily_isUnionClosed hmin.isUnionClosed p)
    (projFamily_nonempty hmin.nonempty p)
    (hmin.isEmptyFree_projFamily p)
    ((familyHeight_projFamily_le hmin.isUnionClosed p).trans hmin.familyHeight_le)
    hlt
  rw [groundSet_projFamily, mem_erase] at hzU'
  rcases hzU' with ⟨hzp, hzU⟩
  have hfreq_sum := memberFreq_projFamily_add_matchingFreq ℱ hzp
  have hdef := memberFreq_add_deficit_eq_half_card (hmin.memberFreq_le_half_card z)
  have hcard := hmin.card_eq_two_mul_half
  refine ⟨z, hzU, hzp, ?_⟩
  omega

end ProjectionCounts

/-! ### 4. Corollary 6.3: `c_p ≥ 3` and rigidity at `c_p = 3` -/

section SmallMatchingFibers

variable [DecidableEq α]

/-- For critical `p` and `z ∈ U \ {p}`, `C_p = U \ {p} ∈ 𝒥_p` gives `j_p(z) ≥ 1`. -/
lemma IsMinimalCounterexample.one_le_matchingFreq_of_mem_groundSet {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ)
    {z : α} (hzU : z ∈ groundSet ℱ) (hzp : z ≠ p) :
    1 ≤ matchingFreq ℱ p z := by
  have hCp_mem : maxAvoiding ℱ p ∈ matchingLower ℱ p := hmin.maxAvoiding_mem_matchingLower hp
  have hCp_eq : maxAvoiding ℱ p = groundSet ℱ \ {p} :=
    hmin.maxAvoiding_eq_sdiff_singleton_of_mem_criticalSet hp
  have hzCp : z ∈ maxAvoiding ℱ p := by
    rw [hCp_eq, mem_sdiff, mem_singleton]
    exact ⟨hzU, hzp⟩
  exact card_pos.mpr ⟨maxAvoiding ℱ p, mem_filter.mpr ⟨hCp_mem, hzCp⟩⟩

/-- **Small matching fibers**: for every critical coordinate `p` in a `5`-minimal counterexample,
`c_p ≥ 3`. -/
theorem IsMinimalCounterexample.three_le_matchingCount {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    3 ≤ matchingCount ℱ p := by
  obtain ⟨z, hzU, hzp, hwit⟩ := hmin.exists_projection_witness hp
  have hjp : 1 ≤ matchingFreq ℱ p z := hmin.one_le_matchingFreq_of_mem_groundSet hp hzU hzp
  omega

/-- Any element satisfying the projection witness inequality belongs to the ground set `U`. -/
lemma IsMinimalCounterexample.mem_groundSet_of_projection_witness {h : ℕ}
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample h ℱ) {p z : α}
    (hwit : 2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) :
    z ∈ groundSet ℱ := by
  by_contra hzU
  have hfz : ℱ.memberFreq z = 0 :=
    Finset.memberFreq_eq_zero_of_notMem_biUnion (groundSet_def ℱ ▸ hzU)
  have hdef : deficit ℱ z = #ℱ / 2 := by rw [deficit_def, hfz]; omega
  have hcp_le : matchingCount ℱ p ≤ #ℱ := by
    have := card_projFamily_add_matchingCount ℱ p
    omega
  have hcard := hmin.card_eq_two_mul_half
  omega

/-- If `c_p = 3` at a critical coordinate `p`, then every witness `z ≠ p` is critical and
satisfies `j_p(z) = 1`. -/
theorem IsMinimalCounterexample.matchingCount_eq_three_witness {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ)
    (hcp : matchingCount ℱ p = 3) {z : α} (hzp : z ≠ p)
    (hwit : 2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) :
    z ∈ criticalSet ℱ ∧ matchingFreq ℱ p z = 1 := by
  have hzU : z ∈ groundSet ℱ := hmin.mem_groundSet_of_projection_witness hwit
  have hjp : 1 ≤ matchingFreq ℱ p z := hmin.one_le_matchingFreq_of_mem_groundSet hp hzU hzp
  have hdef0 : deficit ℱ z = 0 := by omega
  have hjp1 : matchingFreq ℱ p z = 1 := by omega
  exact ⟨(hmin.deficit_eq_zero_iff_mem_criticalSet z).mp hdef0, hjp1⟩

end SmallMatchingFibers

/-! ### 5. Problem 6.4: Critical projection transfer -/

section ProjectionTransfer

variable [DecidableEq α]

/-- **Critical projection transfer property**: there exists a critical element `p ∈ K` such that
`c_p ≤ 2 * j_p(z) + 2 * δ_z` for every `z ≠ p`. -/
@[expose] def HasCriticalProjectionTransfer (ℱ : Finset (Finset α)) : Prop :=
  ∃ p ∈ criticalSet ℱ, ∀ z : α, z ≠ p →
    matchingCount ℱ p ≤ 2 * matchingFreq ℱ p z + 2 * deficit ℱ z

lemma hasCriticalProjectionTransfer_def (ℱ : Finset (Finset α)) :
    HasCriticalProjectionTransfer ℱ ↔
      ∃ p ∈ criticalSet ℱ, ∀ z : α, z ≠ p →
        matchingCount ℱ p ≤ 2 * matchingFreq ℱ p z + 2 * deficit ℱ z := by
  rfl

/-- If a critical element `p` satisfies the transfer inequality `c_p ≤ 2 * j_p(z) + 2 * δ_z` for
all `z ≠ p`, then `π_p(ℱ)` is a strictly smaller `5`-height counterexample. -/
theorem IsMinimalCounterexample.projFamily_isHeightCounterexample_of_transfer
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {p : α}
    (hp : p ∈ criticalSet ℱ)
    (htransfer : ∀ z : α, z ≠ p → matchingCount ℱ p ≤ 2 * matchingFreq ℱ p z + 2 * deficit ℱ z) :
    IsHeightCounterexample 5 (projFamily ℱ p) ∧ #(projFamily ℱ p) < #ℱ := by
  have hcp_pos : 1 ≤ matchingCount ℱ p := hmin.one_le_matchingCount hp
  have hcard_sum := card_projFamily_add_matchingCount ℱ p
  have hcard_lt : #(projFamily ℱ p) < #ℱ := by omega
  refine ⟨⟨projFamily_isUnionClosed hmin.isUnionClosed p,
    projFamily_nonempty hmin.nonempty p,
    hmin.isEmptyFree_projFamily p,
    (familyHeight_projFamily_le hmin.isUnionClosed p).trans hmin.familyHeight_le, ?_⟩, hcard_lt⟩
  intro z hz
  rw [groundSet_projFamily, mem_erase] at hz
  have hfreq_sum := memberFreq_projFamily_add_matchingFreq ℱ hz.1
  have hdef := memberFreq_add_deficit_eq_half_card (hmin.memberFreq_le_half_card z)
  have hcard := hmin.card_eq_two_mul_half
  have htr := htransfer z hz.1
  omega

/-- Every `5`-minimal counterexample violates the transfer inequality at every critical
coordinate. -/
lemma IsMinimalCounterexample.not_transfer_at_critical {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {p : α} (hp : p ∈ criticalSet ℱ) :
    ¬ ∀ z : α, z ≠ p → matchingCount ℱ p ≤ 2 * matchingFreq ℱ p z + 2 * deficit ℱ z := by
  intro htransfer
  obtain ⟨z, _, hzp, hwit⟩ := hmin.exists_projection_witness hp
  have htr := htransfer z hzp
  omega

/-- No `5`-minimal counterexample satisfies `HasCriticalProjectionTransfer`. -/
theorem IsMinimalCounterexample.not_hasCriticalProjectionTransfer {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) : ¬ HasCriticalProjectionTransfer ℱ := by
  rintro ⟨p, hp, htransfer⟩
  exact hmin.not_transfer_at_critical hp htransfer

/-- Establishing `HasCriticalProjectionTransfer` for all `5`-minimal counterexamples would rule
out all `5`-height counterexamples. -/
theorem not_exists_isHeightCounterexample_five_of_transfer
    (htransfer : ∀ ℱ : Finset (Finset α),
      IsMinimalCounterexample 5 ℱ → HasCriticalProjectionTransfer ℱ) :
    ∀ ℱ : Finset (Finset α), ¬ IsHeightCounterexample 5 ℱ := by
  intro ℱ hce
  obtain ⟨ℱ₀, hmin⟩ := exists_isMinimalCounterexample_of_isHeightCounterexample hce
  exact hmin.not_hasCriticalProjectionTransfer (htransfer ℱ₀ hmin)

end ProjectionTransfer

/-! ### 6. Proposition 6.5: Localization inside a nonfull critical pair -/

section NonfullPairProjection

variable [DecidableEq α]

private lemma trace_union_inter_left {T P S R : Finset α}
    (hdisj : Disjoint T P) (hST : S ⊆ T) (hRP : R ⊆ P) :
    (S ∪ R) ∩ T = S := by
  ext a
  simp only [mem_inter, mem_union]
  refine ⟨?_, fun haS ↦ ⟨Or.inl haS, hST haS⟩⟩
  rintro ⟨haS | haR, haT⟩
  · exact haS
  · exact absurd (hRP haR) (disjoint_left.mp hdisj haT)

/-- On `ℋ_p ∩ 𝒲`, the shift `S ↦ S ∪ (P \ {p})` is injective. -/
lemma injOn_traceLayers_union_erase (ℱ : Finset (Finset α)) (x y p : α) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    Set.InjOn (fun S ↦ S ∪ P.erase p)
      ((traceLayerAvoid ℱ T P p ∩ traceLayerFull ℱ T P : Finset (Finset α)) :
        Set (Finset α)) := by
  intro T P S₁ hS₁ S₂ hS₂ heq
  rw [mem_coe, mem_inter, mem_traceLayerAvoid_iff] at hS₁ hS₂
  dsimp only at heq
  have hdisj : Disjoint T P := disjoint_doubleAvoidTop_nonfullMissingSet ℱ x y
  have h1 := trace_union_inter_left hdisj hS₁.1.1 (erase_subset p P)
  have h2 := trace_union_inter_left hdisj hS₂.1.1 (erase_subset p P)
  rw [← h1, ← h2, heq]

/-- **Matching localization**: for a nonfull critical pair `(x, y)` and `p ∈ P`,
`𝒥_p = (ℋ_p ∩ 𝒲) ⋆ (P \ {p})`. -/
theorem IsMinimalCounterexample.matchingLower_eq_image_traceLayers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hpP : p ∈ nonfullMissingSet ℱ x y) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    matchingLower ℱ p =
      (traceLayerAvoid ℱ T P p ∩ traceLayerFull ℱ T P).image (fun S ↦ S ∪ P.erase p) := by
  intro T P
  have hdisj : Disjoint T P := disjoint_doubleAvoidTop_nonfullMissingSet ℱ x y
  have hunion : T ∪ P = groundSet ℱ := doubleAvoidTop_union_nonfullMissingSet ℱ x y
  have hP3 : 3 ≤ #P := three_le_card_nonfullMissingSet hx hy hxy hnonfull
  have hp_not_T : p ∉ T := fun hpT ↦ disjoint_left.mp hdisj hpT hpP
  ext A
  simp only [mem_matchingLower_iff, mem_image, mem_inter,
    mem_traceLayerAvoid_iff, mem_traceLayerFull_iff]
  constructor
  · rintro ⟨hA, hpA, hAp⟩
    let S := A ∩ T
    have hST : S ⊆ T := inter_subset_right
    have hA_sub : A ⊆ T ∪ P := hunion ▸ subset_groundSet_of_mem hA
    have hsplit : S ∪ (A ∩ P) = A := by
      ext a
      simp only [S, mem_union, mem_inter]
      constructor
      · rintro (⟨haA, _⟩ | ⟨haA, _⟩) <;> exact haA
      · intro haA
        rcases mem_union.mp (hA_sub haA) with haT | haP
        · exact Or.inl ⟨haA, haT⟩
        · exact Or.inr ⟨haA, haP⟩
    have hAP_eq : A ∩ P = P.erase p := by
      rcases hmin.inter_nonfullMissingSet_mem_three_traces hx hy hxy hnonfull hA with
        h0 | hfull | ⟨r, hrP, hr⟩
      · exfalso
        have hAS : A = S := by
          rw [← hsplit, show A ∩ P = ∅ from h0, union_empty]
        have hApP : (insert p A) ∩ P = {p} := by
          ext a
          simp only [mem_inter, mem_insert, mem_singleton]
          refine ⟨?_, fun hap ↦ ⟨Or.inl hap, hap ▸ hpP⟩⟩
          rintro ⟨rfl | haA, haP⟩
          · rfl
          · exfalso
            have haT : a ∈ T := hST (hAS ▸ haA)
            exact disjoint_left.mp hdisj haT haP
        rcases hmin.inter_nonfullMissingSet_mem_three_traces hx hy hxy hnonfull hAp with
          h0' | hfull' | ⟨r, hrP, hr'⟩
        · rw [hApP] at h0'
          exact singleton_ne_empty p h0'
        · rw [hApP] at hfull'
          have h1 : #({p} : Finset α) = #P := congrArg card hfull'
          rw [card_singleton] at h1
          omega
        · rw [hApP] at hr'
          have h1 : #({p} : Finset α) = #(P.erase r) := congrArg card hr'
          rw [card_singleton, card_erase_of_mem hrP] at h1
          change 1 = #P - 1 at h1
          omega
      · exfalso
        have hp_in : p ∈ A ∩ P := hfull.symm ▸ hpP
        exact hpA (mem_inter.mp hp_in).1
      · have hpr : p = r := by
          by_contra hne
          have hp_in : p ∈ A ∩ P := by
            rw [hr]
            exact mem_erase.mpr ⟨hne, hpP⟩
          exact hpA (mem_inter.mp hp_in).1
        rwa [← hpr] at hr
    have hA_eq : A = S ∪ P.erase p := by
      rw [← hsplit, hAP_eq]
    have hSP_eq : S ∪ P = insert p A := by
      rw [hA_eq, ← union_insert, insert_erase hpP]
    refine ⟨S, ⟨⟨hST, hA_eq ▸ hA⟩, ⟨hST, hSP_eq ▸ hAp⟩⟩, hA_eq.symm⟩
  · rintro ⟨S, ⟨⟨hST, hSA⟩, ⟨_, hSP⟩⟩, rfl⟩
    refine ⟨hSA, fun hp_in ↦ ?_, ?_⟩
    · rcases mem_union.mp hp_in with hpS | hpe
      · exact hp_not_T (hST hpS)
      · exact notMem_erase p P hpe
    · rw [← union_insert, insert_erase hpP]
      exact hSP

/-- Matching count in a nonfull pair: `c_p = |ℋ_p ∩ 𝒲|`. -/
theorem IsMinimalCounterexample.matchingCount_eq_card_traceLayers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hpP : p ∈ nonfullMissingSet ℱ x y) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    matchingCount ℱ p = #(traceLayerAvoid ℱ T P p ∩ traceLayerFull ℱ T P) := by
  intro T P
  rw [matchingCount_def, hmin.matchingLower_eq_image_traceLayers hx hy hxy hnonfull hpP,
    card_image_of_injOn (injOn_traceLayers_union_erase ℱ x y p)]

/-- Matched frequency on `T`: for `z ∈ T`, `j_p(z) = |{S ∈ ℋ_p ∩ 𝒲 : z ∈ S}|`. -/
theorem IsMinimalCounterexample.matchingFreq_eq_traceLayers {ℱ : Finset (Finset α)}
    (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hpP : p ∈ nonfullMissingSet ℱ x y)
    {z : α} (hzT : z ∈ doubleAvoidTop ℱ x y) :
    let T := doubleAvoidTop ℱ x y
    let P := nonfullMissingSet ℱ x y
    matchingFreq ℱ p z =
      #((traceLayerAvoid ℱ T P p ∩ traceLayerFull ℱ T P).filter (z ∈ ·)) := by
  intro T P
  let L := traceLayerAvoid ℱ T P p ∩ traceLayerFull ℱ T P
  have hdisj : Disjoint T P := disjoint_doubleAvoidTop_nonfullMissingSet ℱ x y
  have hz_not_P : z ∉ P := fun hzP ↦ disjoint_left.mp hdisj hzT hzP
  have hfilt : (L.image (fun S ↦ S ∪ P.erase p)).filter (z ∈ ·) =
      (L.filter (z ∈ ·)).image (fun S ↦ S ∪ P.erase p) := by
    ext A
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hzA⟩
      have hzS : z ∈ S := (mem_union.mp hzA).resolve_right
        (fun hz_erase ↦ hz_not_P (erase_subset p P hz_erase))
      exact ⟨S, ⟨hS, hzS⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hzS⟩, rfl⟩
      exact ⟨⟨S, hS, rfl⟩, mem_union_left _ hzS⟩
  rw [matchingFreq_def, hmin.matchingLower_eq_image_traceLayers hx hy hxy hnonfull hpP,
    hfilt, card_image_of_injOn ((injOn_traceLayers_union_erase ℱ x y p).mono (filter_subset _ _))]

/-- Matched frequency on `P \ {p}`: `j_p(q) = c_p` for every `q ∈ P \ {p}`. -/
theorem IsMinimalCounterexample.matchingFreq_eq_matchingCount_of_mem_nonfullMissingSet
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hpP : p ∈ nonfullMissingSet ℱ x y)
    {q : α} (hqP : q ∈ nonfullMissingSet ℱ x y) (hqp : q ≠ p) :
    matchingFreq ℱ p q = matchingCount ℱ p := by
  have hfilt : (matchingLower ℱ p).filter (q ∈ ·) = matchingLower ℱ p := by
    rw [filter_eq_self]
    intro A hA
    rw [hmin.matchingLower_eq_image_traceLayers hx hy hxy hnonfull hpP, mem_image] at hA
    rcases hA with ⟨S, _, rfl⟩
    exact mem_union_right S (mem_erase.mpr ⟨hqp, hqP⟩)
  rw [matchingFreq_def, hfilt, matchingCount_def]

/-- Every projection witness for `p ∈ P` lies in `T = T_{xy}`. -/
theorem IsMinimalCounterexample.projection_witness_mem_doubleAvoidTop
    {ℱ : Finset (Finset α)} (hmin : IsMinimalCounterexample 5 ℱ) {x y : α}
    (hx : x ∈ criticalSet ℱ) (hy : y ∈ criticalSet ℱ) (hxy : x ≠ y)
    (hnonfull : doubleAvoidTop ℱ x y ≠ groundSet ℱ \ {x, y})
    {p : α} (hpP : p ∈ nonfullMissingSet ℱ x y)
    {z : α} (hzp : z ≠ p)
    (hwit : 2 * matchingFreq ℱ p z + 2 * deficit ℱ z + 1 ≤ matchingCount ℱ p) :
    z ∈ doubleAvoidTop ℱ x y := by
  have hzU : z ∈ groundSet ℱ := hmin.mem_groundSet_of_projection_witness hwit
  rw [← doubleAvoidTop_union_nonfullMissingSet ℱ x y, mem_union] at hzU
  rcases hzU with hzT | hzP
  · exact hzT
  · exfalso
    have heq :=
      hmin.matchingFreq_eq_matchingCount_of_mem_nonfullMissingSet hx hy hxy hnonfull hpP hzP hzp
    omega

end NonfullPairProjection

end Papers.arxiv_2608_25147
