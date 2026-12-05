module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Bilal Ahmad Rather, "The NF-operator and the NF-Numbers of Simplicial Complexes",
   arXiv:2605.30781 (v1), https://arxiv.org/abs/2605.30781. Original paper copyright (c) 2026
   Bilal Ahmad Rather, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensor is implied. See README.md. -/

public import Papers.arxiv_2605_30781.Dumbbell

import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

/-!
# Parameterized NF-Orbit and Exact NF-Number Formula for Dumbbell and Bridge Graphs

This module completes Section 3 of Bilal Ahmad Rather, *"The NF-operator and the NF-Numbers of
Simplicial Complexes"* (`arXiv:2605.30781v1`), constructing the explicit parameterized NF-orbit
complexes for all steps $k \ge 4$ and resolving `\label{conj:nf-dumbbell}`, `\label{tab 1}`, and
`\label{ex:b34}` for all bridge and dumbbell graphs.

## Main declarations

- **Parameterized NF-orbit models and step transitions**:
  `Papers.«arxiv-2605.30781».dumbbellDelta4`,
  `Papers.«arxiv-2605.30781».dumbbellOrbitStep`,
  `Papers.«arxiv-2605.30781».nfOperator_iterate_three_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».nfOperator_dumbbellDelta4`,
  `Papers.«arxiv-2605.30781».nfOperator_dumbbellOrbitStep_succ`,
  `Papers.«arxiv-2605.30781».nfOperator_dumbbellOrbitStep_one`,
  `Papers.«arxiv-2605.30781».iterate_nfOperator_dumbbellGraph_eq_orbitStep`,
  `Papers.«arxiv-2605.30781».iterate_add_two_nfOperator_dumbbellGraph`.
- **Exact NF-number and labeled NF-period outside $(2, 2)$**:
  `Papers.«arxiv-2605.30781».nfNumber_dumbbellGraph`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_dumbbellGraph`.
- **The $(2, 2)$ isomorphism, complete formula, Table 1, and $B_{3,4}$**:
  `Papers.«arxiv-2605.30781».dumbbellTwoTwoIsoPathFour`,
  `Papers.«arxiv-2605.30781».nfNumber_dumbbellGraph_two_two`,
  `Papers.«arxiv-2605.30781».not_nfNumber_dumbbellGraph_two_two_eq_two`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_dumbbellGraph_two_two`,
  `Papers.«arxiv-2605.30781».nfNumber_dumbbellGraph_eq`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_dumbbellGraph_eq`,
  `Papers.«arxiv-2605.30781».bridgeGraph_nfNumber`,
  `Papers.«arxiv-2605.30781».nfNumber_dumbbellGraph_table`,
  `Papers.«arxiv-2605.30781».labeledNFPeriod_dumbbellGraph_table`,
  `Papers.«arxiv-2605.30781».mem_minCoverFinset_dumbbellGraph_three_four_iff`,
  `Papers.«arxiv-2605.30781».nfOperator_edgeComplex_dumbbellGraph_three_four`,
  `Papers.«arxiv-2605.30781».facetFinset_iterate_two_dumbbellGraph_three_four`,
  `Papers.«arxiv-2605.30781».nfNumber_dumbbellGraph_three_four`.

## Source correspondence

Source: `Nf_number_of_simplicial_complex.tex`
(`arXiv:2605.30781v1`, `\label{section 3}`, lines 445–533).
- `\label{conj:nf-dumbbell}` (lines 445–457): `nfNumber_dumbbellGraph`,
  `labeledNFPeriod_dumbbellGraph`, `dumbbellTwoTwoIsoPathFour`,
  `nfNumber_dumbbellGraph_two_two`, `not_nfNumber_dumbbellGraph_two_two_eq_two`,
  `labeledNFPeriod_dumbbellGraph_two_two`, `nfNumber_dumbbellGraph_eq`,
  `labeledNFPeriod_dumbbellGraph_eq`, `bridgeGraph_nfNumber`.
- `\label{tab 1}` (lines 460–473): `nfNumber_dumbbellGraph_table`,
  `labeledNFPeriod_dumbbellGraph_table`.
- `\label{ex:b34}` (lines 521–533): `mem_minCoverFinset_dumbbellGraph_three_four_iff`,
  `nfOperator_edgeComplex_dumbbellGraph_three_four`,
  `facetFinset_iterate_two_dumbbellGraph_three_four`, `nfNumber_dumbbellGraph_three_four`.
-/

public section

namespace Papers.arxiv_2605_30781

attribute [local instance 10] Classical.propDecidable

/-! ### 1. Orbit Models and Block-Counting Helpers -/

section ParameterizedOrbit

/-- Fourth NF-iterate model `Δ₄` of `dumbbellGraph n m`. -/
def dumbbellDelta4 (n m : ℕ) [NeZero n] [NeZero m] : LowerSet (Finset (Fin n ⊕ Fin m)) where
  carrier := {F | F.card ≤ n + m - 3 ∨
    (F.card = n + m - 2 ∧
      ¬((Sum.inl 0 ∉ F ∧ (dumbbellRightBlock n m \ F).card = 1) ∨
        (Sum.inr 0 ∉ F ∧ (dumbbellLeftBlock n m \ F).card = 1)))}
  lower' F G hGF hF := by
    by_cases heq : G = F
    · exact heq ▸ hF
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hGF, heq⟩)
      rcases hF with h1 | ⟨h2, _⟩ <;> exact Or.inl (by omega)

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellDelta4`. -/
lemma dumbbellDelta4_def (n m : ℕ) [NeZero n] [NeZero m] :
    (dumbbellDelta4 n m : Set (Finset (Fin n ⊕ Fin m))) =
      {F | F.card ≤ n + m - 3 ∨
        (F.card = n + m - 2 ∧
          ¬((Sum.inl 0 ∉ F ∧ (dumbbellRightBlock n m \ F).card = 1) ∨
            (Sum.inr 0 ∉ F ∧ (dumbbellLeftBlock n m \ F).card = 1)))} := (rfl)
@[simp, grind =] lemma mem_dumbbellDelta4_iff {n m : ℕ} [NeZero n] [NeZero m]
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ dumbbellDelta4 n m ↔
      F.card ≤ n + m - 3 ∨
        (F.card = n + m - 2 ∧
          ¬((Sum.inl 0 ∉ F ∧ (dumbbellRightBlock n m \ F).card = 1) ∨
            (Sum.inr 0 ∉ F ∧ (dumbbellLeftBlock n m \ F).card = 1))) := Iff.rfl

/-- Parameterized NF-orbit complex `Δ(s)` (`1 ≤ s ≤ n + m - 3`) of `dumbbellGraph n m`. -/
def dumbbellOrbitStep (n m : ℕ) [NeZero n] [NeZero m] (s : ℕ) :
    LowerSet (Finset (Fin n ⊕ Fin m)) where
  carrier := {F |
    let a := (F.filter (·.isLeft)).card
    let b := (F.filter (·.isRight)).card
    a + b ≤ s ∨
      (a + b = s + 1 ∧ a < n ∧ b < m ∧ ¬(Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F)) ∨
      (b = 0 ∧ a ≤ s + 2 ∧ s + 2 ≤ n) ∨
      (a = 0 ∧ b ≤ s + 2 ∧ s + 2 ≤ m)}
  lower' F G hGF hF := by
    have ha := Finset.card_le_card (Finset.filter_subset_filter (·.isLeft) hGF)
    have hb := Finset.card_le_card (Finset.filter_subset_filter (·.isRight) hGF)
    rcases hF with h1 | ⟨h2, han, hbm, hnb⟩ | ⟨hb0, ha2, hn2⟩ | ⟨ha0, hb2, hm2⟩
    · exact Or.inl (by omega)
    · by_cases hle : (G.filter (·.isLeft)).card + (G.filter (·.isRight)).card ≤ s
      · exact Or.inl hle
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega,
          fun ⟨h0L, h0R⟩ ↦ hnb ⟨hGF h0L, hGF h0R⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hn2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hm2⟩))

/-- Definitional formula for `Papers.«arxiv-2605.30781».dumbbellOrbitStep`. -/
lemma dumbbellOrbitStep_def (n m : ℕ) [NeZero n] [NeZero m] (s : ℕ) :
    (dumbbellOrbitStep n m s : Set (Finset (Fin n ⊕ Fin m))) =
      {F |
        let a := (F.filter (·.isLeft)).card
        let b := (F.filter (·.isRight)).card
        a + b ≤ s ∨
          (a + b = s + 1 ∧ a < n ∧ b < m ∧ ¬(Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F)) ∨
          (b = 0 ∧ a ≤ s + 2 ∧ s + 2 ≤ n) ∨
          (a = 0 ∧ b ≤ s + 2 ∧ s + 2 ≤ m)} := (rfl)
@[simp, grind =] lemma mem_dumbbellOrbitStep_iff {n m : ℕ} [NeZero n] [NeZero m] {s : ℕ}
    {F : Finset (Fin n ⊕ Fin m)} :
    F ∈ dumbbellOrbitStep n m s ↔
      (F.filter (·.isLeft)).card + (F.filter (·.isRight)).card ≤ s ∨
        ((F.filter (·.isLeft)).card + (F.filter (·.isRight)).card = s + 1 ∧
          (F.filter (·.isLeft)).card < n ∧ (F.filter (·.isRight)).card < m ∧
          ¬(Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F)) ∨
        ((F.filter (·.isRight)).card = 0 ∧ (F.filter (·.isLeft)).card ≤ s + 2 ∧ s + 2 ≤ n) ∨
        ((F.filter (·.isLeft)).card = 0 ∧ (F.filter (·.isRight)).card ≤ s + 2 ∧ s + 2 ≤ m) :=
  Iff.rfl

private lemma isFinsetFacet_iff_forall_insert {n m : ℕ}
    {Δ : LowerSet (Finset (Fin n ⊕ Fin m))} {H : Finset (Fin n ⊕ Fin m)} :
    IsFinsetFacet Δ H ↔ H ∈ Δ ∧ ∀ v, v ∉ H → insert v H ∉ Δ := by
  rw [isFinsetFacet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmax v hv hins ↦ hv (hmax hins (Finset.subset_insert v H)
    (Finset.mem_insert_self v H)), fun hall G hG hHG x hxG ↦ ?_⟩
  by_contra hxH; exact hall x hxH (Δ.lower (Finset.insert_subset_iff.mpr ⟨hxG, hHG⟩) hG)

private lemma filter_isLeft_eq_inter {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    F.filter (·.isLeft) = F ∩ dumbbellLeftBlock n m := by ext x; cases x <;> simp
private lemma filter_isRight_eq_inter {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    F.filter (·.isRight) = F ∩ dumbbellRightBlock n m := by ext x; cases x <;> simp

private lemma card_filter_isLeft_add_isRight {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (F.filter (·.isLeft)).card + (F.filter (·.isRight)).card = F.card := by
  have hunion : F.filter (·.isLeft) ∪ F.filter (·.isRight) = F := by ext x; cases x <;> simp
  have hdisj : Disjoint (F.filter (·.isLeft)) (F.filter (·.isRight)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; cases x <;> simp at h1 h2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_filter_isLeft_le {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (F.filter (·.isLeft)).card ≤ n := by
  rw [filter_isLeft_eq_inter]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_dumbbellLeftBlock n m)
private lemma card_filter_isRight_le {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (F.filter (·.isRight)).card ≤ m := by
  rw [filter_isRight_eq_inter]
  exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_dumbbellRightBlock n m)

private lemma card_sdiff_leftBlock {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (dumbbellLeftBlock n m \ F).card = n - (F.filter (·.isLeft)).card := by
  have h := Finset.card_sdiff_add_card_inter (dumbbellLeftBlock n m) F
  rw [Finset.inter_comm, ← filter_isLeft_eq_inter, card_dumbbellLeftBlock] at h; omega
private lemma card_sdiff_rightBlock {n m : ℕ} (F : Finset (Fin n ⊕ Fin m)) :
    (dumbbellRightBlock n m \ F).card = m - (F.filter (·.isRight)).card := by
  have h := Finset.card_sdiff_add_card_inter (dumbbellRightBlock n m) F
  rw [Finset.inter_comm, ← filter_isRight_eq_inter, card_dumbbellRightBlock] at h; omega

private lemma card_filter_insert_inl {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)} {i : Fin n}
    (hi : Sum.inl i ∉ F) :
    ((insert (Sum.inl i) F).filter (·.isLeft)).card = (F.filter (·.isLeft)).card + 1 ∧
      ((insert (Sum.inl i) F).filter (·.isRight)).card = (F.filter (·.isRight)).card := by
  simp [Finset.filter_insert, Finset.card_insert_of_notMem, hi]
private lemma card_filter_insert_inr {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)} {j : Fin m}
    (hj : Sum.inr j ∉ F) :
    ((insert (Sum.inr j) F).filter (·.isLeft)).card = (F.filter (·.isLeft)).card ∧
      ((insert (Sum.inr j) F).filter (·.isRight)).card = (F.filter (·.isRight)).card + 1 := by
  simp [Finset.filter_insert, Finset.card_insert_of_notMem, hj]

private lemma exists_inl_sdiff_eq_singleton {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)}
    (hc : (dumbbellLeftBlock n m \ F).card = 1) :
    ∃ i : Fin n, dumbbellLeftBlock n m \ F = {Sum.inl i} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  have hxL : x ∈ dumbbellLeftBlock n m \ F := hx ▸ Finset.mem_singleton_self x
  rcases x with i | _ <;> [exact ⟨i, hx⟩; simp at hxL]
private lemma exists_inr_sdiff_eq_singleton {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)}
    (hc : (dumbbellRightBlock n m \ F).card = 1) :
    ∃ j : Fin m, dumbbellRightBlock n m \ F = {Sum.inr j} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc
  have hyR : y ∈ dumbbellRightBlock n m \ F := hy ▸ Finset.mem_singleton_self y
  rcases y with _ | j <;> [simp at hyR; exact ⟨j, hy⟩]

private lemma inl_mem_of_sdiff_eq_singleton {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)} {i r : Fin n}
    (hx : dumbbellLeftBlock n m \ F = {Sum.inl i}) (hri : r ≠ i) : Sum.inl r ∈ F := by
  by_contra hrF; have hmem : Sum.inl r ∈ dumbbellLeftBlock n m \ F := by simp [hrF]
  rw [hx, Finset.mem_singleton, Sum.inl.injEq] at hmem; exact hri hmem
private lemma inr_mem_of_sdiff_eq_singleton {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)} {j s : Fin m}
    (hy : dumbbellRightBlock n m \ F = {Sum.inr j}) (hsj : s ≠ j) : Sum.inr s ∈ F := by
  by_contra hsF; have hmem : Sum.inr s ∈ dumbbellRightBlock n m \ F := by simp [hsF]
  rw [hy, Finset.mem_singleton, Sum.inr.injEq] at hmem; exact hsj hmem

private lemma sdiff_erase_eq_pair {n m : ℕ} {S F : Finset (Fin n ⊕ Fin m)}
    {x y : Fin n ⊕ Fin m} (hx : S \ F = {x}) (hyS : y ∈ S) :
    S \ F.erase y = {x, y} := by
  ext z; by_cases hzy : z = y
  · subst hzy; simp [hyS]
  · have h := Finset.ext_iff.mp hx z
    simp only [Finset.mem_sdiff, Finset.mem_erase, ne_eq, not_and, Finset.mem_insert,
      Finset.mem_singleton] at h ⊢
    exact ⟨fun ⟨hzS, hzF⟩ ↦ Or.inl (h.mp ⟨hzS, hzF hzy⟩),
      fun hz ↦ ⟨(h.mpr (hz.resolve_right hzy)).1, fun _ ↦ (h.mpr (hz.resolve_right hzy)).2⟩⟩

private lemma inl_mem_of_sdiff_card_zero {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)}
    (hc : (dumbbellLeftBlock n m \ F).card = 0) (r : Fin n) : Sum.inl r ∈ F := by
  by_contra hr; have hmem : Sum.inl r ∈ dumbbellLeftBlock n m \ F := by simp [hr]
  rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem
private lemma inr_mem_of_sdiff_card_zero {n m : ℕ} {F : Finset (Fin n ⊕ Fin m)}
    (hc : (dumbbellRightBlock n m \ F).card = 0) (s : Fin m) : Sum.inr s ∈ F := by
  by_contra hs; have hmem : Sum.inr s ∈ dumbbellRightBlock n m \ F := by simp [hs]
  rw [Finset.card_eq_zero.mp hc] at hmem; exact Finset.notMem_empty _ hmem

private lemma exists_ne_fin {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ i' : Fin k, i' ≠ i := by
  by_cases h : i = ⟨0, by omega⟩
  · exact ⟨⟨1, hk⟩, fun h1 ↦ by simp [h, Fin.ext_iff] at h1⟩
  · exact ⟨⟨0, by omega⟩, Ne.symm h⟩

/-! ### 2. The Four Orbit Transitions and Period Closure -/

/-- Fourth NF-iterate of `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`):
`nfOperator (nfOperator^[3] (edgeComplex (dumbbellGraph n m))) = dumbbellDelta4 n m`. -/
theorem nfOperator_iterate_three_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator (nfOperator^[3] (edgeComplex (dumbbellGraph n m))) = dumbbellDelta4 n m := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_nfOperator_iff, mem_dumbbellDelta4_iff]
  have hfac : ∀ H, H ∈ facetFinset (nfOperator^[3] (edgeComplex (dumbbellGraph n m))) ↔
      ∃ i j, (i = 0 ∨ j = 0) ∧ H = dumbbellCoverSet n m i j :=
    fun _ ↦ mem_facetFinset_iterate_three_dumbbellGraph_iff hn hm
  have hsub_cov : ∀ (i : Fin n) (j : Fin m), (∀ r ≠ i, Sum.inl r ∈ F) →
      (∀ s ≠ j, Sum.inr s ∈ F) → dumbbellCoverSet n m i j ⊆ F := fun i j hi hj z hz ↦ by
    rcases z with r | s <;> [exact hi r (by simpa using hz); exact hj s (by simpa using hz)]
  have hcard_split := card_filter_isLeft_add_isRight F
  have ha_le := card_filter_isLeft_le F; have hb_le := card_filter_isRight_le F
  have hsL := card_sdiff_leftBlock F; have hsR := card_sdiff_rightBlock F
  refine ⟨fun hall ↦ ?_, fun hF H hH hHF ↦ ?_⟩
  · by_cases hle : F.card ≤ n + m - 3
    · exact Or.inl hle
    · by_cases heq : F.card = n + m - 2
      · refine Or.inr ⟨heq, ?_⟩
        rintro (⟨h0L, hcR⟩ | ⟨h0R, hcL⟩)
        · obtain ⟨j, hy⟩ := exists_inr_sdiff_eq_singleton hcR
          obtain ⟨i, hx⟩ := exists_inl_sdiff_eq_singleton (F := F) (by omega)
          have h0mem : Sum.inl 0 ∈ dumbbellLeftBlock n m \ F := by simp [h0L]
          rw [hx, Finset.mem_singleton, Sum.inl.injEq] at h0mem; subst h0mem
          exact hall _ ((hfac _).mpr ⟨0, j, Or.inl rfl, rfl⟩)
            (hsub_cov 0 j (fun _ ↦ inl_mem_of_sdiff_eq_singleton hx)
              (fun _ ↦ inr_mem_of_sdiff_eq_singleton hy))
        · obtain ⟨i, hx⟩ := exists_inl_sdiff_eq_singleton hcL
          obtain ⟨j, hy⟩ := exists_inr_sdiff_eq_singleton (F := F) (by omega)
          have h0mem : Sum.inr 0 ∈ dumbbellRightBlock n m \ F := by simp [h0R]
          rw [hy, Finset.mem_singleton, Sum.inr.injEq] at h0mem; subst h0mem
          exact hall _ ((hfac _).mpr ⟨i, 0, Or.inr rfl, rfl⟩)
            (hsub_cov i 0 (fun _ ↦ inl_mem_of_sdiff_eq_singleton hx)
              (fun _ ↦ inr_mem_of_sdiff_eq_singleton hy))
      · exfalso
        by_cases ha_eq : (F.filter (·.isLeft)).card = n
        · by_cases hb_eq : (F.filter (·.isRight)).card = m
          · exact hall _ ((hfac _).mpr ⟨0, 0, Or.inl rfl, rfl⟩)
              (hsub_cov 0 0 (fun r _ ↦ inl_mem_of_sdiff_card_zero (by omega) r)
                (fun s _ ↦ inr_mem_of_sdiff_card_zero (by omega) s))
          · obtain ⟨j, hy⟩ := exists_inr_sdiff_eq_singleton (F := F) (by omega)
            exact hall _ ((hfac _).mpr ⟨0, j, Or.inl rfl, rfl⟩)
              (hsub_cov 0 j (fun r _ ↦ inl_mem_of_sdiff_card_zero (by omega) r)
                (fun _ ↦ inr_mem_of_sdiff_eq_singleton hy))
        · obtain ⟨i, hx⟩ := exists_inl_sdiff_eq_singleton (F := F) (by omega)
          exact hall _ ((hfac _).mpr ⟨i, 0, Or.inr rfl, rfl⟩)
            (hsub_cov i 0 (fun _ ↦ inl_mem_of_sdiff_eq_singleton hx)
              (fun s _ ↦ inr_mem_of_sdiff_card_zero (by omega) s))
  · obtain ⟨i, j, hij, rfl⟩ := (hfac H).mp hH
    have hcardC := card_dumbbellCoverSet n m i j
    rcases hF with hle | ⟨heq, hnot⟩
    · have := Finset.card_le_card hHF; omega
    · have hEqF : dumbbellCoverSet n m i j = F := Finset.eq_of_subset_of_card_le hHF (by omega)
      subst hEqF; rcases hij with rfl | rfl
      · refine hnot (Or.inl ⟨by simp, ?_⟩)
        have hsub : dumbbellRightBlock n m \ dumbbellCoverSet n m 0 j = {Sum.inr j} := by
          ext z; cases z <;> simp [eq_comm]
        rw [hsub]; simp
      · refine hnot (Or.inr ⟨by simp, ?_⟩)
        have hsub : dumbbellLeftBlock n m \ dumbbellCoverSet n m i 0 = {Sum.inl i} := by
          ext z; cases z <;> simp [eq_comm]
        rw [hsub]; simp

private lemma isFinsetFacet_dumbbellDelta4_iff {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) {H : Finset (Fin n ⊕ Fin m)} :
    IsFinsetFacet (dumbbellDelta4 n m) H ↔ H.card = n + m - 2 ∧ H ∈ dumbbellDelta4 n m := by
  rw [isFinsetFacet_iff_forall_insert]
  refine ⟨fun ⟨hH, hall⟩ ↦ ⟨?_, hH⟩, fun ⟨hcard, hH⟩ ↦ ⟨hH, fun v hv hins ↦ ?_⟩⟩
  · rcases hH with hle | ⟨heq, _⟩
    · exfalso
      by_cases hlt : H.card ≤ n + m - 4
      · have hpos : 0 < (Finset.univ \ H).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
            Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hvH : v ∉ H := (Finset.mem_sdiff.mp hv).2
        exact hall v hvH (mem_dumbbellDelta4_iff.mpr (Or.inl
          (by rw [Finset.card_insert_of_notMem hvH]; omega)))
      · have hsplit := card_filter_isLeft_add_isRight H
        have ha_le := card_filter_isLeft_le H; have hb_le := card_filter_isRight_le H
        have hsL := card_sdiff_leftBlock H; have hsR := card_sdiff_rightBlock H
        by_cases hL1 : (dumbbellLeftBlock n m \ H).card = 1 ∨
            (dumbbellLeftBlock n m \ H).card = 3
        · obtain ⟨x, hx⟩ : (dumbbellLeftBlock n m \ H).Nonempty := Finset.card_pos.mp (by omega)
          rcases x with i | _; swap; · simp at hx
          have hiH : Sum.inl i ∉ H := (Finset.mem_sdiff.mp hx).2
          have hc := card_filter_insert_inl hiH
          have hsL' := card_sdiff_leftBlock (insert (Sum.inl i) H)
          have hsR' := card_sdiff_rightBlock (insert (Sum.inl i) H)
          exact hall (Sum.inl i) hiH (mem_dumbbellDelta4_iff.mpr (Or.inr
            ⟨by rw [Finset.card_insert_of_notMem hiH]; omega, by omega⟩))
        · obtain ⟨y, hy⟩ : (dumbbellRightBlock n m \ H).Nonempty := Finset.card_pos.mp (by omega)
          rcases y with _ | j; · simp at hy
          have hjH : Sum.inr j ∉ H := (Finset.mem_sdiff.mp hy).2
          have hc := card_filter_insert_inr hjH
          have hsL' := card_sdiff_leftBlock (insert (Sum.inr j) H)
          have hsR' := card_sdiff_rightBlock (insert (Sum.inr j) H)
          exact hall (Sum.inr j) hjH (mem_dumbbellDelta4_iff.mpr (Or.inr
            ⟨by rw [Finset.card_insert_of_notMem hjH]; omega, by omega⟩))
    · exact heq
  · rw [mem_dumbbellDelta4_iff, Finset.card_insert_of_notMem hv] at hins; omega

/-- Fifth NF-iterate of `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`):
`nfOperator (dumbbellDelta4 n m) = dumbbellOrbitStep n m (n + m - 3)`. -/
theorem nfOperator_dumbbellDelta4 {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator (dumbbellDelta4 n m) = dumbbellOrbitStep n m (n + m - 3) := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_nfOperator_iff, mem_dumbbellOrbitStep_iff]
  have hsplit := card_filter_isLeft_add_isRight F
  have ha_le := card_filter_isLeft_le F; have hb_le := card_filter_isRight_le F
  have hsL := card_sdiff_leftBlock F; have hsR := card_sdiff_rightBlock F
  refine ⟨fun hall ↦ ?_, fun hF H hH hHF ↦ ?_⟩
  · by_cases hle : F.card ≤ n + m - 3
    · exact Or.inl (by omega)
    · by_cases heq : F.card = n + m - 2
      · have hnotD4 : F ∉ dumbbellDelta4 n m := fun hmem ↦
          hall F (mem_facetFinset_iff.mpr
            ((isFinsetFacet_dumbbellDelta4_iff hn hm).mpr ⟨heq, hmem⟩)) Finset.Subset.rfl
        rw [mem_dumbbellDelta4_iff] at hnotD4; push Not at hnotD4
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by tauto⟩)
      · exfalso
        by_cases hfull : F.card = n + m
        · have hFuniv : F = Finset.univ := Finset.eq_univ_of_card F
            (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)
          let H₀ := dumbbellCoverSet n m ⟨1, hn⟩ ⟨1, hm⟩
          have hH₀_mem : H₀ ∈ dumbbellDelta4 n m := by
            rw [mem_dumbbellDelta4_iff]; refine Or.inr ⟨card_dumbbellCoverSet n m _ _, ?_⟩
            have h0L : Sum.inl (0 : Fin n) ∈ H₀ := by simp [H₀, Fin.ext_iff]
            have h0R : Sum.inr (0 : Fin m) ∈ H₀ := by simp [H₀, Fin.ext_iff]
            tauto
          exact hall H₀ (mem_facetFinset_iff.mpr ((isFinsetFacet_dumbbellDelta4_iff hn hm).mpr
            ⟨card_dumbbellCoverSet n m _ _, hH₀_mem⟩)) (hFuniv ▸ Finset.subset_univ _)
        · have hcard1 : F.card = n + m - 1 := by
            have hleU := F.card_le_univ
            rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hleU; omega
          by_cases hcL1 : (dumbbellLeftBlock n m \ F).card = 1
          · obtain ⟨i, hx⟩ := exists_inl_sdiff_eq_singleton hcL1
            obtain ⟨i', hii'⟩ := exists_ne_fin hn i
            have hi'F := inl_mem_of_sdiff_eq_singleton hx hii'
            let H₀ := F.erase (Sum.inl i')
            have hH₀_card : H₀.card = n + m - 2 := by rw [Finset.card_erase_of_mem hi'F]; omega
            have hsL0 : (dumbbellLeftBlock n m \ H₀).card = 2 := by
              rw [sdiff_erase_eq_pair hx (by simp), Finset.card_pair (by simpa using hii'.symm)]
            have hsplit0 := card_filter_isLeft_add_isRight H₀
            have hsL0' := card_sdiff_leftBlock H₀; have hsR0' := card_sdiff_rightBlock H₀
            have hb0_le := card_filter_isRight_le H₀
            exact hall H₀ (mem_facetFinset_iff.mpr ((isFinsetFacet_dumbbellDelta4_iff hn hm).mpr
              ⟨hH₀_card, mem_dumbbellDelta4_iff.mpr (Or.inr ⟨hH₀_card, by omega⟩)⟩))
              (Finset.erase_subset _ F)
          · obtain ⟨j, hy⟩ := exists_inr_sdiff_eq_singleton (F := F) (by omega)
            obtain ⟨j', hjj'⟩ := exists_ne_fin hm j
            have hj'F := inr_mem_of_sdiff_eq_singleton hy hjj'
            let H₀ := F.erase (Sum.inr j')
            have hH₀_card : H₀.card = n + m - 2 := by rw [Finset.card_erase_of_mem hj'F]; omega
            have hsR0 : (dumbbellRightBlock n m \ H₀).card = 2 := by
              rw [sdiff_erase_eq_pair hy (by simp), Finset.card_pair (by simpa using hjj'.symm)]
            have hsplit0 := card_filter_isLeft_add_isRight H₀
            have hsL0' := card_sdiff_leftBlock H₀; have hsR0' := card_sdiff_rightBlock H₀
            have ha0_le := card_filter_isLeft_le H₀
            exact hall H₀ (mem_facetFinset_iff.mpr ((isFinsetFacet_dumbbellDelta4_iff hn hm).mpr
              ⟨hH₀_card, mem_dumbbellDelta4_iff.mpr (Or.inr ⟨hH₀_card, by omega⟩)⟩))
              (Finset.erase_subset _ F)
  · obtain ⟨hHcard, hHmem⟩ := (isFinsetFacet_dumbbellDelta4_iff hn hm).mp
      (mem_facetFinset_iff.mp hH)
    have hcard_le := Finset.card_le_card hHF
    rcases hF with h1 | ⟨h2, han, hbm, hnb⟩ | ⟨_, _, hn2⟩ | ⟨_, _, hm2⟩
    · omega
    · have hEq : H = F := Finset.eq_of_subset_of_card_le hHF (by omega)
      subst hEq
      rcases mem_dumbbellDelta4_iff.mp hHmem with hle | ⟨_, hnot⟩
      · omega
      · exact hnot ((not_and_or.mp hnb).imp (fun h0L ↦ ⟨h0L, by omega⟩)
          (fun h0R ↦ ⟨h0R, by omega⟩))
    · omega
    · omega

private lemma exists_mem_erase_of_two_le_card {n m : ℕ} {S : Finset (Fin n ⊕ Fin m)}
    (hc : 2 ≤ S.card) (z : Fin n ⊕ Fin m) : ∃ x ∈ S, x ≠ z := by
  have hpos : 0 < (S.erase z).card := by
    by_cases hz : z ∈ S
    · rw [Finset.card_erase_of_mem hz]; omega
    · rw [Finset.erase_eq_of_notMem hz]; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  exact ⟨x, (Finset.mem_erase.mp hx).2, (Finset.mem_erase.mp hx).1⟩

private lemma isFinsetFacet_dumbbellOrbitStep_iff {n m t : ℕ} [NeZero n] [NeZero m]
    (ht1 : 1 ≤ t) (ht : t ≤ n + m - 3) {H : Finset (Fin n ⊕ Fin m)} :
    IsFinsetFacet (dumbbellOrbitStep n m t) H ↔
      ((H.filter (·.isRight)).card = 0 ∧ (H.filter (·.isLeft)).card = t + 2 ∧ t + 2 ≤ n) ∨
      ((H.filter (·.isLeft)).card = 0 ∧ (H.filter (·.isRight)).card = t + 2 ∧ t + 2 ≤ m) ∨
      ((H.filter (·.isLeft)).card + (H.filter (·.isRight)).card = t + 1 ∧
        1 ≤ (H.filter (·.isLeft)).card ∧ (H.filter (·.isLeft)).card < n ∧
        1 ≤ (H.filter (·.isRight)).card ∧ (H.filter (·.isRight)).card < m ∧
        ¬(Sum.inl 0 ∈ H ∧ Sum.inr 0 ∈ H)) ∨
      ((H.filter (·.isLeft)).card + (H.filter (·.isRight)).card = t ∧
        Sum.inl 0 ∈ H ∧ Sum.inr 0 ∈ H) ∨
      ((H.filter (·.isLeft)).card + (H.filter (·.isRight)).card = t ∧
        ((H.filter (·.isLeft)).card = n ∨ (H.filter (·.isRight)).card = m)) := by
  rw [isFinsetFacet_iff_forall_insert]
  have hsplit := card_filter_isLeft_add_isRight H
  have ha_le := card_filter_isLeft_le H; have hb_le := card_filter_isRight_le H
  have hsL := card_sdiff_leftBlock H; have hsR := card_sdiff_rightBlock H
  have hextL : (dumbbellLeftBlock n m \ H).Nonempty →
      ((H.filter (·.isRight)).card = 0 ∧ (H.filter (·.isLeft)).card + 1 ≤ t + 2 ∧ t + 2 ≤ n) →
      (∀ v, v ∉ H → insert v H ∉ dumbbellOrbitStep n m t) → False :=
    fun ⟨x, hx⟩ ⟨hb0, ha', hn2⟩ hall ↦ by
      rcases x with i | _; swap; · simp at hx
      have hiH := (Finset.mem_sdiff.mp hx).2; have hc := card_filter_insert_inl hiH
      exact hall (Sum.inl i) hiH (mem_dumbbellOrbitStep_iff.mpr
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hn2⟩))))
  have hextR : (dumbbellRightBlock n m \ H).Nonempty →
      ((H.filter (·.isLeft)).card = 0 ∧ (H.filter (·.isRight)).card + 1 ≤ t + 2 ∧ t + 2 ≤ m) →
      (∀ v, v ∉ H → insert v H ∉ dumbbellOrbitStep n m t) → False :=
    fun ⟨y, hy⟩ ⟨ha0, hb', hm2⟩ hall ↦ by
      rcases y with _ | j; · simp at hy
      have hjH := (Finset.mem_sdiff.mp hy).2; have hc := card_filter_insert_inr hjH
      exact hall (Sum.inr j) hjH (mem_dumbbellOrbitStep_iff.mpr
        (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hm2⟩))))
  refine ⟨fun ⟨hmem, hall⟩ ↦ ?_, fun hfac ↦ ⟨?_, fun v hv hins ↦ ?_⟩⟩
  · rcases mem_dumbbellOrbitStep_iff.mp hmem with
      hle | ⟨heq1, han, hbm, hnb⟩ | ⟨hb0, ha2, hn2⟩ | ⟨ha0, hb2, hm2⟩
    · by_cases hlt : (H.filter (·.isLeft)).card + (H.filter (·.isRight)).card < t
      · exfalso
        have hpos : 0 < (Finset.univ \ H).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ H), Finset.card_univ,
            Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        have hvH := (Finset.mem_sdiff.mp hv).2
        refine hall v hvH (mem_dumbbellOrbitStep_iff.mpr (Or.inl ?_))
        rw [card_filter_isLeft_add_isRight, Finset.card_insert_of_notMem hvH]; omega
      · have heqt : (H.filter (·.isLeft)).card + (H.filter (·.isRight)).card = t := by omega
        by_cases hboth : Sum.inl 0 ∈ H ∧ Sum.inr 0 ∈ H
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heqt, hboth⟩)))
        · by_cases hfull : (H.filter (·.isLeft)).card = n ∨ (H.filter (·.isRight)).card = m
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨heqt, hfull⟩)))
          · exfalso
            by_cases hcL2 : 2 ≤ (dumbbellLeftBlock n m \ H).card
            · obtain ⟨x, hx, hxne⟩ := exists_mem_erase_of_two_le_card hcL2 (Sum.inl 0)
              have hxS := Finset.mem_sdiff.mp hx
              rcases x with i | _; swap; · simp at hxS
              have hc := card_filter_insert_inl hxS.2
              refine hall (Sum.inl i) hxS.2 (mem_dumbbellOrbitStep_iff.mpr
                (Or.inr (Or.inl ⟨by omega, by omega, by omega, fun ⟨h0L, h0R⟩ ↦ hboth ⟨?_, ?_⟩⟩)))
              · exact (Finset.mem_insert.mp h0L).resolve_left (Ne.symm hxne)
              · exact (Finset.mem_insert.mp h0R).resolve_left (by simp)
            · obtain ⟨y, hy, hyne⟩ := exists_mem_erase_of_two_le_card
                (S := dumbbellRightBlock n m \ H) (by omega) (Sum.inr 0)
              have hyS := Finset.mem_sdiff.mp hy
              rcases y with _ | j; · simp at hyS
              have hc := card_filter_insert_inr hyS.2
              refine hall (Sum.inr j) hyS.2 (mem_dumbbellOrbitStep_iff.mpr
                (Or.inr (Or.inl ⟨by omega, by omega, by omega, fun ⟨h0L, h0R⟩ ↦ hboth ⟨?_, ?_⟩⟩)))
              · exact (Finset.mem_insert.mp h0L).resolve_left (by simp)
              · exact (Finset.mem_insert.mp h0R).resolve_left (Ne.symm hyne)
    · by_cases hb0 : (H.filter (·.isRight)).card = 0
      · exact (hextL (Finset.card_pos.mp (by omega)) ⟨hb0, by omega, by omega⟩ hall).elim
      · by_cases ha0 : (H.filter (·.isLeft)).card = 0
        · exact (hextR (Finset.card_pos.mp (by omega)) ⟨ha0, by omega, by omega⟩ hall).elim
        · exact Or.inr (Or.inr (Or.inl ⟨heq1, by omega, han, by omega, hbm, hnb⟩))
    · by_cases ha_eq : (H.filter (·.isLeft)).card = t + 2
      · exact Or.inl ⟨hb0, ha_eq, hn2⟩
      · exact (hextL (Finset.card_pos.mp (by omega)) ⟨hb0, by omega, hn2⟩ hall).elim
    · by_cases hb_eq : (H.filter (·.isRight)).card = t + 2
      · exact Or.inr (Or.inl ⟨ha0, hb_eq, hm2⟩)
      · exact (hextR (Finset.card_pos.mp (by omega)) ⟨ha0, by omega, hm2⟩ hall).elim
  · rw [mem_dumbbellOrbitStep_iff]
    rcases hfac with ⟨hb0, ha2, hn2⟩ | ⟨ha0, hb2, hm2⟩ | ⟨h1, _, han, _, hbm, hnb⟩ |
      ⟨h0, _⟩ | ⟨h0, _⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hb0, by omega, hn2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha0, by omega, hm2⟩))
    · exact Or.inr (Or.inl ⟨h1, han, hbm, hnb⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rw [mem_dumbbellOrbitStep_iff] at hins
    have hn_pos : 1 ≤ n := NeZero.one_le; have hm_pos : 1 ≤ m := NeZero.one_le
    have hcard_ins : (((insert v H).filter (·.isLeft)).card = (H.filter (·.isLeft)).card + 1 ∧
        ((insert v H).filter (·.isRight)).card = (H.filter (·.isRight)).card ∧
        (H.filter (·.isLeft)).card < n) ∨
      (((insert v H).filter (·.isLeft)).card = (H.filter (·.isLeft)).card ∧
        ((insert v H).filter (·.isRight)).card = (H.filter (·.isRight)).card + 1 ∧
        (H.filter (·.isRight)).card < m) := by
      rcases v with i | j
      · obtain ⟨hcL, hcR⟩ := card_filter_insert_inl hv
        have := card_filter_isLeft_le (insert (Sum.inl i) H); exact Or.inl ⟨hcL, hcR, by omega⟩
      · obtain ⟨hcL, hcR⟩ := card_filter_insert_inr hv
        have := card_filter_isRight_le (insert (Sum.inr j) H); exact Or.inr ⟨hcL, hcR, by omega⟩
    rcases hfac with ⟨hb0, ha2, _⟩ | ⟨ha0, hb2, _⟩ | ⟨h1, ha1, _, hb1, _, _⟩ |
      ⟨h0, h0L, h0R⟩ | ⟨h0, ha_n | hb_m⟩
    · omega
    · omega
    · omega
    · have : 1 ≤ (H.filter (·.isLeft)).card := Finset.card_pos.mpr ⟨Sum.inl 0, by simp [h0L]⟩
      have : 1 ≤ (H.filter (·.isRight)).card := Finset.card_pos.mpr ⟨Sum.inr 0, by simp [h0R]⟩
      have hb' : Sum.inl 0 ∈ insert v H ∧ Sum.inr 0 ∈ insert v H :=
        ⟨Finset.mem_insert_of_mem h0L, Finset.mem_insert_of_mem h0R⟩
      rcases hins with _ | ⟨_, _, _, hnb'⟩ | _ | _ <;> [omega; exact hnb' hb'; omega; omega]
    · omega
    · omega

private lemma exists_subset_with_block_cards {n m a' b' : ℕ} {F : Finset (Fin n ⊕ Fin m)}
    (ha' : a' ≤ (F.filter (·.isLeft)).card) (hb' : b' ≤ (F.filter (·.isRight)).card) :
    ∃ H ⊆ F, (H.filter (·.isLeft)).card = a' ∧ (H.filter (·.isRight)).card = b' := by
  obtain ⟨A', hA', hA'c⟩ := Finset.exists_subset_card_eq ha'
  obtain ⟨B', hB', hB'c⟩ := Finset.exists_subset_card_eq hb'
  refine ⟨A' ∪ B', Finset.union_subset (hA'.trans (Finset.filter_subset _ F))
    (hB'.trans (Finset.filter_subset _ F)), ?_, ?_⟩
  · have hEq : (A' ∪ B').filter (·.isLeft) = A' := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hx, hL⟩ ↦ hx.elim id fun hxB ↦ ?_,
        fun hxA ↦ ⟨Or.inl hxA, (Finset.mem_filter.mp (hA' hxA)).2⟩⟩
      have hR := (Finset.mem_filter.mp (hB' hxB)).2; cases x <;> simp at hL hR
    rw [hEq, hA'c]
  · have hEq : (A' ∪ B').filter (·.isRight) = B' := by
      ext x; simp only [Finset.mem_filter, Finset.mem_union]
      refine ⟨fun ⟨hx, hR⟩ ↦ hx.elim (fun hxA ↦ ?_) id,
        fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_filter.mp (hB' hxB)).2⟩⟩
      have hL := (Finset.mem_filter.mp (hA' hxA)).2; cases x <;> simp at hL hR
    rw [hEq, hB'c]

private lemma exists_superset_subset_card_eq {V : Type*}
    {S₀ F : Finset V} {k : ℕ} (hSF : S₀ ⊆ F) (h0k : S₀.card ≤ k) (hkF : k ≤ F.card) :
    ∃ H, S₀ ⊆ H ∧ H ⊆ F ∧ H.card = k := by
  classical
  have hc : k - S₀.card ≤ (F \ S₀).card := by rw [Finset.card_sdiff_of_subset hSF]; omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hc
  have hdisj : Disjoint S₀ T :=
    Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hxS
  exact ⟨S₀ ∪ T, Finset.subset_union_left, Finset.union_subset hSF (hT.trans Finset.sdiff_subset),
    by rw [Finset.card_union_of_disjoint hdisj, hTc]; omega⟩

/-- Downward parameter step in the NF-orbit of `dumbbellGraph n m`: for `1 ≤ s` and
`s + 1 ≤ n + m - 3`, `nfOperator (dumbbellOrbitStep n m (s + 1)) = dumbbellOrbitStep n m s`. -/
theorem nfOperator_dumbbellOrbitStep_succ {n m s : ℕ} [NeZero n] [NeZero m]
    (hs1 : 1 ≤ s) (hs : s + 1 ≤ n + m - 3) :
    nfOperator (dumbbellOrbitStep n m (s + 1)) = dumbbellOrbitStep n m s := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_nfOperator_iff, mem_dumbbellOrbitStep_iff]
  have hfac_iff : ∀ H, H ∈ facetFinset (dumbbellOrbitStep n m (s + 1)) ↔ _ :=
    fun H ↦ mem_facetFinset_iff.trans (isFinsetFacet_dumbbellOrbitStep_iff (by omega) hs)
  have hsplit := card_filter_isLeft_add_isRight F
  have ha_le := card_filter_isLeft_le F; have hb_le := card_filter_isRight_le F
  have hn_pos : 1 ≤ n := NeZero.one_le; have hm_pos : 1 ≤ m := NeZero.one_le
  refine ⟨fun hall ↦ ?_, fun hF H hH hHF ↦ ?_⟩
  · have hno_a3 : ¬(s + 3 ≤ (F.filter (·.isLeft)).card) := fun h ↦ by
      obtain ⟨H, hHF, haH, hbH⟩ := exists_subset_with_block_cards h (Nat.zero_le _)
      exact hall H ((hfac_iff H).mpr (Or.inl ⟨hbH, haH, by omega⟩)) hHF
    have hno_b3 : ¬(s + 3 ≤ (F.filter (·.isRight)).card) := fun h ↦ by
      obtain ⟨H, hHF, haH, hbH⟩ := exists_subset_with_block_cards (Nat.zero_le _) h
      exact hall H ((hfac_iff H).mpr (Or.inr (Or.inl ⟨haH, hbH, by omega⟩))) hHF
    have hno_both : ¬(s + 1 ≤ F.card ∧ Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F) := fun ⟨hc, h0L, h0R⟩ ↦ by
      have hsub0 : ({Sum.inl 0, Sum.inr 0} : Finset _) ⊆ F :=
        Finset.insert_subset_iff.mpr ⟨h0L, Finset.singleton_subset_iff.mpr h0R⟩
      obtain ⟨H, h0H, hHF, hHc⟩ := exists_superset_subset_card_eq hsub0
        (by rw [Finset.card_pair (by simp)]; omega) hc
      exact hall H ((hfac_iff H).mpr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(card_filter_isLeft_add_isRight H).trans hHc, h0H (Finset.mem_insert_self _ _),
          h0H (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩))))) hHF
    have hno_fullL : ¬(s + 1 ≤ F.card ∧ (F.filter (·.isLeft)).card = n ∧ n ≤ s + 1) :=
      fun ⟨hc, ha_eq, hn_le⟩ ↦ by
        have hsubL : dumbbellLeftBlock n m ⊆ F := fun x hx ↦ by
          rcases x with r | _ <;> [exact inl_mem_of_sdiff_card_zero
            (by have := card_sdiff_leftBlock F; omega) r; simp at hx]
        obtain ⟨H, hLH, hHF, hHc⟩ := exists_superset_subset_card_eq hsubL
          (by rw [card_dumbbellLeftBlock]; exact hn_le) hc
        have haH : (H.filter (·.isLeft)).card = n := le_antisymm (card_filter_isLeft_le H)
          (by rw [filter_isLeft_eq_inter, Finset.inter_eq_right.mpr hLH, card_dumbbellLeftBlock])
        exact hall H ((hfac_iff H).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨(card_filter_isLeft_add_isRight H).trans hHc, Or.inl haH⟩))))) hHF
    have hno_fullR : ¬(s + 1 ≤ F.card ∧ (F.filter (·.isRight)).card = m ∧ m ≤ s + 1) :=
      fun ⟨hc, hb_eq, hm_le⟩ ↦ by
        have hsubR : dumbbellRightBlock n m ⊆ F := fun y hy ↦ by
          rcases y with _ | r <;> [simp at hy; exact inr_mem_of_sdiff_card_zero
            (by have := card_sdiff_rightBlock F; omega) r]
        obtain ⟨H, hRH, hHF, hHc⟩ := exists_superset_subset_card_eq hsubR
          (by rw [card_dumbbellRightBlock]; exact hm_le) hc
        have hbH : (H.filter (·.isRight)).card = m := le_antisymm (card_filter_isRight_le H)
          (by rw [filter_isRight_eq_inter, Finset.inter_eq_right.mpr hRH, card_dumbbellRightBlock])
        exact hall H ((hfac_iff H).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨(card_filter_isLeft_add_isRight H).trans hHc, Or.inr hbH⟩))))) hHF
    have hno_mix : ¬(s + 2 ≤ F.card ∧ 1 ≤ (F.filter (·.isLeft)).card ∧
        1 ≤ (F.filter (·.isRight)).card) := fun ⟨hc, ha1, hb1⟩ ↦ by
      have hnb : ¬(Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F) := fun hb ↦ hno_both ⟨by omega, hb⟩
      let a' := min (min (F.filter (·.isLeft)).card (n - 1)) (s + 1)
      let b' := s + 2 - a'
      have ha'b' : a' ≤ (F.filter (·.isLeft)).card ∧ b' ≤ (F.filter (·.isRight)).card ∧
          a' + b' = s + 2 ∧ 1 ≤ a' ∧ a' < n ∧ 1 ≤ b' ∧ b' < m := by omega
      obtain ⟨H, hHF, haH, hbH⟩ := exists_subset_with_block_cards ha'b'.1 ha'b'.2.1
      exact hall H ((hfac_iff H).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega,
        by omega, by omega, fun ⟨h0L, h0R⟩ ↦ hnb ⟨hHF h0L, hHF h0R⟩⟩)))) hHF
    by_cases hle : (F.filter (·.isLeft)).card + (F.filter (·.isRight)).card ≤ s
    · exact Or.inl hle
    · by_cases heq1 : (F.filter (·.isLeft)).card + (F.filter (·.isRight)).card = s + 1
      · exact Or.inr (Or.inl ⟨heq1, by omega, by omega, fun hb ↦ hno_both ⟨by omega, hb⟩⟩)
      · by_cases hb0 : (F.filter (·.isRight)).card = 0
        · exact Or.inr (Or.inr (Or.inl ⟨hb0, by omega, by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  · have ha_sub := Finset.card_le_card (Finset.filter_subset_filter (·.isLeft) hHF)
    have hb_sub := Finset.card_le_card (Finset.filter_subset_filter (·.isRight) hHF)
    rcases (hfac_iff H).mp hH with ⟨hb0, ha3, _⟩ | ⟨ha0, hb3, _⟩ | ⟨h2, ha1, _, hb1, _, _⟩ |
      ⟨h1, h0L, h0R⟩ | ⟨h1, ha_n | hb_m⟩
    · omega
    · omega
    · omega
    · have hbothF : Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F := ⟨hHF h0L, hHF h0R⟩
      have : 1 ≤ (H.filter (·.isLeft)).card := Finset.card_pos.mpr ⟨Sum.inl 0, by simp [h0L]⟩
      have : 1 ≤ (H.filter (·.isRight)).card := Finset.card_pos.mpr ⟨Sum.inr 0, by simp [h0R]⟩
      rcases hF with _ | ⟨_, _, _, hnb⟩ | _ | _ <;> [omega; exact hnb hbothF; omega; omega]
    · omega
    · omega

/-- Final NF-orbit step returning to `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`):
`nfOperator (dumbbellOrbitStep n m 1) = edgeComplex (dumbbellGraph n m)`. -/
theorem nfOperator_dumbbellOrbitStep_one {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator (dumbbellOrbitStep n m 1) = edgeComplex (dumbbellGraph n m) := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_nfOperator_iff, mem_edgeComplex_iff]
  have hfac_iff : ∀ H, H ∈ facetFinset (dumbbellOrbitStep n m 1) ↔ _ :=
    fun H ↦ mem_facetFinset_iff.trans (isFinsetFacet_dumbbellOrbitStep_iff le_rfl (by omega))
  have hsplit := card_filter_isLeft_add_isRight F
  have ha_le := card_filter_isLeft_le F; have hb_le := card_filter_isRight_le F
  refine ⟨fun hall ↦ ?_, fun ⟨u, v, hadj, hFuv⟩ H hH hHF ↦ ?_⟩
  · have ha2 : (F.filter (·.isLeft)).card ≤ 2 := by
      by_contra h; push Not at h
      obtain ⟨H, hHF, haH, hbH⟩ := exists_subset_with_block_cards h (Nat.zero_le _)
      exact hall H ((hfac_iff H).mpr (Or.inl ⟨hbH, haH, by omega⟩)) hHF
    have hb2 : (F.filter (·.isRight)).card ≤ 2 := by
      by_contra h; push Not at h
      obtain ⟨H, hHF, haH, hbH⟩ := exists_subset_with_block_cards (Nat.zero_le _) h
      exact hall H ((hfac_iff H).mpr (Or.inr (Or.inl ⟨haH, hbH, by omega⟩))) hHF
    by_cases hb0 : (F.filter (·.isRight)).card = 0
    · have hFL : F ⊆ dumbbellLeftBlock n m := fun x hx ↦ by
        rcases x with i | j <;> [simp; skip]
        have hm' : Sum.inr j ∈ F.filter (·.isRight) := by simp [hx]
        exact (Finset.notMem_empty _ (Finset.card_eq_zero.mp hb0 ▸ hm')).elim
      obtain ⟨H, hFH, hHL, hHc⟩ := exists_superset_subset_card_eq (k := 2) hFL (by omega)
        (by rw [card_dumbbellLeftBlock]; exact hn)
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hHc
      have hxL := hHL (Finset.mem_insert_self x {y})
      have hyL := hHL (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases x with i | _; swap; · simp at hxL
      rcases y with i' | _; swap; · simp at hyL
      exact ⟨Sum.inl i, Sum.inl i', by simpa using hxy, fun z hz ↦ by simpa using hFH hz⟩
    · by_cases ha0 : (F.filter (·.isLeft)).card = 0
      · have hFR : F ⊆ dumbbellRightBlock n m := fun x hx ↦ by
          rcases x with i | j <;> [skip; simp]
          have hm' : Sum.inl i ∈ F.filter (·.isLeft) := by simp [hx]
          exact (Finset.notMem_empty _ (Finset.card_eq_zero.mp ha0 ▸ hm')).elim
        obtain ⟨H, hFH, hHR, hHc⟩ := exists_superset_subset_card_eq (k := 2) hFR (by omega)
          (by rw [card_dumbbellRightBlock]; exact hm)
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hHc
        have hxR := hHR (Finset.mem_insert_self x {y})
        have hyR := hHR (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        rcases x with _ | j; · simp at hxR
        rcases y with _ | j'; · simp at hyR
        exact ⟨Sum.inr j, Sum.inr j', by simpa using hxy, fun z hz ↦ by simpa using hFH hz⟩
      · refine ⟨Sum.inl 0, Sum.inr 0, by simp, fun z hz ↦ ?_⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
        have hxF := Finset.mem_filter.mp hx; have hyF := Finset.mem_filter.mp hy
        rcases x with i₀ | _; swap; · simp at hxF
        rcases y with _ | j₀; · simp at hyF
        have hpair : ∀ (i : Fin n) (j : Fin m), Sum.inl i ∈ F → Sum.inr j ∈ F →
            i = 0 ∧ j = 0 := fun i j hiF hjF ↦ by
          by_contra hij
          let H : Finset (Fin n ⊕ Fin m) := {Sum.inl i, Sum.inr j}
          have haH : (H.filter (·.isLeft)).card = 1 := by
            have : H.filter (·.isLeft) = {Sum.inl i} := by ext w; cases w <;> simp [H]
            rw [this]; simp
          have hbH : (H.filter (·.isRight)).card = 1 := by
            have : H.filter (·.isRight) = {Sum.inr j} := by ext w; cases w <;> simp [H]
            rw [this]; simp
          refine hall H ((hfac_iff H).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hn,
            by omega, hm, fun ⟨h0L, h0R⟩ ↦ hij ⟨?_, ?_⟩⟩))))
            (Finset.insert_subset_iff.mpr ⟨hiF, Finset.singleton_subset_iff.mpr hjF⟩)
          · exact (by simpa [H] using h0L : (0 : Fin n) = i).symm
          · exact (by simpa [H] using h0R : (0 : Fin m) = j).symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases z with i | j
        · exact Or.inl (congrArg (Sum.inl (β := Fin m)) (hpair i j₀ hz hyF.1).1)
        · exact Or.inr (congrArg (Sum.inr (α := Fin n)) (hpair i₀ j hxF.1 hz).2)
  · have hHuv : H ⊆ ({u, v} : Finset (Fin n ⊕ Fin m)) :=
      fun z hz ↦ by simpa using hFuv (hHF hz)
    have haH_le := card_filter_isLeft_le H; have hbH_le := card_filter_isRight_le H
    have hsplitH := card_filter_isLeft_add_isRight H
    have hcardH : H.card ≤ 2 := (Finset.card_le_card hHuv).trans (Finset.card_insert_le u {v})
    rcases (hfac_iff H).mp hH with ⟨hb0, ha3, _⟩ | ⟨ha0, hb3, _⟩ |
      ⟨h2, ha1, _, hb1, _, hnb⟩ | ⟨h1, h0L, h0R⟩ | ⟨h1, ha_n | hb_m⟩
    · omega
    · omega
    · have hEqH : H = {u, v} := Finset.eq_of_subset_of_card_le hHuv
        (by rw [Finset.card_pair hadj.ne]; omega)
      subst hEqH; rcases u with i | j <;> rcases v with i' | j'
      · have : (({Sum.inl i, Sum.inl i'} : Finset (Fin n ⊕ Fin m)).filter (·.isRight)).card =
            0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw' <;> simp_all
        omega
      · rw [dumbbellGraph_adj_inl_inr] at hadj; rcases hadj with ⟨rfl, rfl⟩
        exact hnb ⟨by simp, by simp⟩
      · rw [dumbbellGraph_adj_inr_inl] at hadj; rcases hadj with ⟨rfl, rfl⟩
        exact hnb ⟨by simp, by simp⟩
      · have : (({Sum.inr j, Sum.inr j'} : Finset (Fin n ⊕ Fin m)).filter (·.isLeft)).card =
            0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw' <;> simp_all
        omega
    · have : 1 ≤ (H.filter (·.isLeft)).card := Finset.card_pos.mpr ⟨Sum.inl 0, by simp [h0L]⟩
      have : 1 ≤ (H.filter (·.isRight)).card := Finset.card_pos.mpr ⟨Sum.inr 0, by simp [h0R]⟩
      omega
    · omega
    · omega

private lemma iterate_nfOperator_dumbbellOrbitStep {n m : ℕ} [NeZero n] [NeZero m]
    (s d : ℕ) (hs1 : 1 ≤ s) (hsd : s + d ≤ n + m - 3) :
    nfOperator^[d] (dumbbellOrbitStep n m (s + d)) = dumbbellOrbitStep n m s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : s + (d + 1) = (s + d) + 1 := by omega
    rw [hstep] at hsd ⊢
    rw [Function.iterate_succ_apply, nfOperator_dumbbellOrbitStep_succ (by omega) hsd,
      ih (by omega)]

/-- Explicit parameterization of intermediate NF-iterates (`5 ≤ k ≤ n + m + 1`) of
`dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`). -/
theorem iterate_nfOperator_dumbbellGraph_eq_orbitStep {n m k : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hk5 : 5 ≤ k) (hk : k ≤ n + m + 1) :
    nfOperator^[k] (edgeComplex (dumbbellGraph n m)) =
      dumbbellOrbitStep n m (n + m + 2 - k) := by
  have hk_split : k = (k - 5) + 5 := by omega
  have h5 : nfOperator^[5] (edgeComplex (dumbbellGraph n m)) =
      dumbbellOrbitStep n m (n + m - 3) := by
    rw [show (5 : ℕ) = 3 + 1 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_succ_apply', nfOperator_iterate_three_dumbbellGraph hn hm,
      nfOperator_dumbbellDelta4 hn hm]
  conv_lhs => rw [hk_split, Function.iterate_add_apply, h5]
  have hsum : (n + m + 2 - k) + (k - 5) = n + m - 3 := by omega
  rw [← hsum]
  exact iterate_nfOperator_dumbbellOrbitStep (n := n) (m := m) (n + m + 2 - k) (k - 5)
    (by omega) (by rw [hsum])

/-- For all `2 ≤ n` and `2 ≤ m`, iterating `nfOperator` `n + m + 2` times returns strictly to
`edgeComplex (dumbbellGraph n m)`. -/
theorem iterate_add_two_nfOperator_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfOperator^[n + m + 2] (edgeComplex (dumbbellGraph n m)) =
      edgeComplex (dumbbellGraph n m) := by
  rw [show n + m + 2 = (n + m + 1) + 1 from rfl, Function.iterate_succ_apply',
    iterate_nfOperator_dumbbellGraph_eq_orbitStep hn hm (by omega) le_rfl,
    show n + m + 2 - (n + m + 1) = 1 by omega, nfOperator_dumbbellOrbitStep_one hn hm]

/-! ### 3. Exact NF-Number, the $(2, 2)$ Case, Table 1, and $B_{3,4}$ -/

private lemma mapEquiv_sumComm_dumbbellOrbitStep (n m s : ℕ) [NeZero n] [NeZero m] :
    mapEquiv (Equiv.sumComm (Fin n) (Fin m)) (dumbbellOrbitStep n m s) =
      dumbbellOrbitStep m n s := by
  refine SetLike.ext fun F ↦ ?_
  rw [mem_mapEquiv_iff, mem_dumbbellOrbitStep_iff, mem_dumbbellOrbitStep_iff]
  let e := (Equiv.sumComm (Fin n) (Fin m)).symm.toEmbedding
  have ha : ((F.map e).filter (·.isLeft)).card = (F.filter (·.isRight)).card := by
    have hEq : (F.map e).filter (·.isLeft) = (F.filter (·.isRight)).map e := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map]
      refine ⟨fun ⟨⟨y, hy, hyx⟩, hL⟩ ↦ ⟨y, ⟨hy, ?_⟩, hyx⟩,
        fun ⟨y, ⟨hy, hR⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, ?_⟩⟩
      · subst hyx; cases y <;> simp [e] at hL ⊢
      · subst hyx; cases y <;> simp [e] at hR ⊢
    rw [hEq, Finset.card_map]
  have hb : ((F.map e).filter (·.isRight)).card = (F.filter (·.isLeft)).card := by
    have hEq : (F.map e).filter (·.isRight) = (F.filter (·.isLeft)).map e := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map]
      refine ⟨fun ⟨⟨y, hy, hyx⟩, hR⟩ ↦ ⟨y, ⟨hy, ?_⟩, hyx⟩,
        fun ⟨y, ⟨hy, hL⟩, hyx⟩ ↦ ⟨⟨y, hy, hyx⟩, ?_⟩⟩
      · subst hyx; cases y <;> simp [e] at hR ⊢
      · subst hyx; cases y <;> simp [e] at hL ⊢
    rw [hEq, Finset.card_map]
  have h0 : (Sum.inl 0 ∈ F.map e ∧ Sum.inr 0 ∈ F.map e) ↔
      (Sum.inl 0 ∈ F ∧ Sum.inr 0 ∈ F) := by simp [e, and_comm]
  rw [ha, hb, h0, Nat.add_comm ((F.filter (·.isRight)).card)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h1 | ⟨h2, han, hbm, hnb⟩ | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, hbm, han, hnb⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))
  · rcases h with h1 | ⟨h2, hbm, han, hnb⟩ | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h2, han, hbm, hnb⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))

private lemma two_le_complexDim_dumbbellOrbitStep_of_left {n m s : ℕ} [NeZero n] [NeZero m]
    (hn3 : 3 ≤ n) (hm : 2 ≤ m) (hs1 : 1 ≤ s) :
    2 ≤ complexDim (dumbbellOrbitStep n m s) := by
  rw [two_le_complexDim_iff]
  by_cases hs_eq : s = 1
  · subst hs_eq
    let F : Finset (Fin n ⊕ Fin m) := {Sum.inl 0, Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2, hn3⟩}
    have hFc : F.card = 3 := by simp [F, Fin.ext_iff]
    have haF : (F.filter (·.isLeft)).card = 3 := by
      have : F.filter (·.isLeft) = F := by
        rw [Finset.filter_eq_self]; intro x hx
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rfl
      rw [this, hFc]
    have hbF := card_filter_isLeft_add_isRight F
    exact ⟨F, mem_dumbbellOrbitStep_iff.mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hn3⟩))),
      by omega⟩
  · let F : Finset (Fin n ⊕ Fin m) :=
      {Sum.inl ⟨1, by omega⟩, Sum.inl ⟨2, hn3⟩, Sum.inr ⟨1, hm⟩}
    have hFc : F.card = 3 := by simp [F, Fin.ext_iff]
    have hbF : (F.filter (·.isRight)).card = 1 := by
      have : F.filter (·.isRight) = {Sum.inr ⟨1, hm⟩} := by
        ext x; rcases x with i | j <;> simp [F]
      rw [this]; simp
    have hsplit := card_filter_isLeft_add_isRight F
    have h0L : Sum.inl 0 ∉ F := by simp [F, Fin.ext_iff]
    refine ⟨F, mem_dumbbellOrbitStep_iff.mpr ?_, by omega⟩
    by_cases hs2 : s = 2
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, fun ⟨h, _⟩ ↦ h0L h⟩)
    · exact Or.inl (by omega)

private lemma two_le_complexDim_dumbbellOrbitStep {n m s : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) (hs1 : 1 ≤ s) :
    2 ≤ complexDim (dumbbellOrbitStep n m s) := by
  rcases le_max_iff.mp hmax with hn3 | hm3
  · exact two_le_complexDim_dumbbellOrbitStep_of_left hn3 hm hs1
  · rw [complexDim_eq_of_isComplexIso (isComplexIso_iff.mpr
      ⟨Equiv.sumComm (Fin n) (Fin m), mapEquiv_sumComm_dumbbellOrbitStep n m s⟩)]
    exact two_le_complexDim_dumbbellOrbitStep_of_left hm3 hn hs1

private lemma two_le_complexDim_iterate_dumbbellGraph {n m k : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) (hk2 : 2 ≤ k) (hk : k ≤ n + m + 1) :
    2 ≤ complexDim (nfOperator^[k] (edgeComplex (dumbbellGraph n m))) := by
  have hN5 : 5 ≤ n + m := by rcases le_max_iff.mp hmax with _ | _ <;> omega
  by_cases hk_eq2 : k = 2
  · exact hk_eq2 ▸ two_le_complexDim_iterate_two_dumbbellGraph hn hm hmax
  · by_cases hk_eq3 : k = 3
    · subst hk_eq3; rw [two_le_complexDim_iff]
      have hmem : dumbbellCoverSet n m 0 0 ∈
          nfOperator^[3] (edgeComplex (dumbbellGraph n m)) :=
        (isFinsetFacet_iff.mp (mem_facetFinset_iff.mp
          ((mem_facetFinset_iterate_three_dumbbellGraph_iff hn hm).mpr ⟨0, 0, Or.inl rfl, rfl⟩))).1
      exact ⟨dumbbellCoverSet n m 0 0, hmem, by rw [card_dumbbellCoverSet]; omega⟩
    · by_cases hk_eq4 : k = 4
      · subst hk_eq4
        have hit4 : nfOperator^[4] (edgeComplex (dumbbellGraph n m)) = dumbbellDelta4 n m := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
            nfOperator_iterate_three_dumbbellGraph hn hm]
        rw [hit4, two_le_complexDim_iff]
        let F := dumbbellCoverSet n m ⟨1, hn⟩ ⟨1, hm⟩
        have hFmem : F ∈ dumbbellDelta4 n m := by
          rw [mem_dumbbellDelta4_iff]; refine Or.inr ⟨card_dumbbellCoverSet n m _ _, ?_⟩
          have h0L : Sum.inl (0 : Fin n) ∈ F := by simp [F, Fin.ext_iff]
          have h0R : Sum.inr (0 : Fin m) ∈ F := by simp [F, Fin.ext_iff]
          tauto
        exact ⟨F, hFmem, by rw [card_dumbbellCoverSet]; omega⟩
      · rw [iterate_nfOperator_dumbbellGraph_eq_orbitStep hn hm (by omega) hk]
        exact two_le_complexDim_dumbbellOrbitStep hn hm hmax (by omega)

/-- Exact NF-number of `dumbbellGraph n m` outside `(2, 2)`: when `2 ≤ n`, `2 ≤ m`, and
`3 ≤ max n m`, `nfNumber (edgeComplex (dumbbellGraph n m)) = n + m + 2`. -/
theorem nfNumber_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) :
    nfNumber (edgeComplex (dumbbellGraph n m)) = n + m + 2 := by
  refine nfNumber_eq_iff.mpr ⟨by omega, ?_, fun k hk0 hk ↦ ?_⟩
  · rw [iterate_add_two_nfOperator_dumbbellGraph hn hm]; exact isComplexIso_refl _
  · by_cases hk1 : k = 1
    · subst hk1; simpa using not_isComplexIso_nfOperator_dumbbellGraph hn hm hmax
    · exact not_isComplexIso_iterate_dumbbellGraph_of_two_le_complexDim
        (two_le_complexDim_iterate_dumbbellGraph hn hm hmax (by omega) (by omega))

/-- Exact labeled NF-period of `dumbbellGraph n m` outside `(2, 2)`: when `2 ≤ n`, `2 ≤ m`, and
`3 ≤ max n m`, `labeledNFPeriod (edgeComplex (dumbbellGraph n m)) = n + m + 2`. -/
theorem labeledNFPeriod_dumbbellGraph {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hmax : 3 ≤ max n m) :
    labeledNFPeriod (edgeComplex (dumbbellGraph n m)) = n + m + 2 :=
  le_antisymm
    (labeledNFPeriod_le_of_eq (by omega) (iterate_add_two_nfOperator_dumbbellGraph hn hm))
    (nfNumber_dumbbellGraph hn hm hmax ▸ nfNumber_le_labeledNFPeriod _)

private def dumbbellTwoTwoEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 1
    | Sum.inl 1 => 0
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 1
    | 1 => Sum.inl 0
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  left_inv x := by rcases x with i | j <;> [fin_cases i; fin_cases j] <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Explicit graph isomorphism `dumbbellGraph 2 2 ≃g pathFourGraph` (`B_{2,2} ≅ P_4`). -/
def dumbbellTwoTwoIsoPathFour : dumbbellGraph 2 2 ≃g pathFourGraph where
  toEquiv := dumbbellTwoTwoEquiv
  map_rel_iff' := fun {u v} ↦ by
    rw [pathFourGraph_def]
    rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp [dumbbellTwoTwoEquiv]
    · fin_cases i <;> fin_cases j' <;> simp [dumbbellTwoTwoEquiv]
    · fin_cases j <;> fin_cases i' <;> simp [dumbbellTwoTwoEquiv]
    · fin_cases j <;> fin_cases j' <;> simp [dumbbellTwoTwoEquiv]

/-- Under the return-up-to-isomorphism definition of `nfNumber`, `dumbbellGraph 2 2` (`≅ P_4`) has
`nfNumber (edgeComplex (dumbbellGraph 2 2)) = 1`. -/
theorem nfNumber_dumbbellGraph_two_two :
    nfNumber (edgeComplex (dumbbellGraph 2 2)) = 1 :=
  (nfNumber_eq_of_isComplexIso
    (isComplexIso_edgeComplex_iff.mpr ⟨dumbbellTwoTwoIsoPathFour⟩)).trans nfNumber_pathFourGraph

/-- Discrepancy witness for `(n, m) = (2, 2)`: under isomorphism return,
`nfNumber (edgeComplex (dumbbellGraph 2 2)) ≠ 2`. -/
theorem not_nfNumber_dumbbellGraph_two_two_eq_two :
    nfNumber (edgeComplex (dumbbellGraph 2 2)) ≠ 2 := by
  rw [nfNumber_dumbbellGraph_two_two]; decide

private lemma labeledNFPeriod_eq_of_isComplexIso {V W : Type*} [Fintype V] [Fintype W]
    {Δ : LowerSet (Finset V)} {Γ : LowerSet (Finset W)} (h : IsComplexIso Δ Γ) :
    labeledNFPeriod Δ = labeledNFPeriod Γ := by
  obtain ⟨e, rfl⟩ := isComplexIso_iff.mp h
  have hiff : ∀ q : ℕ, nfOperator^[q] (mapEquiv e Δ) = mapEquiv e Δ ↔ nfOperator^[q] Δ = Δ :=
    fun q ↦ by
      rw [mapEquiv_iterate_nfOperator]
      exact ⟨fun hq ↦ by simpa using congrArg (mapEquiv e.symm) hq, congrArg (mapEquiv e)⟩
  exact le_antisymm
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mp (iterate_labeledNFPeriod_eq _)))
    (labeledNFPeriod_le_of_eq (labeledNFPeriod_pos _) ((hiff _).mpr (iterate_labeledNFPeriod_eq _)))

/-- On the fixed vertex set `Fin 2 ⊕ Fin 2`, `dumbbellGraph 2 2` has labeled NF-period `2`. -/
theorem labeledNFPeriod_dumbbellGraph_two_two :
    labeledNFPeriod (edgeComplex (dumbbellGraph 2 2)) = 2 :=
  (labeledNFPeriod_eq_of_isComplexIso
    (isComplexIso_edgeComplex_iff.mpr ⟨dumbbellTwoTwoIsoPathFour⟩)).trans
    labeledNFPeriod_pathFourGraph

/-- Complete NF-number formula for all dumbbell graphs `dumbbellGraph n m` (`2 ≤ n`, `2 ≤ m`). -/
theorem nfNumber_dumbbellGraph_eq {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    nfNumber (edgeComplex (dumbbellGraph n m)) = if n = 2 ∧ m = 2 then 1 else n + m + 2 := by
  split_ifs with h22
  · rcases h22 with ⟨rfl, rfl⟩; convert nfNumber_dumbbellGraph_two_two
  · exact nfNumber_dumbbellGraph hn hm (by rw [le_max_iff]; omega)

/-- Complete labeled NF-period formula for all dumbbell graphs `dumbbellGraph n m`
(`2 ≤ n`, `2 ≤ m`). -/
theorem labeledNFPeriod_dumbbellGraph_eq {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 2 ≤ n) (hm : 2 ≤ m) :
    labeledNFPeriod (edgeComplex (dumbbellGraph n m)) =
      if n = 2 ∧ m = 2 then 2 else n + m + 2 := by
  split_ifs with h22
  · rcases h22 with ⟨rfl, rfl⟩; convert labeledNFPeriod_dumbbellGraph_two_two
  · exact labeledNFPeriod_dumbbellGraph hn hm (by rw [le_max_iff]; omega)

/-- Complete NF-number formula for any bridge graph `bridgeGraph n m α β` (`2 ≤ n`, `2 ≤ m`). -/
theorem bridgeGraph_nfNumber {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (α : Fin n) (β : Fin m) :
    nfNumber (edgeComplex (bridgeGraph n m α β)) = if n = 2 ∧ m = 2 then 1 else n + m + 2 := by
  have : NeZero n := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  rw [nfNumber_edgeComplex_bridgeGraph_eq, ← dumbbellGraph_def, nfNumber_dumbbellGraph_eq hn hm]

/-- Summary of the `2 ≤ n, m ≤ 5` NF-number grid: equals `1` at `(2, 2)` and `n + m + 2` for every
other pair `(n, m) ∈ [2, 5] × [2, 5]`. -/
theorem nfNumber_dumbbellGraph_table {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n ∈ Finset.Icc 2 5) (hm : m ∈ Finset.Icc 2 5) :
    nfNumber (edgeComplex (dumbbellGraph n m)) = if n = 2 ∧ m = 2 then 1 else n + m + 2 :=
  nfNumber_dumbbellGraph_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1

/-- Summary of the `2 ≤ n, m ≤ 5` labeled NF-period grid: equals `2` at `(2, 2)` and `n + m + 2`
everywhere else on `[2, 5] × [2, 5]`. -/
theorem labeledNFPeriod_dumbbellGraph_table {n m : ℕ} [NeZero n] [NeZero m]
    (hn : n ∈ Finset.Icc 2 5) (hm : m ∈ Finset.Icc 2 5) :
    labeledNFPeriod (edgeComplex (dumbbellGraph n m)) =
      if n = 2 ∧ m = 2 then 2 else n + m + 2 :=
  labeledNFPeriod_dumbbellGraph_eq (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1

/-- Minimal vertex covers of the dumbbell graph `B_{3,4}` (`dumbbellGraph 3 4`). -/
theorem mem_minCoverFinset_dumbbellGraph_three_four_iff {C : Finset (Fin 3 ⊕ Fin 4)} :
    C ∈ minCoverFinset (edgeComplex (dumbbellGraph 3 4)) ↔
      ∃ i j, (i, j) ≠ (0, 0) ∧ C = dumbbellCoverSet 3 4 i j :=
  mem_minCoverFinset_dumbbellGraph_iff (by decide) (by decide)

/-- First NF-iterate of the dumbbell graph `B_{3,4}` (`dumbbellGraph 3 4`). -/
theorem nfOperator_edgeComplex_dumbbellGraph_three_four :
    nfOperator (edgeComplex (dumbbellGraph 3 4)) = edgeComplex (bipMinusBridge 3 4) :=
  nfOperator_edgeComplex_dumbbellGraph (by decide) (by decide)

/-- Facet set of the second NF-iterate of `B_{3,4}` (`dumbbellGraph 3 4`). -/
theorem facetFinset_iterate_two_dumbbellGraph_three_four :
    facetFinset (nfOperator^[2] (edgeComplex (dumbbellGraph 3 4))) =
      {dumbbellLeftBlock 3 4, dumbbellRightBlock 3 4, {Sum.inl 0, Sum.inr 0}} := by
  rw [iterate_two_nfOperator_dumbbellGraph (by decide) (by decide)]
  exact facetFinset_dumbbellDelta2 (by decide) (by decide)

/-- Exact NF-number `9` of the dumbbell graph `B_{3,4}` (`dumbbellGraph 3 4`). -/
theorem nfNumber_dumbbellGraph_three_four :
    nfNumber (edgeComplex (dumbbellGraph 3 4)) = 9 :=
  nfNumber_dumbbellGraph (by decide) (by decide) (by decide)

end ParameterizedOrbit

end Papers.arxiv_2605_30781

end
