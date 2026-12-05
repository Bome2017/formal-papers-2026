module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.TruncationSetLearning

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Explicit Measurable Endpoint Extraction for Learned Truncation Sets

Constructive extraction and joint Borel measurability of the closed-interval endpoints produced by
Phase I of Algorithm 1 (`alg:wStar` L470–481, `thm:setLearningGuarantee`) for passing the learned
truncation set `clippedTruncationSetEstimator` into the rejection-sampling gradient oracle
`alg:gradientSampler` (`TruncatedGaussianSampler` / `GradientSampler`):

1. `greedyIntervalsLeft` and `greedyIntervalsRight`: explicit left and right endpoint tuples
   `Fin (r + 1) → ℝ` whose closed-interval union equals `greedyUnionOfIntervals r P U`
   (`iUnion_Icc_greedyIntervalsLeft_right`).
2. `clippedTruncationSetLeft` and `clippedTruncationSetRight`: clipped left and right endpoint
   tuples `Fin (r + 1) → ℝ` whose closed-interval union equals
   `clippedTruncationSetEstimator r w y_pos x_unl ξ R`
   (`iUnion_Icc_clippedTruncationSetLeft_right`).
3. Joint Borel measurability (`measurable_greedyIntervalsLeft`, `measurable_greedyIntervalsRight`,
   `measurable_clippedTruncationSetLeft`, `measurable_clippedTruncationSetRight`) proved by covering
   the sample space by finitely many measurable permutation cells indexed by
   `Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))` using `Tuple.eq_sort_iff` and
   `Tuple.eq_sortDesc_iff`.

## Main declarations

- `Papers.«arxiv-2602.12534».greedyIntervalsLeft`, `Papers.«arxiv-2602.12534».greedyIntervalsRight`
- `Papers.«arxiv-2602.12534».iUnion_Icc_greedyIntervalsLeft_right`
- `Papers.«arxiv-2602.12534».measurable_greedyIntervalsLeft`
- `Papers.«arxiv-2602.12534».measurable_greedyIntervalsRight`
- `Papers.«arxiv-2602.12534».clippedTruncationSetLeft`
- `Papers.«arxiv-2602.12534».clippedTruncationSetRight`
- `Papers.«arxiv-2602.12534».iUnion_Icc_clippedTruncationSetLeft_right`
- `Papers.«arxiv-2602.12534».measurable_clippedTruncationSetLeft`
- `Papers.«arxiv-2602.12534».measurable_clippedTruncationSetRight`

## Source correspondence

- `alg:wStar` L470–481, `alg:unions`, `thm:setLearningGuarantee`, `thm:reduction` fn. (`S` given as
  explicit closed-interval endpoints for `lem:truncatedGaussianSampler`).

-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section GreedyEndpointExtraction

private def permLeftIdx {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) (r : ℕ) :
    Fin (r + 1) → Fin n := fun i ↦
  let m := S.card
  let e := S.orderEmbOfFin rfl
  let ℓ : Fin (m + 1) := ⟨min i.1 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  if h0 : ℓ.1 = 0 then ⟨0, hn⟩ else ⟨(e ⟨ℓ.1 - 1, by omega⟩).1 + 1, by omega⟩

private def permRightIdx {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin (n - 1))) (r : ℕ) :
    Fin (r + 1) → Fin n := fun i ↦
  let m := S.card
  let e := S.orderEmbOfFin rfl
  let ℓ : Fin (m + 1) := ⟨min i.1 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  if hm : ℓ.1 < m then ⟨(e ⟨ℓ.1, hm⟩).1, by omega⟩ else ⟨n - 1, by omega⟩

/-- Left endpoints of the at most `r + 1` closed intervals whose union equals
`greedyUnionOfIntervals r P U`. -/
def greedyIntervalsLeft (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) : Fin (r + 1) → ℝ :=
  if hn : n = 0 then fun _ ↦ 1
  else
    let y : Fin n → ℝ := P ∘ Tuple.sort P
    let u : Fin (n - 1) → ℕ :=
      fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
    let removed : Finset (Fin (n - 1)) :=
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
    fun i ↦ y (permLeftIdx (Nat.pos_of_ne_zero hn) removed r i)

/-- Right endpoints of the at most `r + 1` closed intervals whose union equals
`greedyUnionOfIntervals r P U`. -/
def greedyIntervalsRight (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) : Fin (r + 1) → ℝ :=
  if hn : n = 0 then fun _ ↦ 0
  else
    let y : Fin n → ℝ := P ∘ Tuple.sort P
    let u : Fin (n - 1) → ℕ :=
      fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
    let removed : Finset (Fin (n - 1)) :=
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
    fun i ↦ y (permRightIdx (Nat.pos_of_ne_zero hn) removed r i)

private theorem greedyIntervalsLeft_def (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    greedyIntervalsLeft r P U =
      if hn : n = 0 then fun _ ↦ 1
      else
        let y : Fin n → ℝ := P ∘ Tuple.sort P
        let u : Fin (n - 1) → ℕ :=
          fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
        let removed : Finset (Fin (n - 1)) :=
          (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
        fun i ↦ y (permLeftIdx (Nat.pos_of_ne_zero hn) removed r i) := rfl

private theorem greedyIntervalsRight_def (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    greedyIntervalsRight r P U =
      if hn : n = 0 then fun _ ↦ 0
      else
        let y : Fin n → ℝ := P ∘ Tuple.sort P
        let u : Fin (n - 1) → ℕ :=
          fun i ↦ countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩))
        let removed : Finset (Fin (n - 1)) :=
          (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image (Tuple.sortDesc u)
        fun i ↦ y (permRightIdx (Nat.pos_of_ne_zero hn) removed r i) := rfl

private lemma finset_filter_downward_aux {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hdown : ∀ {a b : Fin m}, a ≤ b → P b → P a) :
    (∀ i : Fin m, i.1 < (Finset.univ.filter P).card → P i) ∧
      (∀ h : (Finset.univ.filter P).card < m, ¬ P ⟨(Finset.univ.filter P).card, h⟩) := by
  let F := Finset.univ.filter P
  refine ⟨fun i hi ↦ ?_, fun h hmem ↦ ?_⟩
  · by_contra hni
    have hc := (Finset.card_le_card_of_injOn Fin.val (s := F) (t := Finset.range i.1)
      (fun s hs ↦ Finset.mem_range.mpr (by
        by_contra! his; exact hni (hdown (Fin.mk_le_mk.mpr his) (Finset.mem_filter.mp hs).2)))
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i.1)
    dsimp only [F] at hc; omega
  · have hc := Finset.card_le_card_of_injOn
      (fun j : Fin (F.card + 1) ↦ (⟨j.1, by dsimp only [F]; omega⟩ : Fin m))
      (s := Finset.univ) (t := F) (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hdown (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2)) hmem⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    simp only [Finset.card_univ, Fintype.card_fin] at hc; dsimp only [F] at hc; omega

private lemma exists_orderEmbOfFin_eq_aux {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) :
    ∃ ℓ : Fin S.card, S.orderEmbOfFin rfl ℓ = j := by
  obtain ⟨ℓ, hℓ⟩ := ((Fintype.bijective_iff_injective_and_card (fun t : Fin S.card ↦
    (⟨S.orderEmbOfFin rfl t, S.orderEmbOfFin_mem rfl t⟩ : ↥S))).mpr
      ⟨fun _ _ h ↦ (S.orderEmbOfFin rfl).injective (congrArg Subtype.val h), by simp⟩).2 ⟨j, hj⟩
  exact ⟨ℓ, congrArg Subtype.val hℓ⟩

private lemma iUnion_Icc_sdiff_gaps {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy : Monotone y)
    (S : Finset (Fin (n - 1))) {r : ℕ} (hr : S.card ≤ r) :
    (⋃ i : Fin (r + 1), Set.Icc (y (permLeftIdx hn S r i)) (y (permRightIdx hn S r i))) =
      Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
        ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) := by
  classical
  let m := S.card; let e := S.orderEmbOfFin rfl
  let L : Fin (m + 1) → ℝ := fun ℓ ↦
    if _ : ℓ.1 = 0 then y ⟨0, hn⟩ else y ⟨(e ⟨ℓ.1 - 1, by omega⟩).1 + 1, by omega⟩
  let R : Fin (m + 1) → ℝ := fun ℓ ↦
    if hm : ℓ.1 < m then y ⟨(e ⟨ℓ.1, hm⟩).1, by omega⟩ else y ⟨n - 1, by omega⟩
  have hLR_eq : Set.Icc (y ⟨0, hn⟩) (y ⟨n - 1, by omega⟩) \
      ⋃ j ∈ S, Set.Ioo (y ⟨j.1, by omega⟩) (y ⟨j.1 + 1, by omega⟩) =
      ⋃ ℓ : Fin (m + 1), Set.Icc (L ℓ) (R ℓ) := by
    ext x; constructor
    · rintro ⟨⟨hx0, hxn⟩, hxnot⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and] at hxnot
      let P : Fin m → Prop := fun t ↦ y ⟨(e t).1 + 1, by omega⟩ ≤ x
      let ℓ₀ := (Finset.univ.filter P).card
      have hℓ₀ : ℓ₀ ≤ m := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)
      have ⟨hF_below, hnotF⟩ := finset_filter_downward_aux P fun {a b} hab hb ↦
        (hy (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone hab)) 1))).trans hb
      refine mem_iUnion.mpr ⟨⟨ℓ₀, Nat.lt_succ_of_le hℓ₀⟩, ⟨?_, ?_⟩⟩
      · dsimp [L]; split_ifs with h0
        · exact hx0
        · exact hF_below ⟨ℓ₀ - 1, by dsimp only [ℓ₀] at *; omega⟩ (by dsimp only [ℓ₀] at *; omega)
      · dsimp [R]; split_ifs with hm
        · by_contra! hgt
          exact hxnot _ (S.orderEmbOfFin_mem rfl ⟨ℓ₀, hm⟩) hgt (lt_of_not_ge (hnotF hm))
        · exact hxn
    · rw [mem_iUnion]; rintro ⟨ℓ, hxL, hxR⟩
      have hL0 : y ⟨0, hn⟩ ≤ L ℓ := by
        dsimp [L]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      have hRn : R ℓ ≤ y ⟨n - 1, by omega⟩ := by
        dsimp [R]; split_ifs <;> exact hy (Fin.mk_le_mk.mpr (by omega))
      refine ⟨⟨hL0.trans hxL, hxR.trans hRn⟩, ?_⟩
      simp only [mem_iUnion, mem_Ioo, not_exists, not_and]; intro j hj h1 h2
      obtain ⟨t, rfl⟩ := exists_orderEmbOfFin_eq_aux hj
      rcases le_or_gt ℓ.1 t.1 with hlt | hgt
      · have hR_le : R ℓ ≤ y ⟨(e t).1, by omega⟩ := by
          dsimp [R]; split_ifs with hm
          · exact hy (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp (e.monotone hlt)))
          · omega
        exact not_lt.mpr (hxR.trans hR_le) h1
      · have hL_ge : y ⟨(e t).1 + 1, by omega⟩ ≤ L ℓ := by
          dsimp [L]; split_ifs with h0
          · omega
          · exact hy (Fin.mk_le_mk.mpr
              (Nat.add_le_add_right (Fin.mk_le_mk.mp (e.monotone
                (Fin.le_def.mpr (Nat.le_sub_one_of_lt hgt)))) 1))
        exact not_lt.mpr (hL_ge.trans hxL) h2
  have hL_eq (i : Fin (r + 1)) :
      y (permLeftIdx hn S r i) = L ⟨min i.1 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
    dsimp [permLeftIdx, L]; split_ifs <;> rfl
  have hR_eq (i : Fin (r + 1)) :
      y (permRightIdx hn S r i) = R ⟨min i.1 m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
    dsimp [permRightIdx, R]; split_ifs <;> rfl
  simp_rw [hL_eq, hR_eq]
  rw [hLR_eq]; ext x; simp only [mem_iUnion]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨⟨min i.1 m, by omega⟩, h⟩,
    fun ⟨ℓ, h⟩ ↦ ⟨⟨ℓ.1, by omega⟩,
      by simpa [Nat.min_eq_left (Nat.lt_succ_iff.mp ℓ.2)] using h⟩⟩

/-- The union of the closed intervals `[greedyIntervalsLeft r P U i, greedyIntervalsRight r P U i]`
equals `greedyUnionOfIntervals r P U`. -/
theorem iUnion_Icc_greedyIntervalsLeft_right (r : ℕ) {n : ℕ} (P U : Fin n → ℝ) :
    (⋃ i : Fin (r + 1), Set.Icc (greedyIntervalsLeft r P U i) (greedyIntervalsRight r P U i)) =
      greedyUnionOfIntervals r P U := by
  by_cases hn : n = 0
  · simp only [greedyIntervalsLeft_def, greedyIntervalsRight_def, greedyUnionOfIntervals_def,
      hn, ↓reduceDIte]
    ext x; simp
  · simp only [greedyIntervalsLeft_def, greedyIntervalsRight_def, greedyUnionOfIntervals_def,
      hn, ↓reduceDIte]
    set y : Fin n → ℝ := P ∘ Tuple.sort P
    set removed : Finset (Fin (n - 1)) :=
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image
        (Tuple.sortDesc fun i : Fin (n - 1) ↦
          countIn U (Set.Ioo (y ⟨i.1, by omega⟩) (y ⟨i.1 + 1, by omega⟩)))
    have hcard : removed.card ≤ r := Finset.card_image_le.trans
      ((Finset.card_le_card_of_injOn Fin.val
        (fun _ hℓ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hℓ).2)
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range r))
    exact iUnion_Icc_sdiff_gaps (Nat.pos_of_ne_zero hn) (Tuple.monotone_sort P) removed hcard

private lemma measurableSet_sort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {P : Fin n → ℝ | Tuple.sort P = σ} := by
  have heq : {P : Fin n → ℝ | Tuple.sort P = σ} =
      (⋂ i : Fin n, ⋂ j : Fin n,
        if i ≤ j then {P : Fin n → ℝ | P (σ i) ≤ P (σ j)} else Set.univ) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        if i ≤ j ∧ ¬ (σ i ≤ σ j) then {P : Fin n → ℝ | P (σ i) ≠ P (σ j)} else Set.univ) := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hmon, hst⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · split_ifs with hij
        · exact hmon hij
        · exact Set.mem_univ _
      · split_ifs with hij
        · exact fun heq ↦ hij.2 (hst hij.1 heq)
        · exact Set.mem_univ _
    · rintro ⟨hmon, hst⟩
      refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
      · have h := hmon i j; simp only [hij, ↓reduceIte] at h; exact h
      · by_contra hnot
        have h := hst i j; simp only [hij, hnot, not_false_eq_true, and_self, ↓reduceIte] at h
        exact h heq
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · split_ifs
    · exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
    · exact MeasurableSet.univ
  · split_ifs
    · exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
    · exact MeasurableSet.univ

private lemma measurable_countIn_Ioo {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (h0 : i.1 < n) (h1 : i.1 + 1 < n) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      countIn p.2 (Set.Ioo (p.1 (σ ⟨i.1, h0⟩)) (p.1 (σ ⟨i.1 + 1, h1⟩)))) := by
  classical
  have heq : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      countIn p.2 (Set.Ioo (p.1 (σ ⟨i.1, h0⟩)) (p.1 (σ ⟨i.1 + 1, h1⟩)))) =
      fun p ↦ ∑ j : Fin n, if p.1 (σ ⟨i.1, h0⟩) < p.2 j ∧ p.2 j < p.1 (σ ⟨i.1 + 1, h1⟩)
        then (1 : ℕ) else 0 := by
    ext p; rw [countIn_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all [Set.mem_Ioo]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hm_set : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
      p.1 (σ ⟨i.1, h0⟩) < p.2 j ∧ p.2 j < p.1 (σ ⟨i.1 + 1, h1⟩)} :=
    (measurableSet_lt ((measurable_pi_apply (σ ⟨i.1, h0⟩)).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd)).inter
      (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
        ((measurable_pi_apply (σ ⟨i.1 + 1, h1⟩)).comp measurable_fst))
  exact Measurable.ite hm_set measurable_const measurable_const

private lemma measurableSet_sortDesc_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n - 1))) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) |
      Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn p.2
        (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩)) (p.1 (σ ⟨i.1 + 1, by omega⟩)))) = τ} := by
  let u : (Fin n → ℝ) × (Fin n → ℝ) → Fin (n - 1) → ℕ := fun p i ↦
    countIn p.2 (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩)) (p.1 (σ ⟨i.1 + 1, by omega⟩)))
  have hu_meas (i : Fin (n - 1)) : Measurable (fun p ↦ u p i) :=
    measurable_countIn_Ioo σ i (by omega) (by omega)
  have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) | Tuple.sortDesc (u p) = τ} =
      (⋂ i : Fin (n - 1), ⋂ j : Fin (n - 1),
        if i ≤ j then {p | u p (τ j) ≤ u p (τ i)} else Set.univ) ∩
      (⋂ i : Fin (n - 1), ⋂ j : Fin (n - 1),
        if i ≤ j ∧ ¬ (τ i ≤ τ j) then {p | u p (τ i) ≠ u p (τ j)} else Set.univ) := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sortDesc_iff]
    constructor
    · rintro ⟨hant, hst⟩
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · split_ifs with hij
        · exact hant hij
        · exact Set.mem_univ _
      · split_ifs with hij
        · exact fun heq ↦ hij.2 (hst hij.1 heq)
        · exact Set.mem_univ _
    · rintro ⟨hant, hst⟩
      refine ⟨fun i j hij ↦ ?_, fun i j hij heq ↦ ?_⟩
      · have h := hant i j; simp only [hij, ↓reduceIte] at h; exact h
      · by_contra hnot
        have h := hst i j; simp only [hij, hnot, not_false_eq_true, and_self, ↓reduceIte] at h
        exact h heq
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_)
  · split_ifs
    · exact measurableSet_le (hu_meas (τ j)) (hu_meas (τ i))
    · exact MeasurableSet.univ
  · split_ifs
    · exact (measurableSet_eq_fun (hu_meas (τ i)) (hu_meas (τ j))).compl
    · exact MeasurableSet.univ

private lemma measurable_of_fintype_cover {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Finite ι] (A : ι → Set X) (g : ι → X → Y) (hA_m : ∀ k, MeasurableSet (A k))
    (hcover : ∀ x, ∃ k, x ∈ A k) (hg_m : ∀ k, Measurable (g k)) {f : X → Y}
    (heq : ∀ k, ∀ x ∈ A k, f x = g k x) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ⋃ k : ι, A k ∩ g k ⁻¹' s := by
    ext x; constructor
    · intro hx; obtain ⟨k, hxk⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨k, hxk, by simpa [heq k x hxk] using hx⟩
    · intro hx; obtain ⟨k, hxk, hgx⟩ := Set.mem_iUnion.mp hx
      simpa [heq k x hxk] using hgx
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hA_m k).inter ((hg_m k) hs)

/-- Joint Borel measurability of `greedyIntervalsLeft r`. -/
theorem measurable_greedyIntervalsLeft (r n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ greedyIntervalsLeft r p.1 p.2) := by
  by_cases hn : n = 0
  · simp only [greedyIntervalsLeft_def, hn, ↓reduceDIte]; exact measurable_const
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    let cell : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) →
        Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun ⟨σ, τ⟩ ↦
      {p | Tuple.sort p.1 = σ} ∩ {p | Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn p.2
        (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩)) (p.1 (σ ⟨i.1 + 1, by omega⟩)))) = τ}
    let S_fn : Equiv.Perm (Fin (n - 1)) → Finset (Fin (n - 1)) := fun τ ↦
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image τ
    let g : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) →
        (Fin n → ℝ) × (Fin n → ℝ) → Fin (r + 1) → ℝ := fun ⟨σ, τ⟩ p i ↦
      p.1 (σ (permLeftIdx hn_pos (S_fn τ) r i))
    refine measurable_of_fintype_cover cell g ?_ ?_ ?_ ?_
    · rintro ⟨σ, τ⟩
      exact ((measurableSet_sort_eq σ).preimage measurable_fst).inter
        (measurableSet_sortDesc_eq σ τ)
    · intro p
      refine ⟨(Tuple.sort p.1, Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn p.2
        (Set.Ioo (p.1 (Tuple.sort p.1 ⟨i.1, by omega⟩))
          (p.1 (Tuple.sort p.1 ⟨i.1 + 1, by omega⟩))))), rfl, rfl⟩
    · rintro ⟨σ, τ⟩
      exact Measurable.of_eval fun i ↦
        (measurable_pi_apply (σ (permLeftIdx hn_pos (S_fn τ) r i))).comp measurable_fst
    · rintro ⟨σ, τ⟩ p ⟨hσ, hτ⟩
      dsimp only [Set.mem_ofPred_eq] at hσ hτ
      ext i
      simp only [greedyIntervalsLeft_def, hn, ↓reduceDIte, g, S_fn]
      have hy_eq : (p.1 ∘ Tuple.sort p.1) = p.1 ∘ σ := by rw [hσ]
      have hu_eq : (fun i : Fin (n - 1) ↦ countIn p.2 (Set.Ioo ((p.1 ∘ Tuple.sort p.1)
          ⟨i.1, by omega⟩) ((p.1 ∘ Tuple.sort p.1) ⟨i.1 + 1, by omega⟩))) =
          fun i : Fin (n - 1) ↦ countIn p.2 (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩))
            (p.1 (σ ⟨i.1 + 1, by omega⟩))) := by simp_rw [hσ]; rfl
      simp_rw [hu_eq, hτ]; simp [hσ]

/-- Joint Borel measurability of `greedyIntervalsRight r`. -/
theorem measurable_greedyIntervalsRight (r n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ greedyIntervalsRight r p.1 p.2) := by
  by_cases hn : n = 0
  · simp only [greedyIntervalsRight_def, hn, ↓reduceDIte]; exact measurable_const
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn
    let cell : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) →
        Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun ⟨σ, τ⟩ ↦
      {p | Tuple.sort p.1 = σ} ∩ {p | Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn p.2
        (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩)) (p.1 (σ ⟨i.1 + 1, by omega⟩)))) = τ}
    let S_fn : Equiv.Perm (Fin (n - 1)) → Finset (Fin (n - 1)) := fun τ ↦
      (Finset.univ.filter fun ℓ : Fin (n - 1) ↦ ℓ.1 < r).image τ
    let g : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) →
        (Fin n → ℝ) × (Fin n → ℝ) → Fin (r + 1) → ℝ := fun ⟨σ, τ⟩ p i ↦
      p.1 (σ (permRightIdx hn_pos (S_fn τ) r i))
    refine measurable_of_fintype_cover cell g ?_ ?_ ?_ ?_
    · rintro ⟨σ, τ⟩
      exact ((measurableSet_sort_eq σ).preimage measurable_fst).inter
        (measurableSet_sortDesc_eq σ τ)
    · intro p
      refine ⟨(Tuple.sort p.1, Tuple.sortDesc (fun i : Fin (n - 1) ↦ countIn p.2
        (Set.Ioo (p.1 (Tuple.sort p.1 ⟨i.1, by omega⟩))
          (p.1 (Tuple.sort p.1 ⟨i.1 + 1, by omega⟩))))), rfl, rfl⟩
    · rintro ⟨σ, τ⟩
      exact Measurable.of_eval fun i ↦
        (measurable_pi_apply (σ (permRightIdx hn_pos (S_fn τ) r i))).comp measurable_fst
    · rintro ⟨σ, τ⟩ p ⟨hσ, hτ⟩
      dsimp only [Set.mem_ofPred_eq] at hσ hτ
      ext i
      simp only [greedyIntervalsRight_def, hn, ↓reduceDIte, g, S_fn]
      have hu_eq : (fun i : Fin (n - 1) ↦ countIn p.2 (Set.Ioo ((p.1 ∘ Tuple.sort p.1)
          ⟨i.1, by omega⟩) ((p.1 ∘ Tuple.sort p.1) ⟨i.1 + 1, by omega⟩))) =
          fun i : Fin (n - 1) ↦ countIn p.2 (Set.Ioo (p.1 (σ ⟨i.1, by omega⟩))
            (p.1 (σ ⟨i.1 + 1, by omega⟩))) := by simp_rw [hσ]; rfl
      simp_rw [hu_eq, hτ]; simp [hσ]

end GreedyEndpointExtraction

section ClippedEndpointExtraction

/-- Left endpoints of the at most `r + 1` closed intervals whose union equals
`clippedTruncationSetEstimator r w y_pos x_unl ξ R`. -/
@[expose] def clippedTruncationSetLeft {d : ℕ} (r : ℕ) (w : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (y_pos : Fin n → ℝ) (x_unl : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : Fin n → ℝ) (R : ℝ) :
    Fin (r + 1) → ℝ :=
  fun i ↦ max (greedyIntervalsLeft r y_pos (syntheticUnlabeledSample w x_unl ξ) i) (-R)

/-- Right endpoints of the at most `r + 1` closed intervals whose union equals
`clippedTruncationSetEstimator r w y_pos x_unl ξ R`. -/
@[expose] def clippedTruncationSetRight {d : ℕ} (r : ℕ) (w : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (y_pos : Fin n → ℝ) (x_unl : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : Fin n → ℝ) (R : ℝ) :
    Fin (r + 1) → ℝ :=
  fun i ↦ min (greedyIntervalsRight r y_pos (syntheticUnlabeledSample w x_unl ξ) i) R

theorem clippedTruncationSetLeft_def {d : ℕ} (r : ℕ) (w : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (y_pos : Fin n → ℝ) (x_unl : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : Fin n → ℝ) (R : ℝ) :
    clippedTruncationSetLeft r w y_pos x_unl ξ R =
      fun i ↦ max (greedyIntervalsLeft r y_pos (syntheticUnlabeledSample w x_unl ξ) i) (-R) :=
  rfl

theorem clippedTruncationSetRight_def {d : ℕ} (r : ℕ) (w : EuclideanSpace ℝ (Fin d)) {n : ℕ}
    (y_pos : Fin n → ℝ) (x_unl : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : Fin n → ℝ) (R : ℝ) :
    clippedTruncationSetRight r w y_pos x_unl ξ R =
      fun i ↦ min (greedyIntervalsRight r y_pos (syntheticUnlabeledSample w x_unl ξ) i) R :=
  rfl

/-- Exact union identity equating the closed intervals `[clippedTruncationSetLeft,
clippedTruncationSetRight]` with `clippedTruncationSetEstimator`. -/
theorem iUnion_Icc_clippedTruncationSetLeft_right {d : ℕ} (r : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) {n : ℕ} (y_pos : Fin n → ℝ)
    (x_unl : Fin n → EuclideanSpace ℝ (Fin d)) (ξ : Fin n → ℝ) (R : ℝ) :
    (⋃ i : Fin (r + 1), Set.Icc (clippedTruncationSetLeft r w y_pos x_unl ξ R i)
        (clippedTruncationSetRight r w y_pos x_unl ξ R i)) =
      clippedTruncationSetEstimator r w y_pos x_unl ξ R := by
  simp_rw [clippedTruncationSetLeft_def, clippedTruncationSetRight_def, ← Set.Icc_inter_Icc,
    ← Set.iUnion_inter, iUnion_Icc_greedyIntervalsLeft_right]
  rfl

/-- Helper lemma: joint Borel measurability of `syntheticUnlabeledSample`. -/
theorem measurable_syntheticUnlabeledSample (d n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ×
        (Fin n → ℝ) ↦
      syntheticUnlabeledSample q.1 q.2.1 q.2.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp_rw [syntheticUnlabeledSample_def]
  have hi : Continuous (fun q : Euc d × (Fin n → Euc d) × (Fin n → ℝ) ↦
      ⟪q.1, q.2.1 i⟫_ℝ + q.2.2 i) :=
    (continuous_fst.inner ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).add
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  exact hi.measurable

/-- Joint Borel measurability of `clippedTruncationSetLeft r`. -/
theorem measurable_clippedTruncationSetLeft (r d n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × ℝ ↦
      clippedTruncationSetLeft r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hsyn : Measurable (fun q : Euc d × (Fin n → ℝ) × (Fin n → Euc d) × (Fin n → ℝ) × ℝ ↦
      syntheticUnlabeledSample q.1 q.2.2.1 q.2.2.2.1) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [syntheticUnlabeledSample_def]
    exact (((continuous_fst.inner ((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_snd)))).add ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).measurable
  have hg : Measurable (fun q : Euc d × (Fin n → ℝ) × (Fin n → Euc d) × (Fin n → ℝ) × ℝ ↦
      greedyIntervalsLeft r q.2.1 (syntheticUnlabeledSample q.1 q.2.2.1 q.2.2.2.1)) :=
    (measurable_greedyIntervalsLeft r n).comp (measurable_fst.comp measurable_snd |>.prodMk hsyn)
  refine Measurable.of_eval fun i ↦ ?_
  simp_rw [clippedTruncationSetLeft_def]
  exact ((measurable_pi_apply i).comp hg).max
    ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).neg)

/-- Joint Borel measurability of `clippedTruncationSetRight r`. -/
theorem measurable_clippedTruncationSetRight (r d n : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin n → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × ℝ ↦
      clippedTruncationSetRight r q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hsyn : Measurable (fun q : Euc d × (Fin n → ℝ) × (Fin n → Euc d) × (Fin n → ℝ) × ℝ ↦
      syntheticUnlabeledSample q.1 q.2.2.1 q.2.2.2.1) := by
    refine Measurable.of_eval fun i ↦ ?_
    simp_rw [syntheticUnlabeledSample_def]
    exact (((continuous_fst.inner ((continuous_apply i).comp (continuous_fst.comp
      (continuous_snd.comp continuous_snd)))).add ((continuous_apply i).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).measurable
  have hg : Measurable (fun q : Euc d × (Fin n → ℝ) × (Fin n → Euc d) × (Fin n → ℝ) × ℝ ↦
      greedyIntervalsRight r q.2.1 (syntheticUnlabeledSample q.1 q.2.2.1 q.2.2.2.1)) :=
    (measurable_greedyIntervalsRight r n).comp (measurable_fst.comp measurable_snd |>.prodMk hsyn)
  refine Measurable.of_eval fun i ↦ ?_
  simp_rw [clippedTruncationSetRight_def]
  exact ((measurable_pi_apply i).comp hg).min
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

end ClippedEndpointExtraction

end Papers.arxiv_2602_12534

end
