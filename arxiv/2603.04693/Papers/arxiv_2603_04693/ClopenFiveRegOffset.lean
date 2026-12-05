module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenFiveRegGeom

import Mathlib.Tactic.Linarith

/-!
# Orbit Surgery Data, Notch Boxes, and Clopen Greedy Offset Coloring

This module formalizes 1D interval slicing, the orbit-level asymmetric notch surgery data
`OrbitSurgeryData`, notch and partner boxes, and the clopen greedy offset coloring realizing
uniform face separation for Section 7 of Su Gao and Steve Jackson, *On regulated partitions*
(`arXiv:2603.04693v1`). All results hold under standard Lean axioms.

## Main declarations

- 1D interval slicing:
  `Papers.arxiv_2603_04693.cutLo`,
  `Papers.arxiv_2603_04693.cutHi`.
- Orbit-level surgery data, notch boxes, and partner boxes:
  `Papers.arxiv_2603_04693.OrbitSurgeryData`,
  `Papers.arxiv_2603_04693.notchBox`,
  `Papers.arxiv_2603_04693.partner`,
  `Papers.arxiv_2603_04693.partnersOf`.
- Volume constants and clopen greedy offset coloring:
  `Papers.arxiv_2603_04693.cVolBox`,
  `Papers.arxiv_2603_04693.cBMax`,
  `Papers.arxiv_2603_04693.cEll`,
  `Papers.arxiv_2603_04693.cDMax`,
  `Papers.arxiv_2603_04693.divRegionMap_diam_and_bounded`,
  `Papers.arxiv_2603_04693.divRegionMap_fiber_mem_shiftClosed`,
  `Papers.arxiv_2603_04693.exists_clopen_greedy_offset`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 7: offset assignment and notch-box setup for the $3$-dimensional
  $5$-regulated partition.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (addFreePart intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. One-Dimensional Interval Slicing -/

section IntervalSlicing

/-- Lower endpoint of the subinterval of `[lo, hi]` containing `t` after cutting at `cuts`. -/
def cutLo (lo : ℤ) (cuts : Finset ℤ) (t : ℤ) : ℤ :=
  (insert lo (cuts.filter (· ≤ t))).max' (Finset.insert_nonempty _ _)
lemma cutLo_def (lo : ℤ) (cuts : Finset ℤ) (t : ℤ) :
    cutLo lo cuts t = (insert lo (cuts.filter (· ≤ t))).max' (Finset.insert_nonempty _ _) := by
  rfl

/-- Upper endpoint of the subinterval of `[lo, hi]` containing `t` after cutting at `cuts`. -/
def cutHi (hi : ℤ) (cuts : Finset ℤ) (t : ℤ) : ℤ :=
  (insert (hi + 1) (cuts.filter (t < ·))).min' (Finset.insert_nonempty _ _) - 1
lemma cutHi_def (hi : ℤ) (cuts : Finset ℤ) (t : ℤ) :
    cutHi hi cuts t =
      (insert (hi + 1) (cuts.filter (t < ·))).min' (Finset.insert_nonempty _ _) - 1 := by rfl

lemma cutLo_le_self {lo : ℤ} {cuts : Finset ℤ} {t : ℤ} (hlo : lo ≤ t) : cutLo lo cuts t ≤ t :=
  Finset.max'_le _ _ _ fun _ ha ↦
    (Finset.mem_insert.mp ha).elim (fun e ↦ e ▸ hlo) fun ha' ↦ (Finset.mem_filter.mp ha').2
lemma le_cutLo {lo : ℤ} {cuts : Finset ℤ} {t : ℤ} : lo ≤ cutLo lo cuts t :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)
lemma self_le_cutHi {hi : ℤ} {cuts : Finset ℤ} {t : ℤ} (hhi : t ≤ hi) : t ≤ cutHi hi cuts t := by
  have hle : t + 1 ≤ (insert (hi + 1) (cuts.filter (t < ·))).min' (Finset.insert_nonempty _ _) :=
    Finset.le_min' _ _ _ fun _ ha ↦ (Finset.mem_insert.mp ha).elim (fun _ ↦ by omega)
      fun ha' ↦ by have := (Finset.mem_filter.mp ha').2; omega
  dsimp only [cutHi]; omega
lemma cutHi_le {hi : ℤ} {cuts : Finset ℤ} {t : ℤ} : cutHi hi cuts t ≤ hi := by
  have := Finset.min'_le (insert (hi + 1) (cuts.filter (t < ·))) (hi + 1)
    (Finset.mem_insert_self _ _)
  dsimp only [cutHi]; omega
lemma cutLo_mem {lo : ℤ} {cuts : Finset ℤ} {t : ℤ} : cutLo lo cuts t ∈ insert lo cuts := by
  rcases Finset.mem_insert.mp (Finset.max'_mem (insert lo (cuts.filter (· ≤ t)))
    (Finset.insert_nonempty _ _)) with h | h
  · change cutLo lo cuts t = lo at h; rw [h]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
lemma cutHi_add_one_mem {hi : ℤ} {cuts : Finset ℤ} {t : ℤ} :
    cutHi hi cuts t + 1 ∈ insert (hi + 1) cuts := by
  have hdef : cutHi hi cuts t + 1 =
      (insert (hi + 1) (cuts.filter (t < ·))).min' (Finset.insert_nonempty _ _) := by
    dsimp only [cutHi]; omega
  rw [hdef]; rcases Finset.mem_insert.mp (Finset.min'_mem (insert (hi + 1) (cuts.filter (t < ·)))
    (Finset.insert_nonempty _ _)) with h | h
  · rw [h]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
lemma cutLo_cutHi_no_cut_between {lo hi : ℤ} {cuts : Finset ℤ} {t c : ℤ} (hc : c ∈ cuts) :
    c ≤ cutLo lo cuts t ∨ cutHi hi cuts t < c := by
  by_cases hct : c ≤ t
  · exact Or.inl (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hct⟩)))
  · right; have := Finset.min'_le (insert (hi + 1) (cuts.filter (t < ·))) c
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, by omega⟩))
    dsimp only [cutHi]; omega
lemma cutLo_eq_of_mem {lo hi : ℤ} {cuts : Finset ℤ} {t t' : ℤ} (hlo : lo ≤ t)
    (h1 : cutLo lo cuts t ≤ t') (h2 : t' ≤ cutHi hi cuts t) :
    cutLo lo cuts t' = cutLo lo cuts t := by
  have hfilt : cuts.filter (· ≤ t') = cuts.filter (· ≤ t) := by
    ext c; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hc, hct'⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hct⟩ ↦ ⟨hc, (Finset.le_max' _ _
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hct⟩))).trans h1⟩⟩
    rcases cutLo_cutHi_no_cut_between (lo := lo) (hi := hi) (t := t) hc with h | h
    · exact h.trans (cutLo_le_self hlo)
    · omega
  dsimp only [cutLo]; simp_rw [hfilt]
lemma cutHi_eq_of_mem {lo hi : ℤ} {cuts : Finset ℤ} {t t' : ℤ} (hhi : t ≤ hi)
    (h1 : cutLo lo cuts t ≤ t') (h2 : t' ≤ cutHi hi cuts t) :
    cutHi hi cuts t' = cutHi hi cuts t := by
  have hfilt : cuts.filter (t' < ·) = cuts.filter (t < ·) := by
    ext c; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hc, hct'⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, hct⟩ ↦ ⟨hc, by
      have := Finset.min'_le (insert (hi + 1) (cuts.filter (t < ·))) c
        (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hc, hct⟩))
      dsimp only [cutHi] at h2; omega⟩⟩
    rcases cutLo_cutHi_no_cut_between (lo := lo) (hi := hi) (t := t) hc with h | h
    · omega
    · exact (self_le_cutHi hhi).trans_lt h
  dsimp only [cutHi]; simp_rw [hfilt]
lemma cutLo_eq_of_not_mem {lo : ℤ} {cuts : Finset ℤ} {u : ℤ} (hu : u ∉ cuts) :
    cutLo lo cuts (u - 1) = cutLo lo cuts u := by
  have hfilt : cuts.filter (· ≤ u - 1) = cuts.filter (· ≤ u) := by
    ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, _⟩ ↦ ⟨hc, by omega⟩,
      fun ⟨hc, _⟩ ↦ ⟨hc, by have : c ≠ u := fun e ↦ hu (e ▸ hc); omega⟩⟩
  dsimp only [cutLo]; simp_rw [hfilt]
lemma cutHi_eq_of_not_mem {hi : ℤ} {cuts : Finset ℤ} {u : ℤ} (hu : u ∉ cuts) :
    cutHi hi cuts (u - 1) = cutHi hi cuts u := by
  have hfilt : cuts.filter (u - 1 < ·) = cuts.filter (u < ·) := by
    ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hc, _⟩ ↦ ⟨hc, by have : c ≠ u := fun e ↦ hu (e ▸ hc); omega⟩,
      fun ⟨hc, _⟩ ↦ ⟨hc, by omega⟩⟩
  dsimp only [cutHi]; simp_rw [hfilt]
lemma cutLo_lt_cutHi_of_sep {lo hi : ℤ} {cuts : Finset ℤ} {t : ℤ} (hlo : lo ≤ t) (hhi : t ≤ hi)
    (hlen : lo + 2 ≤ hi + 1) (hsep_bd : ∀ c ∈ cuts, lo + 2 ≤ c ∧ c + 2 ≤ hi + 1)
    (hsep_pair : ∀ c₁ ∈ cuts, ∀ c₂ ∈ cuts, c₁ ≠ c₂ → 2 ≤ |c₁ - c₂|) :
    cutLo lo cuts t + 1 ≤ cutHi hi cuts t := by
  have h1 := cutLo_le_self (cuts := cuts) hlo; have h2 := self_le_cutHi (cuts := cuts) hhi
  rcases Finset.mem_insert.mp (cutLo_mem (lo := lo) (cuts := cuts) (t := t)) with he1 | hc1 <;>
    rcases Finset.mem_insert.mp (cutHi_add_one_mem (hi := hi) (cuts := cuts) (t := t))
      with he2 | hc2
  · omega
  · have := (hsep_bd _ hc2).1; omega
  · have := (hsep_bd _ hc1).2; omega
  · have hsep := hsep_pair _ hc1 _ hc2 (by omega)
    rw [abs_sub_comm, abs_of_nonneg (by omega)] at hsep; omega
lemma cutLo_shift (lo : ℤ) (cuts : Finset ℤ) (t a : ℤ) :
    cutLo (lo + a) (cuts.image (· + a)) (t + a) = cutLo lo cuts t + a := by
  dsimp only [cutLo]
  have hset : insert (lo + a) ((cuts.image (· + a)).filter (· ≤ t + a)) =
      (insert lo (cuts.filter (· ≤ t))).image (· + a) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun e ↦ ⟨lo, Or.inl rfl, e.symm⟩) (fun ⟨⟨c, hc, e⟩, _⟩ ↦
      ⟨c, Or.inr ⟨hc, by omega⟩, e⟩), fun ⟨c, hc, e⟩ ↦ hc.elim (fun h ↦ Or.inl (by omega))
      (fun ⟨hc, _⟩ ↦ Or.inr ⟨⟨c, hc, e⟩, by omega⟩)⟩
  simp_rw [hset]; refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
    (Finset.le_max' ((insert lo (cuts.filter (· ≤ t))).image (· + a)) _
      (Finset.mem_image.mpr ⟨_, Finset.max'_mem _ (Finset.insert_nonempty _ _), rfl⟩))
  rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩; have := Finset.le_max' _ c hc; omega
lemma cutHi_shift (hi : ℤ) (cuts : Finset ℤ) (t a : ℤ) :
    cutHi (hi + a) (cuts.image (· + a)) (t + a) = cutHi hi cuts t + a := by
  dsimp only [cutHi]
  have hset : insert (hi + a + 1) ((cuts.image (· + a)).filter (t + a < ·)) =
      (insert (hi + 1) (cuts.filter (t < ·))).image (· + a) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun h ↦ h.elim (fun e ↦ ⟨hi + 1, Or.inl rfl, by omega⟩) (fun ⟨⟨c, hc, e⟩, _⟩ ↦
      ⟨c, Or.inr ⟨hc, by omega⟩, e⟩), fun ⟨c, hc, e⟩ ↦ hc.elim (fun h ↦ Or.inl (by omega))
      (fun ⟨hc, _⟩ ↦ Or.inr ⟨⟨c, hc, e⟩, by omega⟩)⟩
  simp_rw [hset]
  have hmin : ((insert (hi + 1) (cuts.filter (t < ·))).image (· + a)).min'
      ((Finset.insert_nonempty _ _).image _) =
      (insert (hi + 1) (cuts.filter (t < ·))).min' (Finset.insert_nonempty _ _) + a :=
    le_antisymm (Finset.min'_le ((insert (hi + 1) (cuts.filter (t < ·))).image (· + a)) _
        (Finset.mem_image.mpr ⟨_, Finset.min'_mem _ (Finset.insert_nonempty _ _), rfl⟩))
      (Finset.le_min' _ _ _ fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩; have := Finset.min'_le _ c hc; omega)
  omega

end IntervalSlicing

/-! ### 4. Orbit-Level Surgery Data, Notch Boxes, and Partner Boxes -/

section OrbitSurgeryBasics

/-- Orbit-level geometric and separation data for the asymmetric notch surgery on a
$3$-dimensional integer rectangular partition. -/
structure OrbitSurgeryData (B D_max : ℕ) where
  hB : 2 ≤ B
  /-- Underlying $3$-dimensional integer rectangular partition of the orbit. -/
  P : Set (GenIntRect 3)
  hP : IsIntRectPartition P
  /-- Map sending each integer lattice point to the unique rectangle of `P` containing it. -/
  piece : (Fin 3 → ℤ) → GenIntRect 3
  hpiece : ∀ w : Fin 3 → ℤ, piece w ∈ P ∧ w ∈ (piece w).toSet
  side_ge : ∀ R ∈ P, ∀ c : Fin 3, 16 * B + 19 ≤ R.sideLen c
  diam_le : ∀ R ∈ P, ∀ c : Fin 3, R.upper c - R.lower c ≤ (D_max : ℤ)
  /-- Predicate selecting troublesome corner vertices of `P`. -/
  isTr : (Fin 3 → ℤ) → Prop
  /-- Horizontal axis along which the local troublesome configuration is oriented at `v`. -/
  trAxis : (Fin 3 → ℤ) → Fin 3
  /-- Side orientation (`false`/`true`) of the troublesome vertex geometry at `v`. -/
  trSide : (Fin 3 → ℤ) → Bool
  /-- Assigned surgery notch-offset parameter `δ(v) ∈ [2, 2B]` at a troublesome vertex `v`. -/
  trDelta : (Fin 3 → ℤ) → ℕ
  tr_iff : ∀ v : Fin 3 → ℤ, isTr v ↔ IsTroublesome P v
  tr_geom : ∀ v : Fin 3 → ℤ, isTr v → TroublesomeGeom P v (trAxis v) (trSide v)
  tr_edge_dist : ∀ v : Fin 3 → ℤ, isTr v → ∀ R ∈ P,
    realCorner v ∈ Box.Icc (intRectCube R) →
    R.lower (trAxis v) < v (trAxis v) → v (trAxis v) < R.upper (trAxis v) + 1 →
    R.lower (trAxis v) + ((16 * B + 20 : ℕ) : ℤ) ≤ v (trAxis v) ∧
      v (trAxis v) + ((16 * B + 20 : ℕ) : ℤ) ≤ R.upper (trAxis v) + 1
  tr_same_edge_sep : ∀ v v' : Fin 3 → ℤ, isTr v → isTr v' → v ≠ v' →
    trAxis v = trAxis v' → trSide v = trSide v' →
    v (otherHoriz (trAxis v)) = v' (otherHoriz (trAxis v)) → v 2 = v' 2 →
    ((16 * B + 19 : ℕ) : ℤ) ≤ |v (trAxis v) - v' (trAxis v)|
  delta_bounds : ∀ v : Fin 3 → ℤ, isTr v → 2 ≤ trDelta v ∧ trDelta v ≤ 2 * B
  sep_old : ∀ v : Fin 3 → ℤ, isTr v → ∀ R ∈ P,
    (∃ w ∈ R.toSet, intVecSupDist w v ≤ 2 * D_max + 4) →
    ∀ (c : Fin 3) (s : Bool), ∀ f ∈ ({R.lower c, R.upper c + 1} : Set ℤ),
      2 ≤ |(v c + if s then (trDelta v : ℤ) else -(trDelta v : ℤ)) - f|
  sep_new : ∀ v v' : Fin 3 → ℤ, isTr v → isTr v' → v ≠ v' →
    intVecSupDist v v' ≤ 4 * D_max + 8 →
    ∀ (c : Fin 3) (s s' : Bool),
      2 ≤ |(v c + if s then (trDelta v : ℤ) else -(trDelta v : ℤ)) -
        (v' c + if s' then (trDelta v' : ℤ) else -(trDelta v' : ℤ))|

lemma OrbitSurgeryData.piece_eq_of_mem {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {w : Fin 3 → ℤ} (hR : R ∈ d.P) (hw : w ∈ R.toSet) :
    d.piece w = R := by
  by_contra hne
  exact Set.disjoint_left.mp ((isIntRectPartition_def d.P ▸ d.hP).2 (d.hpiece w).1 hR hne)
    (d.hpiece w).2 hw

lemma OrbitSurgeryData.side_z_ge {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} (hR : R ∈ d.P) (c : Fin 3) :
    ((16 * B + 19 : ℕ) : ℤ) ≤ R.upper c - R.lower c := by
  have h1 : ((16 * B + 19 : ℕ) : ℤ) ≤ (R.sideLen c : ℤ) := Int.ofNat_le.mpr (d.side_ge R hR c)
  have h2 := R.natCast_sideLen c; omega

/-- The notch box `L_v` placed around a troublesome point `v` on the straddling side `d.trSide v`
of `otherHoriz (d.trAxis v)`. -/
def notchBox {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (v : Fin 3 → ℤ) : GenIntRect 3 :=
  let c₁ := d.trAxis v; let s₂ := d.trSide v; let δ : ℤ := (max 1 (d.trDelta v) : ℕ)
  { lower := fun c ↦
      if c = c₁ then v c₁ - δ else if c = 2 then v 2 - δ else if s₂ then v c else v c - δ
    upper := fun c ↦
      if c = c₁ then v c₁ + δ - 1
      else if c = 2 then v 2 + δ - 1 else if s₂ then v c + δ - 1 else v c - 1
    le := fun c ↦ by
      have hδ : (1 : ℤ) ≤ δ := by dsimp only [δ]; exact_mod_cast le_max_left 1 (d.trDelta v)
      split_ifs <;> omega }

lemma notchBox_lower {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (v : Fin 3 → ℤ) (c : Fin 3) :
    (notchBox d v).lower c =
      let δ : ℤ := (max 1 (d.trDelta v) : ℕ)
      if c = d.trAxis v then v (d.trAxis v) - δ
      else if c = 2 then v 2 - δ else if d.trSide v then v c else v c - δ := by rfl

lemma notchBox_upper {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (v : Fin 3 → ℤ) (c : Fin 3) :
    (notchBox d v).upper c =
      let δ : ℤ := (max 1 (d.trDelta v) : ℕ)
      if c = d.trAxis v then v (d.trAxis v) + δ - 1
      else if c = 2 then v 2 + δ - 1 else if d.trSide v then v c + δ - 1 else v c - 1 := by rfl

lemma notchBox_lower_of_isTr {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v : Fin 3 → ℤ} (hv : d.isTr v) (c : Fin 3) :
    (notchBox d v).lower c =
      if c = d.trAxis v then v (d.trAxis v) - (d.trDelta v : ℤ)
      else if c = 2 then v 2 - (d.trDelta v : ℤ)
      else if d.trSide v then v c else v c - (d.trDelta v : ℤ) := by
  have h1 := (d.delta_bounds v hv).1
  have hmax : ((max 1 (d.trDelta v) : ℕ) : ℤ) = (d.trDelta v : ℤ) := by omega
  rw [notchBox_lower]; dsimp only; rw [hmax]

lemma notchBox_upper_of_isTr {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v : Fin 3 → ℤ} (hv : d.isTr v) (c : Fin 3) :
    (notchBox d v).upper c =
      if c = d.trAxis v then v (d.trAxis v) + (d.trDelta v : ℤ) - 1
      else if c = 2 then v 2 + (d.trDelta v : ℤ) - 1
      else if d.trSide v then v c + (d.trDelta v : ℤ) - 1 else v c - 1 := by
  have h1 := (d.delta_bounds v hv).1
  have hmax : ((max 1 (d.trDelta v) : ℕ) : ℤ) = (d.trDelta v : ℤ) := by omega
  rw [notchBox_upper]; dsimp only; rw [hmax]

lemma notchBox_sideLen {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v : Fin 3 → ℤ} (hv : d.isTr v) (c : Fin 3) : 1 ≤ (notchBox d v).sideLen c := by
  have hδ := (d.delta_bounds v hv).1; have hnat := (notchBox d v).natCast_sideLen c
  have hle : (1 : ℤ) ≤ (notchBox d v).upper c - (notchBox d v).lower c := by
    rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv]; split_ifs <;> omega
  omega

/-- The top (`sz = true`) or bottom (`sz = false`) straddling partner box of a troublesome point
`v`. -/
def partner {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (v : Fin 3 → ℤ) (sz : Bool) :
    GenIntRect 3 :=
  d.piece (cornerCell v fun c ↦
    if c = otherHoriz (d.trAxis v) then d.trSide v else if c = 2 then sz else true)

lemma partner_def {B D_max : ℕ} (d : OrbitSurgeryData B D_max) (v : Fin 3 → ℤ) (sz : Bool) :
    partner d v sz = d.piece (cornerCell v fun c ↦
      if c = otherHoriz (d.trAxis v) then d.trSide v else if c = 2 then sz else true) := by rfl

lemma partner_spec {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v : Fin 3 → ℤ} (hv : d.isTr v) (sz : Bool) :
    partner d v sz ∈ d.P ∧
    (if sz then (partner d v sz).lower 2 = v 2 else (partner d v sz).upper 2 + 1 = v 2) ∧
    (if d.trSide v then
      (partner d v sz).lower (otherHoriz (d.trAxis v)) = v (otherHoriz (d.trAxis v))
     else
      (partner d v sz).upper (otherHoriz (d.trAxis v)) + 1 = v (otherHoriz (d.trAxis v))) ∧
    (partner d v sz).lower (d.trAxis v) + ((16 * B + 20 : ℕ) : ℤ) ≤ v (d.trAxis v) ∧
    v (d.trAxis v) + ((16 * B + 20 : ℕ) : ℤ) ≤ (partner d v sz).upper (d.trAxis v) + 1 := by
  set R := partner d v sz
  rcases (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v hv) with ⟨hc1_ne2, piece', hpiece', _, hstruct⟩
  have hpeq : ∀ w, piece' w = d.piece w := fun w ↦
    (d.piece_eq_of_mem (hpiece' w).1 (hpiece' w).2).symm
  have h12 := (otherHoriz_ne_self hc1_ne2).symm; have h23 := otherHoriz_ne_two (d.trAxis v)
  let σ : Fin 3 → Bool := fun c ↦
    if c = otherHoriz (d.trAxis v) then d.trSide v else if c = 2 then sz else true
  have hR_mem : R ∈ d.P := (d.hpiece _).1; have hσ_mem : cornerCell v σ ∈ R.toSet := (d.hpiece _).2
  have hσ_c1 : ∀ b : Bool, cornerCell v (Function.update σ (d.trAxis v) b) ∈ R.toSet := fun b ↦ by
    have heq : d.piece (cornerCell v (Function.update σ (d.trAxis v) b)) = R := by
      change d.piece (cornerCell v (Function.update σ (d.trAxis v) b)) = d.piece (cornerCell v σ)
      rw [← hpeq, ← hpeq]
      refine (hstruct _ _).mpr ⟨by simp [Function.update_of_ne h12.symm],
        by simp [Function.update_of_ne hc1_ne2.symm], fun h ↦ ?_⟩
      rw [Function.update_of_ne h12.symm] at h
      have : σ (otherHoriz (d.trAxis v)) = d.trSide v := by simp [σ]
      rw [this] at h; cases hs : d.trSide v <;> simp [hs] at h
    rw [← heq]; exact (d.hpiece _).2
  have hstrad : R.lower (d.trAxis v) < v (d.trAxis v) ∧
      v (d.trAxis v) < R.upper (d.trAxis v) + 1 := by
    have ht := hσ_c1 true (d.trAxis v); have hf := hσ_c1 false (d.trAxis v)
    simp only [cornerCell_apply, Function.update_self, ↓reduceIte, Bool.false_eq_true] at ht hf
    omega
  have hface_of : ∀ (c : Fin 3), (c = otherHoriz (d.trAxis v) ∨ c = 2) →
      if σ c then R.lower c = v c else R.upper c + 1 = v c := fun c hc ↦ by
    have hin := hσ_mem c
    have hout : ¬ (R.lower c ≤ cornerCell v (Function.update σ c !(σ c)) c ∧
        cornerCell v (Function.update σ c !(σ c)) c ≤ R.upper c) := fun h ↦ by
      have hmem : cornerCell v (Function.update σ c !(σ c)) ∈ R.toSet := fun a ↦ by
        by_cases ha : a = c
        · subst ha; exact h
        · simpa [cornerCell_apply, Function.update_of_ne ha] using hσ_mem a
      have heq : piece' (cornerCell v (Function.update σ c !(σ c))) = piece' (cornerCell v σ) := by
        rw [hpeq, hpeq]; exact d.piece_eq_of_mem hR_mem hmem
      have hs := (hstruct _ _).mp heq
      rcases hc with rfl | rfl
      · have := hs.1; simp [Function.update_self] at this
      · have := hs.2.1; simp [Function.update_self] at this
    simp only [cornerCell_apply, Function.update_self] at hin hout
    cases hσc : σ c <;> simp only [hσc, Bool.false_eq_true, ↓reduceIte] at hin hout ⊢ <;>
      [simp only [Bool.not_false, ↓reduceIte] at hout;
       simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hout] <;> omega
  have hface_z : if sz then R.lower 2 = v 2 else R.upper 2 + 1 = v 2 := by
    have := hface_of 2 (Or.inr rfl); rwa [show σ 2 = sz by simp [σ, h23.symm]] at this
  have hface_c2 : if d.trSide v then R.lower (otherHoriz (d.trAxis v)) = v (otherHoriz (d.trAxis v))
      else R.upper (otherHoriz (d.trAxis v)) + 1 = v (otherHoriz (d.trAxis v)) := by
    have := hface_of (otherHoriz (d.trAxis v)) (Or.inl rfl)
    rwa [show σ (otherHoriz (d.trAxis v)) = d.trSide v by simp [σ]] at this
  have hvR : realCorner v ∈ Box.Icc (intRectCube R) :=
    mem_boxIcc_intRectCube_realCorner_iff.mpr fun c ↦ by
      rcases fin3_cases_horiz hc1_ne2 c with rfl | rfl | rfl
      · omega
      · cases h : d.trSide v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hface_c2 <;>
          have := R.le (otherHoriz (d.trAxis v)) <;> omega
      · cases sz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hface_z <;>
          have := R.le 2 <;> omega
  have hed := d.tr_edge_dist v hv R hR_mem hvR hstrad.1 hstrad.2
  exact ⟨hR_mem, hface_z, hface_c2, hed.1, hed.2⟩

lemma piece_eq_partner_of_mem_notchBox {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v w : Fin 3 → ℤ} (hv : d.isTr v) (hw : w ∈ (notchBox d v).toSet) :
    d.piece w = partner d v (decide (v 2 ≤ w 2)) := by
  have hc1_ne2 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v hv).1
  have h12 := (otherHoriz_ne_self hc1_ne2).symm; have h23 := otherHoriz_ne_two (d.trAxis v)
  have hδ := d.delta_bounds v hv; have hB := d.hB
  have hps := partner_spec d hv (decide (v 2 ≤ w 2))
  refine d.piece_eq_of_mem hps.1 fun c ↦ ?_
  have hwc := hw c; rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv] at hwc
  have hside := d.side_z_ge hps.1 c
  rcases fin3_cases_horiz hc1_ne2 c with rfl | rfl | rfl
  · simp only [↓reduceIte] at hwc; have := hps.2.2.2.1; have := hps.2.2.2.2; omega
  · simp only [h12.symm, h23, ↓reduceIte] at hwc; have hf := hps.2.2.1
    cases hs : d.trSide v <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hwc hf <;> omega
  · simp only [hc1_ne2.symm, ↓reduceIte] at hwc; have hf := hps.2.1
    by_cases hz : v 2 ≤ w 2
    · simp only [hz, decide_true, ↓reduceIte] at hf hside ⊢; omega
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hf hside ⊢; omega

lemma notchBox_disjoint {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {v v' : Fin 3 → ℤ} (hv : d.isTr v) (hv' : d.isTr v') (hne : v ≠ v') :
    Disjoint (notchBox d v).toSet (notchBox d v').toSet := by
  rw [Set.disjoint_left]; intro w hw hw'
  set sz := decide (v 2 ≤ w 2); set sz' := decide (v' 2 ≤ w 2)
  have hps1 := partner_spec d hv sz; rw [← piece_eq_partner_of_mem_notchBox d hv hw] at hps1
  have hps2 := partner_spec d hv' sz'; rw [← piece_eq_partner_of_mem_notchBox d hv' hw'] at hps2
  have hδ1 := d.delta_bounds v hv; have hδ2 := d.delta_bounds v' hv'; have hB := d.hB
  have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v hv).1
  have hc1' : d.trAxis v' ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v' hv').1
  have h12 := (otherHoriz_ne_self hc1).symm; have h23 := otherHoriz_ne_two (d.trAxis v)
  have hsz_eq : sz = sz' := by
    have hwz := hw 2; have hwz' := hw' 2
    rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv] at hwz
    rw [notchBox_lower_of_isTr d hv', notchBox_upper_of_isTr d hv'] at hwz'
    simp only [hc1.symm, hc1'.symm, ↓reduceIte] at hwz hwz'
    have := d.side_z_ge hps1.1 2; have hf1 := hps1.2.1; have hf2 := hps2.2.1
    cases h1 : sz <;> cases h2 : sz' <;>
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hf1 hf2 <;> first | rfl | omega
  have hv2_eq : v 2 = v' 2 := by
    have hf1 := hps1.2.1; have hf2 := hps2.2.1; rw [← hsz_eq] at hf2
    cases h1 : sz <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] at hf1 hf2 <;> omega
  by_cases hax : d.trAxis v = d.trAxis v'
  · by_cases hs : d.trSide v = d.trSide v'
    · have hc2_eq : v (otherHoriz (d.trAxis v)) = v' (otherHoriz (d.trAxis v)) := by
        have hf1 := hps1.2.2.1; have hf2 := hps2.2.2.1; rw [← hax, ← hs] at hf2
        cases h : d.trSide v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hf1 hf2 <;> omega
      have hsep := d.tr_same_edge_sep v v' hv hv' hne hax hs hc2_eq hv2_eq
      have hw1 := hw (d.trAxis v); have hw2 := hw' (d.trAxis v)
      rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv] at hw1
      rw [notchBox_lower_of_isTr d hv', notchBox_upper_of_isTr d hv', ← hax] at hw2
      simp only [↓reduceIte] at hw1 hw2
      rcases abs_cases (v (d.trAxis v) - v' (d.trAxis v)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · have hw1 := hw (otherHoriz (d.trAxis v)); have hw2 := hw' (otherHoriz (d.trAxis v))
      rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv] at hw1
      rw [notchBox_lower_of_isTr d hv', notchBox_upper_of_isTr d hv', ← hax] at hw2
      simp only [h12.symm, h23, ↓reduceIte] at hw1 hw2
      have hf1 := hps1.2.2.1; have hf2 := hps2.2.2.1; rw [← hax] at hf2
      have := d.side_z_ge hps1.1 (otherHoriz (d.trAxis v))
      cases h1 : d.trSide v <;> cases h2 : d.trSide v'
      · exact absurd (h1.trans h2.symm) hs
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hw1 hw2 hf1 hf2; omega
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hw1 hw2 hf1 hf2; omega
      · exact absurd (h1.trans h2.symm) hs
  · have hswap : otherHoriz (d.trAxis v') = d.trAxis v := by
      rcases fin3_cases_horiz hc1' (d.trAxis v) with h | h | h
      · exact absurd h hax
      · exact h.symm
      · exact absurd h hc1
    have hw1 := hw (d.trAxis v); have hw2 := hw' (d.trAxis v)
    rw [notchBox_lower_of_isTr d hv, notchBox_upper_of_isTr d hv] at hw1
    rw [notchBox_lower_of_isTr d hv', notchBox_upper_of_isTr d hv'] at hw2
    simp only [↓reduceIte, hax, hc1] at hw1 hw2
    have hf2 := hps2.2.2.1; rw [hswap] at hf2
    have := hps1.2.2.2.1; have := hps1.2.2.2.2
    cases h2 : d.trSide v' <;> simp only [h2, Bool.false_eq_true, ↓reduceIte] at hw2 hf2 <;> omega

/-- The finite set of troublesome points having `R` as their `sz`-partner box. -/
noncomputable def partnersOf {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    (R : GenIntRect 3) (sz : Bool) : Finset (Fin 3 → ℤ) := by
  classical
  exact (Fintype.piFinset fun c ↦ Finset.Icc (R.lower c) (R.upper c + 1)).filter
    fun v ↦ d.isTr v ∧ partner d v sz = R

lemma mem_partnersOf_iff {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} {sz : Bool} {v : Fin 3 → ℤ} :
    v ∈ partnersOf d R sz ↔ d.isTr v ∧ partner d v sz = R := by
  classical
  dsimp only [partnersOf]; rw [Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨hv, hpeq⟩ ↦ ⟨Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr ?_,
    hv, hpeq⟩⟩
  have hps := partner_spec d hv sz; rw [hpeq] at hps
  have hc1 : d.trAxis v ≠ 2 := (troublesomeGeom_def _ _ _ _ ▸ d.tr_geom v hv).1
  have := R.le c
  rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
  · omega
  · have hf := hps.2.2.1
    cases h : d.trSide v <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hf <;> omega
  · have hf := hps.2.1
    cases sz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hf <;> omega

lemma mem_partnersOf_dist_le {B D_max : ℕ} (d : OrbitSurgeryData B D_max)
    {R : GenIntRect 3} (hR : R ∈ d.P) {sz : Bool} {v : Fin 3 → ℤ}
    (hv : v ∈ partnersOf d R sz) {w : Fin 3 → ℤ} (hw : w ∈ R.toSet) :
    intVecSupDist w v ≤ D_max + 1 := by
  classical
  dsimp only [partnersOf] at hv
  have hbox := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]
  intro c; have := Finset.mem_Icc.mp (hbox c); have := hw c; have := d.diam_le R hR c
  change (w c - v c).natAbs ≤ D_max + 1; omega

end OrbitSurgeryBasics

/-! ### 5. Volume Bound and Clopen Greedy Offset Coloring -/

section GreedyOffset

/-- Volume constant bounding disjoint `cEll`-wide boxes inside a `5 * cDMax + 9` ball. -/
def cVolBox : ℕ := 3604519 ^ 3
lemma cVolBox_def : cVolBox = 3604519 ^ 3 := by rfl

/-- Upper half-bound `B` on notch offsets `δ ∈ [2, 2 * B]`. -/
def cBMax : ℕ := 324 * cVolBox + 2
lemma cBMax_def : cBMax = 324 * cVolBox + 2 := by rfl

/-- Side-length scale `ℓ = 16 * cBMax + 20` for `divPartition D` in dimension $3$. -/
def cEll : ℕ := 16 * cBMax + 20
lemma cEll_def : cEll = 16 * cBMax + 20 := by rfl

/-- Maximum coordinate diameter `2 * (adjRadius 3 cEll + adjMargin 3 cEll)` of boxes in
`divPartition D` at scale `cEll`. -/
def cDMax : ℕ := 2 * (adjRadius 3 cEll + adjMargin 3 cEll)
lemma cDMax_def : cDMax = 2 * (adjRadius 3 cEll + adjMargin 3 cEll) := by rfl

lemma divRegionMap_diam_and_bounded {ℓ K : ℕ} (hℓ : 1 ≤ ℓ)
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    (D : OrthogonalBoxData 3 ℓ K (X := X)) (x : X) :
    (∀ c : Fin 3, (divRegionMap D x).upper c - (divRegionMap D x).lower c ≤
      2 * (adjRadius 3 ℓ + adjMargin 3 ℓ)) ∧
    divRegionMap D x ∈ boundedRects 3 (2 * (adjRadius 3 ℓ + adjMargin 3 ℓ)) := by
  have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
    (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.2.1 x
  have hmem : divRegionMap D x ∈ orbitIntPartition 3 x (divPartition D) := by
    rw [divPartition_def, horb]; exact ⟨0, by simp⟩
  have h0 := divRegionMap_zero_mem D x
  have hy : (0 : Fin 3 → ℝ) ∈ Box.Icc (intRectCube (divRegionMap D x)) :=
    mem_boxIcc_iff.mpr fun c ↦ by
      simp only [Pi.zero_apply, intRectCube_lower, intRectCube_upper]
      have hc := h0 c; simp only [Pi.zero_apply] at hc
      have h1 : ((divRegionMap D x).lower c : ℝ) ≤ 0 := by exact_mod_cast hc.1
      have h2 : (0 : ℝ) ≤ ((divRegionMap D x).upper c : ℝ) := by exact_mod_cast hc.2
      exact ⟨by linarith, by linarith⟩
  obtain ⟨g0, j0, R0, hbox0, hsub0, _, _⟩ :=
    divPartition_piece_owner_and_provenance hℓ hfree D x 0 hmem hy
  have hdiam : ∀ c : Fin 3, (divRegionMap D x).upper c - (divRegionMap D x).lower c ≤
      2 * (adjRadius 3 ℓ + adjMargin 3 ℓ) := fun c ↦ by
    have h1 := (hsub0 (fun d ↦ ⟨le_rfl, (divRegionMap D x).le d⟩) c).1
    have h2 := (hsub0 (fun d ↦ ⟨(divRegionMap D x).le d, le_rfl⟩) c).2
    have hb := D.bounds _ _ _ hbox0 c; simp only [rectShift_lower, rectShift_upper] at h1 h2; omega
  refine ⟨hdiam, mem_boundedRects_iff.mpr ⟨fun c ↦ ?_, fun c ↦ ?_⟩⟩
  · have hc := h0 c; simp only [Pi.zero_apply] at hc; have := hdiam c; omega
  · have hc := h0 c; simp only [Pi.zero_apply] at hc; have := hdiam c; omega

lemma divRegionMap_fiber_mem_shiftClosed {K : ℕ}
    {X : Type*} [AddAction (Fin 3 → ℤ) X] (hfree : IsFreeAddAction 3 X)
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed 3 ℱ) (D : OrthogonalBoxData 3 cEll K (X := X))
    (hmeas : ∀ v : Option (Fin K × GenIntRect 3), {x : X | D.boxAt x = v} ∈ ℱ) (Q : GenIntRect 3) :
    {x : X | divRegionMap D x = Q} ∈ ℱ := by
  classical
  have ⟨hℱ_emp, _, hℱ_compl, hℱ_inter, _⟩ := (isShiftClosed_def 3 ℱ).mp hℱ
  have hℓ : 1 ≤ cEll := by rw [cEll_def]; omega
  by_cases hQb : Q ∈ boundedRects 3 cDMax
  · have hQ_lo := (mem_boundedRects_iff.mp hQb).1; have hQ_hi := (mem_boundedRects_iff.mp hQb).2
    have hfib_g : ∀ g : Fin 3 → ℤ, {x : X | g ∈ (divRegionMap D x).toSet} ∈ ℱ := fun g ↦ by
      have hrel := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
        (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.1 g
      rw [← hrel, ← divPartition_def]; exact divPartition_fiber_mem_shiftClosed hfree hℱ D hmeas g
    let B := supBallFinset 3 cDMax
    have heq : {x : X | divRegionMap D x = Q} =
        (⋂ g ∈ B.filter (fun g ↦ g ∈ Q.toSet), {x : X | g ∈ (divRegionMap D x).toSet}) ∩
        (⋂ g ∈ B.filter (fun g ↦ g ∉ Q.toSet), {x : X | g ∈ (divRegionMap D x).toSet}ᶜ) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
        Set.mem_compl_iff]
      constructor
      · rintro rfl; exact ⟨fun _ h ↦ h.2, fun _ h ↦ h.2⟩
      · rintro ⟨h1, h2⟩
        have hxb := (divRegionMap_diam_and_bounded hℓ hfree D x).2; rw [← cDMax_def] at hxb
        have hx_lo := (mem_boundedRects_iff.mp hxb).1; have hx_hi := (mem_boundedRects_iff.mp hxb).2
        have hiff : ∀ g ∈ B, g ∈ (divRegionMap D x).toSet ↔ g ∈ Q.toSet := fun g hg ↦
          ⟨fun hgx ↦ by by_contra hnq; exact h2 g ⟨hg, hnq⟩ hgx, fun hgQ ↦ h1 g ⟨hg, hgQ⟩⟩
        have hBmem : ∀ (v : Fin 3 → ℤ), (∀ c, -(cDMax : ℤ) ≤ v c ∧ v c ≤ cDMax) → v ∈ B :=
          fun v hv ↦ Descriptive.mem_supBallFinset_iff.mpr
            ((Descriptive.intVecSupNorm_le_iff v cDMax).mpr
              fun c ↦ natAbs_le_of_bounds (hv c).1 (hv c).2)
        have hQlo_in := (hiff Q.lower (hBmem _ hQ_lo)).mpr fun c ↦ ⟨le_rfl, Q.le c⟩
        have hQhi_in := (hiff Q.upper (hBmem _ hQ_hi)).mpr fun c ↦ ⟨Q.le c, le_rfl⟩
        have hxlo_in := (hiff _ (hBmem _ hx_lo)).mp fun c ↦ ⟨le_rfl, (divRegionMap D x).le c⟩
        have hxhi_in := (hiff _ (hBmem _ hx_hi)).mp fun c ↦ ⟨(divRegionMap D x).le c, le_rfl⟩
        ext c
        · exact le_antisymm (hQlo_in c).1 (hxlo_in c).1
        · exact le_antisymm (hxhi_in c).2 (hQhi_in c).2
    rw [heq]
    exact hℱ_inter (hℱ.biInter_mem _ fun g _ ↦ hfib_g g)
      (hℱ.biInter_mem _ fun g _ ↦ hℱ_compl (hfib_g g))
  · have hemp : {x : X | divRegionMap D x = Q} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hQb (hx ▸ (cDMax_def ▸ (divRegionMap_diam_and_bounded hℓ hfree D x).2))
    rw [hemp]; exact hℱ_emp

private lemma card_disjoint_boxes_le_cVolBox {S : Finset (GenIntRect 3)} {v : Fin 3 → ℤ}
    (hdisj : (S : Set (GenIntRect 3)).PairwiseDisjoint GenIntRect.toSet)
    (hside : ∀ R ∈ S, ∀ c : Fin 3, cEll - 1 ≤ R.sideLen c)
    (hball : ∀ R ∈ S, ∀ w ∈ R.toSet, intVecSupDist w v ≤ 5 * cDMax + 9) :
    S.card ≤ cVolBox := by
  classical
  let boxPts (R : GenIntRect 3) : Finset (Fin 3 → ℤ) :=
    Fintype.piFinset fun c ↦ Finset.Icc (R.lower c) (R.upper c)
  have hmem_pts : ∀ (R : GenIntRect 3) (w : Fin 3 → ℤ), w ∈ boxPts R ↔ w ∈ R.toSet := fun R w ↦ by
    simp only [boxPts, Fintype.mem_piFinset, Finset.mem_Icc, GenIntRect.mem_toSet]
  have hcard_box : ∀ R ∈ S, cEll ^ 3 ≤ (boxPts R).card := fun R hR ↦ by
    rw [Fintype.card_piFinset]
    have hprod : ∏ _c : Fin 3, cEll ≤ ∏ c : Fin 3, (Finset.Icc (R.lower c) (R.upper c)).card :=
      Finset.prod_le_prod fun c _ ↦ by
        rw [Int.card_Icc]; have hnat := R.natCast_sideLen c; have hs := hside R hR c
        have hle := R.le c; omega
    simpa using hprod
  have hpw : (S : Set (GenIntRect 3)).PairwiseDisjoint boxPts := fun R₁ h₁ R₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Set.disjoint_left.mp (hdisj h₁ h₂ hne)
      ((hmem_pts R₁ w).mp hw₁) ((hmem_pts R₂ w).mp hw₂)
  have hlow : S.card * cEll ^ 3 ≤ (S.biUnion boxPts).card := by
    rw [Finset.card_biUnion hpw]
    calc S.card * cEll ^ 3 = ∑ _R ∈ S, cEll ^ 3 := by simp
      _ ≤ ∑ R ∈ S, (boxPts R).card := Finset.sum_le_sum hcard_box
  let Ball := (supBallFinset 3 (5 * cDMax + 9)).image (· + v)
  have hsub : S.biUnion boxPts ⊆ Ball := fun w hw ↦ by
    obtain ⟨R, hRS, hwR⟩ := Finset.mem_biUnion.mp hw
    refine Finset.mem_image.mpr
      ⟨w - v, Descriptive.mem_supBallFinset_iff.mpr ?_, sub_add_cancel w v⟩
    rw [← Descriptive.intVecSupDist_def]; exact hball R hRS w ((hmem_pts R w).mp hwR)
  have hBall_card : Ball.card ≤ cVolBox * cEll ^ 3 := by
    have hsub2 : supBallFinset 3 (5 * cDMax + 9) ⊆
        Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(5 * cDMax + 9 : ℤ)) (5 * cDMax + 9) :=
      fun u hu ↦ Fintype.mem_piFinset.mpr fun c ↦ Finset.mem_Icc.mpr (by
        have := (Descriptive.intVecSupNorm_le_iff u _).mp
          (Descriptive.mem_supBallFinset_iff.mp hu) c
        omega)
    have hcube : (Fintype.piFinset fun _ : Fin 3 ↦
        Finset.Icc (-(5 * cDMax + 9 : ℤ)) (5 * cDMax + 9)).card =
        (2 * (5 * cDMax + 9) + 1) ^ 3 := by
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have hle1 : 2 * (5 * cDMax + 9) + 1 ≤ 3604519 * cEll := by
      have h1 : 1 ≤ cEll := by rw [cEll_def]; omega
      have hpow : (16 : ℕ) ^ 3 = 4096 := by norm_num
      rw [cDMax_def, adjRadius_def, adjMargin_def, hpow]; linarith
    calc Ball.card ≤ (supBallFinset 3 (5 * cDMax + 9)).card := Finset.card_image_le
      _ ≤ (2 * (5 * cDMax + 9) + 1) ^ 3 := (Finset.card_le_card hsub2).trans_eq hcube
      _ ≤ (3604519 * cEll) ^ 3 := Nat.pow_le_pow_left hle1 3
      _ = cVolBox * cEll ^ 3 := by rw [cVolBox_def, mul_pow]
  exact Nat.le_of_mul_le_mul_right (hlow.trans ((Finset.card_le_card hsub).trans hBall_card))
    (pow_pos (by rw [cEll_def]; omega) 3)

private def badDelta (target : ℤ) : Finset ℕ :=
  (Finset.Icc 2 (2 * cBMax)).filter fun δ ↦ |((δ : ℤ)) - target| < 2 ∨ |(-(δ : ℤ)) - target| < 2

private lemma card_badDelta_le_six (target : ℤ) : (badDelta target).card ≤ 6 := by
  have hsub : badDelta target ⊆
      {(target - 1).toNat, target.toNat, (target + 1).toNat,
       (-target - 1).toNat, (-target).toNat, (-target + 1).toNat} := fun δ hδ ↦ by
    obtain ⟨_, hcond⟩ := Finset.mem_filter.mp hδ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcond with h | h <;> rw [abs_lt] at h <;> omega
  refine (Finset.card_le_card hsub).trans ?_
  repeat' apply (Finset.card_insert_le _ _).trans (Nat.add_le_add_right _ 1)
  exact Finset.card_singleton _ |>.le

/-- Clopen greedy offset coloring on `F(2^{\mathbb{Z}^3})` realizing `sep_old` and `sep_new`
uniformly on every orbit of `divPartition D` at scale `cEll`. -/
theorem exists_clopen_greedy_offset {K : ℕ}
    (D : OrthogonalBoxData 3 cEll K (X := addFreePart Bool (Fin 3 → ℤ)))
    (hmeas : ∀ v : Option (Fin K × GenIntRect 3),
      IsClopen {x : addFreePart Bool (Fin 3 → ℤ) | D.boxAt x = v}) :
    ∃ col : addFreePart Bool (Fin 3 → ℤ) → ℕ,
      (∀ x, 2 ≤ col x ∧ col x ≤ 2 * cBMax) ∧
      (∀ k : ℕ, IsClopen {x | col x = k}) ∧
      (∀ x, ∀ R ∈ orbitIntPartition 3 x (divPartition D),
        (∃ w ∈ R.toSet, intVecSupDist w 0 ≤ 2 * cDMax + 4) →
        ∀ (c : Fin 3) (s : Bool) (lvl : ℤ), (lvl = R.lower c ∨ lvl = R.upper c + 1) →
        2 ≤ |(if s then (col x : ℤ) else -(col x : ℤ)) - lvl|) ∧
      (∀ x (g : Fin 3 → ℤ), g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 →
        IsTroublesome (orbitIntPartition 3 x (divPartition D)) 0 →
        IsTroublesome (orbitIntPartition 3 x (divPartition D)) g →
        ∀ (c : Fin 3) (s₁ s₂ : Bool),
        2 ≤ |(if s₁ then (col x : ℤ) else -(col x : ℤ)) -
          (g c + if s₂ then (col (g +ᵥ x) : ℤ) else -(col (g +ᵥ x) : ℤ))|) := by
  classical
  let X := addFreePart Bool (Fin 3 → ℤ)
  have hfree : IsFreeAddAction 3 X := isFreeAddAction_addFreePart 3
  have hℱ : IsShiftClosed 3 {A : Set X | IsClopen A} :=
    isShiftClosed_isClopen (isContinuousAddAction_addFreePart 3)
  have ⟨hℱ_emp, hℱ_univ, hℱ_compl, hℱ_inter, hℱ_shift⟩ := (isShiftClosed_def 3 _).mp hℱ
  have hℓ : 1 ≤ cEll := by rw [cEll_def]; omega
  let pieceOf (x : X) (w : Fin 3 → ℤ) : GenIntRect 3 := rectShift w (divRegionMap D (w +ᵥ x))
  have hpieceOf : ∀ x w, pieceOf x w ∈ orbitIntPartition 3 x (divPartition D) ∧
      w ∈ (pieceOf x w).toSet := fun x w ↦ by
    have horb := (isActionRegulatedPartition_of_regionMap hfree (divRegionMap D)
      (divRegionMap_zero_mem D) (fun a _ hg ↦ divRegionMap_shift D a hg)).2.2.1 x
    refine ⟨by rw [divPartition_def, horb]; exact ⟨w, rfl⟩,
      mem_rectShift_toSet_iff.mpr (by rw [sub_self]; exact divRegionMap_zero_mem D (w +ᵥ x))⟩
  have hisTr_iff : ∀ x v, IsTroublesome (orbitIntPartition 3 x (divPartition D)) v ↔
      5 < (Finset.univ.image fun σ : Fin 3 → Bool ↦ pieceOf x (cornerCell v σ)).card := fun x v ↦ by
    have hP := isIntRectPartition_orbitIntPartition hfree (isActionRegulatedPartition_divPartition
      hfree D) x
    rw [isTroublesome_def, partitionNum_eq_card_image_cellOf hP (pieceOf x) (hpieceOf x)]
    simp only [cellOf_realCorner]
  have hOld_card : ∀ (x : X) (r : ℕ), r ≤ 4 * cDMax + 9 →
      ((supBallFinset 3 r).image (pieceOf x)).card ≤ cVolBox := fun x r hr ↦ by
    have hP := isIntRectPartition_orbitIntPartition hfree (isActionRegulatedPartition_divPartition
      hfree D) x
    refine card_disjoint_boxes_le_cVolBox (v := 0) (fun R₁ h₁ R₂ h₂ hne ↦ by
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₁)
      obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h₂)
      exact (isIntRectPartition_def _ ▸ hP).2 (hpieceOf x w₁).1 (hpieceOf x w₂).1 hne)
      (fun R hR c ↦ by obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hR
                       rw [rectShift_sideLen]; exact divRegionMap_sideLen_ge hℓ D _ c)
      (fun R hR w' hw' ↦ by
        obtain ⟨w, hwB, rfl⟩ := Finset.mem_image.mp hR
        have hwB' := Descriptive.mem_supBallFinset_iff.mp hwB
        have hdiam := (divRegionMap_diam_and_bounded hℓ hfree D (w +ᵥ x)).1
        have hw0 := divRegionMap_zero_mem D (w +ᵥ x)
        have hww' : intVecSupDist w' w ≤ cDMax := by
          rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupNorm_le_iff]; intro c
          have h1 := (mem_rectShift_toSet_iff.mp hw') c; simp only [Pi.sub_apply] at h1
          have h2 := hw0 c; simp only [Pi.zero_apply] at h2; have hd := hdiam c
          rw [cDMax_def]; change (w' c - w c).natAbs ≤ _; omega
        have ht := intVecSupDist_triangle w' w 0
        have hw0d : intVecSupDist w 0 = intVecSupNorm w := by
          rw [Descriptive.intVecSupDist_def, sub_zero]
        omega)
  have hTr_card : ∀ x : X, ((supBallFinset 3 (4 * cDMax + 8)).filter
      fun v ↦ IsTroublesome (orbitIntPartition 3 x (divPartition D)) v).card ≤ 8 * cVolBox := by
    intro x
    let TrS := (supBallFinset 3 (4 * cDMax + 8)).filter
      fun v ↦ IsTroublesome (orbitIntPartition 3 x (divPartition D)) v
    let OldBig := (supBallFinset 3 (4 * cDMax + 9)).image (pieceOf x)
    have hP := isIntRectPartition_orbitIntPartition hfree (isActionRegulatedPartition_divPartition
      hfree D) x
    let tag : (Fin 3 → ℤ) → GenIntRect 3 × (Fin 3 → Bool) := fun v ↦
      if h : IsTroublesome (orbitIntPartition 3 x (divPartition D)) v then
        let p := (divPartition_troublesome_existsUnique_geom hℓ hfree D x h).choose
        let σ₀ : Fin 3 → Bool := fun c ↦ if c = otherHoriz p.1 then !p.2 else true
        (pieceOf x (cornerCell v σ₀), σ₀)
      else (pieceOf x 0, fun _ ↦ true)
    have hmap : Set.MapsTo tag (TrS : Set (Fin 3 → ℤ))
        ((OldBig ×ˢ (Finset.univ : Finset (Fin 3 → Bool)) : Finset _) : Set _) := fun v hv ↦ by
      obtain ⟨hvB, htr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true, tag, htr,
        ↓reduceDIte]
      refine Finset.mem_image_of_mem _ (Descriptive.mem_supBallFinset_iff.mpr ?_)
      have hvN := Descriptive.mem_supBallFinset_iff.mp hvB
      rw [Descriptive.intVecSupNorm_le_iff]; intro c
      have hc := (Descriptive.intVecSupNorm_le_iff v _).mp hvN c
      simp only [cornerCell_apply]; split_ifs <;> omega
    have hinj : Set.InjOn tag (TrS : Set (Fin 3 → ℤ)) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
      have htr1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
      have htr2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
      simp only [tag, htr1, htr2, ↓reduceDIte, Prod.mk.injEq] at heq
      have hcoord : ∀ {v : Fin 3 → ℤ}
          (htr : IsTroublesome (orbitIntPartition 3 x (divPartition D)) v),
          let p := (divPartition_troublesome_existsUnique_geom hℓ hfree D x htr).choose
          let σ₀ : Fin 3 → Bool := fun c ↦ if c = otherHoriz p.1 then !p.2 else true
          ∀ c : Fin 3, v c = if σ₀ c then (pieceOf x (cornerCell v σ₀)).lower c
            else (pieceOf x (cornerCell v σ₀)).upper c + 1 := fun {v} htr c ↦ by
        dsimp only
        set p := (divPartition_troublesome_existsUnique_geom hℓ hfree D x htr).choose
        set σ₀ : Fin 3 → Bool := fun c ↦ if c = otherHoriz p.1 then !p.2 else true
        have hg : TroublesomeGeom (orbitIntPartition 3 x (divPartition D)) v p.1 p.2 :=
          (divPartition_troublesome_existsUnique_geom hℓ hfree D x htr).choose_spec.1
        rw [troublesomeGeom_def] at hg
        rcases hg with ⟨hc1, piece', hpiece', _, hstruct⟩
        have hpeq : ∀ w, piece' w = pieceOf x w := fun w ↦ by
          by_contra hne
          exact Set.disjoint_left.mp ((isIntRectPartition_def _ ▸ hP).2 (hpiece' w).1
            (hpieceOf x w).1 hne) (hpiece' w).2 (hpieceOf x w).2
        have hne_f : pieceOf x (cornerCell v σ₀) ≠
            pieceOf x (cornerCell v (Function.update σ₀ c !(σ₀ c))) := fun e ↦ by
          rw [← hpeq, ← hpeq] at e; have hs := (hstruct _ _).mp e
          rcases fin3_cases_horiz hc1 c with rfl | rfl | rfl
          · have := hs.2.2 (by simp [σ₀]); simp at this
          · have := hs.1; simp at this
          · have := hs.2.1; simp at this
        have hmem := (hpieceOf x (cornerCell v σ₀)).2 c
        have hnot : ¬ cornerCell v (Function.update σ₀ c !(σ₀ c)) ∈
            (pieceOf x (cornerCell v σ₀)).toSet := fun hm ↦
          Set.disjoint_left.mp ((isIntRectPartition_def _ ▸ hP).2 (hpieceOf x _).1
            (hpieceOf x _).1 hne_f) hm (hpieceOf x _).2
        have hnot_c : ¬ ((pieceOf x (cornerCell v σ₀)).lower c ≤
            cornerCell v (Function.update σ₀ c !(σ₀ c)) c ∧
            cornerCell v (Function.update σ₀ c !(σ₀ c)) c ≤
            (pieceOf x (cornerCell v σ₀)).upper c) := fun hmc ↦ hnot fun a ↦ by
          by_cases ha : a = c
          · subst ha; exact hmc
          · simpa [cornerCell_apply, Function.update_of_ne ha] using
              (hpieceOf x (cornerCell v σ₀)).2 a
        simp only [cornerCell_apply, Function.update_self] at hmem hnot_c
        change v c = if σ₀ c then (pieceOf x (cornerCell v σ₀)).lower c
          else (pieceOf x (cornerCell v σ₀)).upper c + 1
        cases hσ : σ₀ c <;> simp only [hσ, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte] at hmem hnot_c ⊢ <;> omega
      funext c; rw [hcoord htr1 c, hcoord htr2 c, heq.1, heq.2]
    calc TrS.card ≤ (OldBig ×ˢ (Finset.univ : Finset (Fin 3 → Bool))).card :=
          Finset.card_le_card_of_injOn tag hmap hinj
      _ = OldBig.card * 8 := by simp
      _ ≤ cVolBox * 8 := Nat.mul_le_mul_right 8 (hOld_card x _ le_rfl)
      _ = 8 * cVolBox := Nat.mul_comm _ _
  have hr_pos : (0 : ℝ) < (4 * cDMax + 8 : ℝ) + 1 / 2 := by positivity
  obtain ⟨S, hS_cl, hS_sep, hS_cov⟩ := exists_clopen_marker_real 3 hr_pos
  let gs : List (Fin 3 → ℤ) := (supBallFinset 3 (4 * cDMax + 8)).toList
  let G (t : ℕ) : Set X := if h : t < gs.length then (fun x : X ↦ (-gs[t]) +ᵥ x) ⁻¹' S else ∅
  have hG_cl : ∀ t, IsClopen (G t) := fun t ↦ by
    dsimp only [G]; split_ifs
    · exact hℱ_shift _ hS_cl
    · exact hℱ_emp
  let U (t : ℕ) : Set X := ⋃ s ∈ Finset.range t, G s
  have hU_cl : ∀ t, IsClopen (U t) := fun t ↦ hℱ.biUnion_mem _ fun s _ ↦ hG_cl s
  have hstep : ∀ t : ℕ, ∃ col : X → ℕ,
      (∀ x, 2 ≤ col x ∧ col x ≤ 2 * cBMax) ∧ (∀ k : ℕ, IsClopen {x | col x = k}) ∧
      (∀ x ∈ U t, ∀ R ∈ orbitIntPartition 3 x (divPartition D),
        (∃ w ∈ R.toSet, intVecSupDist w 0 ≤ 2 * cDMax + 4) →
        ∀ (c : Fin 3) (s : Bool) (lvl : ℤ), (lvl = R.lower c ∨ lvl = R.upper c + 1) →
        2 ≤ |(if s then (col x : ℤ) else -(col x : ℤ)) - lvl|) ∧
      (∀ x ∈ U t, ∀ g : Fin 3 → ℤ, g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 → g +ᵥ x ∈ U t →
        IsTroublesome (orbitIntPartition 3 x (divPartition D)) 0 →
        IsTroublesome (orbitIntPartition 3 x (divPartition D)) g →
        ∀ (c : Fin 3) (s₁ s₂ : Bool), 2 ≤ |(if s₁ then (col x : ℤ) else -(col x : ℤ)) -
          (g c + if s₂ then (col (g +ᵥ x) : ℤ) else -(col (g +ᵥ x) : ℤ))|) := by
    intro t; induction t with
    | zero =>
      refine ⟨fun _ ↦ 2, fun _ ↦ ⟨le_rfl, by dsimp only; rw [cBMax_def]; omega⟩, fun k ↦ ?_,
        fun _ h ↦ by simp [U] at h, fun _ h ↦ by simp [U] at h⟩
      by_cases hk : 2 = k
      · subst hk; simpa using hℱ_univ
      · simpa [hk] using hℱ_emp
    | succ t ih =>
      obtain ⟨col, hbd, hcl, hold, hnew⟩ := ih
      let Vt : Set X := G t \ U t
      have hVt_cl : IsClopen Vt := hℱ.diff_mem (hG_cl t) (hU_cl t)
      let B_loc := supBallFinset 3 (4 * cDMax + 9)
      let F (x : X) : GenIntRect 3 × Bool × Bool × ℕ :=
        (divRegionMap D x, decide (x ∈ Vt), decide (x ∈ U t), col x)
      let SF : Finset (GenIntRect 3 × Bool × Bool × ℕ) :=
        boundedRects 3 cDMax ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.Icc 2 (2 * cBMax)
      have hF_mem : ∀ x, F x ∈ SF := fun x ↦ Finset.mem_product.mpr
        ⟨cDMax_def ▸ (divRegionMap_diam_and_bounded hℓ hfree D x).2,
         Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _,
           Finset.mem_Icc.mpr (hbd x)⟩⟩⟩
      have hF_fib : ∀ a ∈ SF, IsClopen {x | F x = a} := fun ⟨Q, b1, b2, k⟩ _ ↦ by
        have hdec : ∀ {A : Set X} [∀ x, Decidable (x ∈ A)],
            IsClopen A → ∀ b : Bool, IsClopen {x | decide (x ∈ A) = b} :=
          fun hA b ↦ by
            cases b
            · convert hA.compl using 1; ext x; simp
            · convert hA using 1; ext x; simp
        have hQ : IsClopen {x | divRegionMap D x = Q} :=
          divRegionMap_fiber_mem_shiftClosed hfree hℱ D hmeas Q
        convert ((hQ.inter (hdec hVt_cl b1)).inter (hdec (hU_cl t) b2)).inter (hcl k) using 1
        ext x
        exact ⟨fun h ↦ by cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩,
          fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ by dsimp [F]; rw [h1, h2, h3, h4]⟩
      let zRect : GenIntRect 3 := ⟨0, 0, fun _ ↦ le_rfl⟩
      let pOf (cfg : B_loc → GenIntRect 3 × Bool × Bool × ℕ) (w : Fin 3 → ℤ) : GenIntRect 3 :=
        if hw : w ∈ B_loc then rectShift w (cfg ⟨w, hw⟩).1 else zRect
      let oldN (cfg : B_loc → GenIntRect 3 × Bool × Bool × ℕ) : Finset (GenIntRect 3) :=
        (supBallFinset 3 (2 * cDMax + 4)).image (pOf cfg)
      let trN (cfg : B_loc → GenIntRect 3 × Bool × Bool × ℕ) : Finset (Fin 3 → ℤ) :=
        (supBallFinset 3 (4 * cDMax + 8)).filter fun g ↦
          g ≠ 0 ∧ (if hg : g ∈ B_loc then (cfg ⟨g, hg⟩).2.2.1 else false) = true ∧
          5 < (Finset.univ.image fun σ : Fin 3 → Bool ↦ pOf cfg (cornerCell g σ)).card
      let forbOf (cfg : B_loc → GenIntRect 3 × Bool × Bool × ℕ) : Finset ℕ :=
        ((oldN cfg).biUnion fun R ↦ Finset.univ.biUnion fun c : Fin 3 ↦
            badDelta (R.lower c) ∪ badDelta (R.upper c + 1)) ∪
          ((trN cfg).biUnion fun g ↦ Finset.univ.biUnion fun c : Fin 3 ↦
            let d' : ℤ := if hg : g ∈ B_loc then ((cfg ⟨g, hg⟩).2.2.2 : ℤ) else 2
            badDelta (g c + d') ∪ badDelta (g c - d'))
      let φ (cfg : B_loc → GenIntRect 3 × Bool × Bool × ℕ) : ℕ :=
        if (cfg ⟨0, Descriptive.mem_supBallFinset_iff.mpr (by simp)⟩).2.1 then
          if h : (Finset.Icc 2 (2 * cBMax) \ forbOf cfg).Nonempty then
            (Finset.Icc 2 (2 * cBMax) \ forbOf cfg).min' h
          else 2
        else (cfg ⟨0, Descriptive.mem_supBallFinset_iff.mpr (by simp)⟩).2.2.2
      let col' (x : X) : ℕ := φ (fun g ↦ F (g.1 +ᵥ x))
      have hp_eq : ∀ (x : X) (w : Fin 3 → ℤ), w ∈ B_loc →
          pOf (fun g ↦ F (g.1 +ᵥ x)) w = pieceOf x w := fun x w hw ↦ by
        simp [pOf, hw, F, pieceOf]
      have hforb_lt : ∀ x : X,
          (forbOf (fun g ↦ F (g.1 +ᵥ x))).card < (Finset.Icc 2 (2 * cBMax)).card := by
        intro x
        have hold_sub : oldN (fun g ↦ F (g.1 +ᵥ x)) ⊆
            (supBallFinset 3 (2 * cDMax + 4)).image (pieceOf x) := fun R hR ↦ by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hR
          have hwB : w ∈ B_loc := Descriptive.mem_supBallFinset_iff.mpr
            ((Descriptive.mem_supBallFinset_iff.mp hw).trans (by omega))
          rw [hp_eq x w hwB]; exact Finset.mem_image_of_mem _ hw
        have htr_sub : trN (fun g ↦ F (g.1 +ᵥ x)) ⊆ (supBallFinset 3 (4 * cDMax + 8)).filter
            fun v ↦ IsTroublesome (orbitIntPartition 3 x (divPartition D)) v := fun g hg ↦ by
          obtain ⟨hgB, _, _, h5⟩ := Finset.mem_filter.mp hg
          refine Finset.mem_filter.mpr ⟨hgB, (hisTr_iff x g).mpr ?_⟩
          have himg : (Finset.univ.image fun σ : Fin 3 → Bool ↦
              pOf (fun g ↦ F (g.1 +ᵥ x)) (cornerCell g σ)) =
              Finset.univ.image fun σ : Fin 3 → Bool ↦ pieceOf x (cornerCell g σ) :=
            Finset.image_congr fun σ _ ↦ hp_eq x (cornerCell g σ)
              (Descriptive.mem_supBallFinset_iff.mpr ((Descriptive.intVecSupNorm_le_iff _ _).mpr
                fun c ↦ by
                  have := (Descriptive.intVecSupNorm_le_iff g _).mp
                    (Descriptive.mem_supBallFinset_iff.mp hgB) c
                  simp only [cornerCell_apply]; cases σ c <;> simp <;> omega))
          rwa [← himg]
        have h1 : ((oldN (fun g ↦ F (g.1 +ᵥ x))).biUnion fun R ↦
            Finset.univ.biUnion fun c : Fin 3 ↦
              badDelta (R.lower c) ∪ badDelta (R.upper c + 1)).card ≤ 36 * cVolBox := by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ _R ∈ oldN (fun g ↦ F (g.1 +ᵥ x)), 36 :=
                Finset.sum_le_sum fun R _ ↦ Finset.card_biUnion_le.trans
                  ((Finset.sum_le_sum fun c _ ↦ (Finset.card_union_le _ _).trans
                    (Nat.add_le_add (card_badDelta_le_six _) (card_badDelta_le_six _))).trans
                    (by simp))
            _ ≤ 36 * cVolBox := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
                exact Nat.mul_le_mul_left 36 ((Finset.card_le_card hold_sub).trans
                  (hOld_card x _ (by omega)))
        have h2 : ((trN (fun g ↦ F (g.1 +ᵥ x))).biUnion fun g ↦
            Finset.univ.biUnion fun c : Fin 3 ↦
              let d' : ℤ := if hg : g ∈ B_loc then ((F (g +ᵥ x)).2.2.2 : ℤ) else 2
              badDelta (g c + d') ∪ badDelta (g c - d')).card ≤ 288 * cVolBox := by
          refine Finset.card_biUnion_le.trans ?_
          calc _ ≤ ∑ _g ∈ trN (fun g ↦ F (g.1 +ᵥ x)), 36 :=
                Finset.sum_le_sum fun g _ ↦ Finset.card_biUnion_le.trans
                  ((Finset.sum_le_sum fun c _ ↦ (Finset.card_union_le _ _).trans
                    (Nat.add_le_add (card_badDelta_le_six _) (card_badDelta_le_six _))).trans
                    (by simp))
            _ ≤ 288 * cVolBox := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
                have := (Finset.card_le_card htr_sub).trans (hTr_card x); omega
        have htot : (forbOf (fun g ↦ F (g.1 +ᵥ x))).card ≤ 324 * cVolBox :=
          (Finset.card_union_le _ _).trans ((Nat.add_le_add h1 h2).trans (by omega))
        have hIcc : (Finset.Icc 2 (2 * cBMax)).card = 2 * cBMax - 1 := by
          rw [Nat.card_Icc, cBMax_def]; omega
        rw [hIcc, cBMax_def]; omega
      have hne_avail : ∀ x, (Finset.Icc 2 (2 * cBMax) \ forbOf (fun g ↦ F (g.1 +ᵥ x))).Nonempty :=
        fun x ↦ Finset.card_pos.mp (by
          have h2 := Finset.le_card_sdiff (forbOf (fun g ↦ F (g.1 +ᵥ x))) (Finset.Icc 2 (2 * cBMax))
          have h3 := hforb_lt x; omega)
      have hcol'_vt : ∀ x ∈ Vt, col' x ∈ Finset.Icc 2 (2 * cBMax) ∧
          col' x ∉ forbOf (fun g ↦ F (g.1 +ᵥ x)) := fun x hx ↦ by
        have hmem := Finset.min'_mem _ (hne_avail x)
        have heq : col' x = (Finset.Icc 2 (2 * cBMax) \ forbOf (fun g ↦ F (g.1 +ᵥ x))).min'
            (hne_avail x) := by
          dsimp only [col', φ]
          simp [F, hx, hne_avail x]
        rw [heq]; exact Finset.mem_sdiff.mp hmem
      have hcol'_nvt : ∀ x ∉ Vt, col' x = col x := fun x hx ↦ by
        dsimp only [col', φ, F]; simp [hx]
      have hU_succ : U (t + 1) = U t ∪ Vt := by
        ext x; simp only [U, Vt, Finset.mem_range, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro ⟨s, hs, hx⟩; by_cases hst : s < t
          · exact Or.inl ⟨s, hst, hx⟩
          · have hst_eq : s = t := by omega
            rw [hst_eq] at hx
            by_cases hu : ∃ i, ∃ (_ : i < t), x ∈ G i
            · exact Or.inl hu
            · exact Or.inr ⟨hx, hu⟩
        · rintro (⟨s, hs, hx⟩ | ⟨hx, _⟩)
          · exact ⟨s, by omega, hx⟩
          · exact ⟨t, Nat.lt_succ_self t, hx⟩
      have hVt_sep : ∀ x ∈ Vt, ∀ g : Fin 3 → ℤ, g ≠ 0 → intVecSupNorm g ≤ 4 * cDMax + 8 →
          g +ᵥ x ∉ Vt := fun x hx g hne hgn hgx ↦ by
        have hxG := hx.1; have hgxG := hgx.1; dsimp only [G] at hxG hgxG
        split_ifs at hxG hgxG with ht
        · rw [isActionSeparated_def] at hS_sep
          have h1 := hS_sep ((-gs[t]) +ᵥ x) hxG ((-gs[t]) +ᵥ (g +ᵥ x)) hgxG
            (fun heq ↦ hne ((isFreeAddAction_def 3 X ▸ hfree) g ((-gs[t]) +ᵥ x) (by
              rw [← add_vadd, add_comm g, add_vadd]; exact heq.symm)))
            g (by rw [← add_vadd, add_comm g, add_vadd])
          have h2 : (intVecSupNorm g : ℝ) ≤ (4 * cDMax + 8 : ℝ) := by exact_mod_cast hgn
          linarith
        · exact hxG
      refine ⟨col', fun x ↦ by
        by_cases hx : x ∈ Vt
        · exact Finset.mem_Icc.mp (hcol'_vt x hx).1
        · rw [hcol'_nvt x hx]; exact hbd x,
        fun k ↦ hℱ.fiber_mem_of_local_rule hF_mem hF_fib B_loc φ k, ?_, ?_⟩
      · intro x hxU R hRP ⟨w, hwR, hdw⟩ c s lvl hlvl
        rw [hU_succ] at hxU
        rcases hxU with hxOld | hxVt
        · rw [hcol'_nvt x fun h ↦ h.2 hxOld]; exact hold x hxOld R hRP ⟨w, hwR, hdw⟩ c s lvl hlvl
        · have hnotf := (hcol'_vt x hxVt).2; have hcb := (hcol'_vt x hxVt).1
          have hwB : w ∈ supBallFinset 3 (2 * cDMax + 4) := by
            rw [Descriptive.mem_supBallFinset_iff, ← sub_zero w, ← Descriptive.intVecSupDist_def]
            exact hdw
          have hwBL : w ∈ B_loc := Descriptive.mem_supBallFinset_iff.mpr
            ((Descriptive.mem_supBallFinset_iff.mp hwB).trans (by omega))
          have hP := isIntRectPartition_orbitIntPartition hfree
            (isActionRegulatedPartition_divPartition hfree D) x
          have hReq : pieceOf x w = R := by
            by_contra hne
            exact Set.disjoint_left.mp ((isIntRectPartition_def _ ▸ hP).2 (hpieceOf x w).1 hRP hne)
              (hpieceOf x w).2 hwR
          have hbad : col' x ∉ badDelta lvl := fun hmem ↦ hnotf (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨R, Finset.mem_image.mpr ⟨w, hwB, (hp_eq x w hwBL).trans hReq⟩,
              Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hlvl.elim
                (fun e ↦ Finset.mem_union_left _ (e ▸ hmem))
                (fun e ↦ Finset.mem_union_right _ (e ▸ hmem))⟩⟩))
          by_contra hlt; push Not at hlt
          refine hbad (Finset.mem_filter.mpr ⟨hcb, ?_⟩)
          cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt
          · exact Or.inr hlt
          · exact Or.inl hlt
      · intro x hxU g hne hgn hgxU htr0 htrg c s₁ s₂
        rw [hU_succ] at hxU hgxU
        have hcheck : ∀ (y : X) (hyVt : y ∈ Vt) (h : Fin 3 → ℤ) (hhne : h ≠ 0)
            (hhn : intVecSupNorm h ≤ 4 * cDMax + 8) (hhyU : h +ᵥ y ∈ U t)
            (htrh : IsTroublesome (orbitIntPartition 3 y (divPartition D)) h) (a₁ a₂ : Bool),
            2 ≤ |(if a₁ then (col' y : ℤ) else -(col' y : ℤ)) -
              (h c + if a₂ then (col' (h +ᵥ y) : ℤ) else -(col' (h +ᵥ y) : ℤ))| := by
          intro y hyVt h hhne hhn hhyU htrh a₁ a₂
          have hnotf := (hcol'_vt y hyVt).2; have hcb := (hcol'_vt y hyVt).1
          rw [hcol'_nvt (h +ᵥ y) fun hm ↦ hm.2 hhyU]
          have hhB : h ∈ supBallFinset 3 (4 * cDMax + 8) :=
            Descriptive.mem_supBallFinset_iff.mpr hhn
          have hhBL : h ∈ B_loc := Descriptive.mem_supBallFinset_iff.mpr (hhn.trans (by omega))
          have h5 : 5 < (Finset.univ.image fun σ : Fin 3 → Bool ↦
              pOf (fun g ↦ F (g.1 +ᵥ y)) (cornerCell h σ)).card := by
            have h1 := (hisTr_iff y h).mp htrh
            have himg : (Finset.univ.image fun σ : Fin 3 → Bool ↦
                pOf (fun g ↦ F (g.1 +ᵥ y)) (cornerCell h σ)) =
                Finset.univ.image fun σ : Fin 3 → Bool ↦ pieceOf y (cornerCell h σ) :=
              Finset.image_congr fun σ _ ↦ hp_eq y (cornerCell h σ)
                (Descriptive.mem_supBallFinset_iff.mpr ((Descriptive.intVecSupNorm_le_iff _ _).mpr
                  fun k ↦ by
                    have := (Descriptive.intVecSupNorm_le_iff h _).mp hhn k
                    simp only [cornerCell_apply]; cases σ k <;> simp <;> omega))
            rwa [himg]
          have hbad : col' y ∉ badDelta (h c + if a₂ then (col (h +ᵥ y) : ℤ)
              else -(col (h +ᵥ y) : ℤ)) := fun hmem ↦ hnotf (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨h,
              Finset.mem_filter.mpr ⟨hhB, hhne, by simp [hhBL, F, hhyU], h5⟩,
              Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by
                dsimp only; simp only [hhBL, ↓reduceDIte, F]
                cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
                · exact Finset.mem_union_right _ (by simpa [sub_eq_add_neg] using hmem)
                · exact Finset.mem_union_left _ hmem⟩⟩))
          by_contra hlt; push Not at hlt
          refine hbad (Finset.mem_filter.mpr ⟨hcb, ?_⟩)
          cases a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt
          · exact Or.inr hlt
          · exact Or.inl hlt
        rcases hxU with hxOld | hxVt <;> rcases hgxU with hgxOld | hgxVt
        · rw [hcol'_nvt x fun h ↦ h.2 hxOld, hcol'_nvt (g +ᵥ x) fun h ↦ h.2 hgxOld]
          exact hnew x hxOld g hne hgn hgxOld htr0 htrg c s₁ s₂
        · have htr_neg : IsTroublesome (orbitIntPartition 3 (g +ᵥ x) (divPartition D)) (-g) := by
            rw [hisTr_iff] at htr0 ⊢
            have hcell_sh : ∀ σ : Fin 3 → Bool,
                pieceOf (g +ᵥ x) (cornerCell (-g) σ) =
                  rectShift (-g) (pieceOf x (cornerCell 0 σ)) :=
              fun σ ↦ by
                dsimp only [pieceOf]
                rw [← rectShift_add, show -g + cornerCell 0 σ = cornerCell (-g) σ from
                  funext fun k ↦ by simp [cornerCell_apply]; cases σ k <;> simp; ring]
                rw [show cornerCell (-g) σ +ᵥ (g +ᵥ x) = cornerCell 0 σ +ᵥ x by
                  rw [← add_vadd]; congr 1; ext k
                  simp [cornerCell_apply]; cases σ k <;> simp; ring]
            have heq : (Finset.univ.image fun σ : Fin 3 → Bool ↦
                pieceOf (g +ᵥ x) (cornerCell (-g) σ)) =
                (Finset.univ.image fun σ : Fin 3 → Bool ↦ pieceOf x (cornerCell 0 σ)).image
                  (rectShift (-g)) := by
              rw [Finset.image_image]; exact Finset.image_congr fun σ _ ↦ hcell_sh σ
            rw [heq, Finset.card_image_of_injective _ fun R₁ R₂ h ↦ by
              ext k
              · have := congr_arg (fun R : GenIntRect 3 ↦ R.lower k) h; simp at this; omega
              · have := congr_arg (fun R : GenIntRect 3 ↦ R.upper k) h; simp at this; omega]
            exact htr0
          have h := hcheck (g +ᵥ x) hgxVt (-g) (neg_ne_zero.mpr hne)
            (by rwa [Descriptive.intVecSupNorm_neg])
            (by simpa [← add_vadd] using hxOld) htr_neg s₂ s₁
          simp only [← add_vadd, neg_add_cancel, zero_vadd, Pi.neg_apply] at h
          rw [abs_sub_comm]; convert h using 2; cases s₁ <;> cases s₂ <;> simp <;> ring
        · exact hcheck x hxVt g hne hgn hgxOld htrg s₁ s₂
        · exact absurd hgxVt (hVt_sep x hxVt g hne hgn)
  obtain ⟨col, hbd, hcl, hold, hnew⟩ := hstep gs.length
  have hU_univ : ∀ x : X, x ∈ U gs.length := fun x ↦ by
    rw [isActionCovering_def] at hS_cov
    obtain ⟨y, hyS, h, hhy, hhn⟩ := hS_cov x
    have hle : intVecSupNorm (-h) ≤ 4 * cDMax + 8 := by
      rw [Descriptive.intVecSupNorm_neg]
      have : (intVecSupNorm h : ℝ) < (4 * cDMax + 8 : ℝ) + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hmem_l : -h ∈ gs := Finset.mem_toList.mpr (Descriptive.mem_supBallFinset_iff.mpr hle)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem_l
    refine Set.mem_iUnion₂.mpr ⟨idx, Finset.mem_range.mpr hidx, ?_⟩
    dsimp only [G]; simp only [hidx, ↓reduceDIte, Set.mem_preimage, hget, neg_neg, hhy]
    exact hyS
  exact ⟨col, hbd, hcl, fun x ↦ hold x (hU_univ x),
    fun x g hne hgn ↦ hnew x (hU_univ x) g hne hgn (hU_univ _)⟩

end GreedyOffset

end Papers.arxiv_2603_04693
