module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 3-torus: a return-map and odometer view", arXiv:2603.24708,
   https://arxiv.org/abs/2603.24708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24708.Prelims

/-!
# Route E Direction Assignment, Layer-0 Partition, and Transducer Reduction

Formalization of Section 4 (Route E layer-0 defect families, explicit Route E, primary, and
boundary no-go direction assignments, layer-0 partition, stall predicate, three-step transducer
reduction, and generic bulk lemma) of SangHyun Park, *"Hamilton decompositions of the directed
3-torus: a return-map and odometer view"* (`arXiv:2603.24708`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_24708.routeEX102`, `routeEX021`, `routeEX210`, `routeEY102`, `routeEY021`,
  `routeEY210Add`, `routeEY210`, `routeED_I`, `routeEE_I`, `routeED_II`, `routeEE_II`,
  `routeEF_I`, `routeEF_II`
- `Papers.arxiv_2603_24708.routeEDir`, `routeEPrimaryDir`, `routeEBoundaryNoGoDir`
- `Papers.arxiv_2603_24708.routeE_layer0_partition_caseI`, `routeE_layer0_partition_caseII`
- `Papers.arxiv_2603_24708.IsStall`, `wordCount`, `routeEWord`, `routeE_transducer`,
  `routeE_generic`

## Source correspondence

- `d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`:
  - Definition `\label{def:routeE-layer0-families}`: `routeEX102`–`routeEF_II`.
  - Definition `\label{def:routeE}` and Definition `\label{def:routeE-primary}`: `routeEDir`,
    `routeEPrimaryDir`, `routeEBoundaryNoGoDir`.
  - Lemma `\label{rem:layer0-partition}`: `routeE_layer0_partition_caseI`,
    `routeE_layer0_partition_caseII`.
  - Definition `\label{def:stall}`: `IsStall`.
  - Proposition `\label{prop:routeE-transducer}` and Lemma `\label{lem:routeE-generic}`:
    `routeE_transducer`, `routeE_generic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_24708

private lemma zmod_neg {m a : ℕ} (ha : a ≤ m) : ((m - a : ℕ) : ZMod m) = -(a : ZMod m) :=
  eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel ha, ZMod.natCast_self])
private lemma zmod_sub1 {m a : ℕ} (ha : a + 1 ≤ m) :
    ((m - 1 - a : ℕ) : ZMod m) = -1 - (a : ZMod m) := by
  rw [show m - 1 - a = m - (a + 1) by omega, zmod_neg (by omega)]; push_cast; ring
private lemma zmod_val {m a : ℕ} (ham : a < m) : ((a : ZMod m)).val = a := by
  have : NeZero m := ⟨by omega⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ham]
private lemma val_one {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m).val = 1 :=
  Nat.cast_one (R := ZMod m) ▸ zmod_val (by omega)
private lemma val_two {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m).val = 2 :=
  Nat.cast_two (R := ZMod m) ▸ zmod_val (by omega)
private lemma val_neg1 {m : ℕ} (hm : 2 ≤ m) : (-1 : ZMod m).val = m - 1 := by
  rw [← Nat.cast_one, ← zmod_neg (by omega : 1 ≤ m)]; exact zmod_val (by omega)
private lemma val_neg2 {m : ℕ} (hm : 3 ≤ m) : (-2 : ZMod m).val = m - 2 := by
  rw [← Nat.cast_two, ← zmod_neg (by omega : 2 ≤ m)]; exact zmod_val (by omega)

/-- Case I layer-0 defect family $X_{102}$. -/
def routeEX102 (m : ℕ) : Set (Vertex m) := {v | v = (0, 0, 0) ∨
  (layerS v = 0 ∧ v.2.1 = 1 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 2, -1)}
lemma routeEX102_def (m : ℕ) : routeEX102 m = {v | v = (0, 0, 0) ∨
    (layerS v = 0 ∧ v.2.1 = 1 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 2, -1)} := by rfl
@[simp, grind =] theorem mem_routeEX102_iff {m : ℕ} {v : Vertex m} : v ∈ routeEX102 m ↔
    v = (0, 0, 0) ∨ (layerS v = 0 ∧ v.2.1 = 1 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
      v = (-1, 2, -1) := by rfl
/-- Case I layer-0 defect family $X_{021}$. -/
def routeEX021 (m : ℕ) : Set (Vertex m) := {v | v = (0, 1, -1) ∨
  (layerS v = 0 ∧ v.2.2 = 0 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 0, 1)}
lemma routeEX021_def (m : ℕ) : routeEX021 m = {v | v = (0, 1, -1) ∨
    (layerS v = 0 ∧ v.2.2 = 0 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 0, 1)} := by rfl
@[simp, grind =] theorem mem_routeEX021_iff {m : ℕ} {v : Vertex m} : v ∈ routeEX021 m ↔
    v = (0, 1, -1) ∨ (layerS v = 0 ∧ v.2.2 = 0 ∧ 1 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
      v = (-1, 0, 1) := by rfl
/-- Case I layer-0 defect family $X_{210}$. -/
def routeEX210 (m : ℕ) : Set (Vertex m) :=
  {v | (layerS v = 0 ∧ v.1 = 0 ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 1) ∨ v = (1, 0, -1)}
lemma routeEX210_def (m : ℕ) : routeEX210 m = {v |
    (layerS v = 0 ∧ v.1 = 0 ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 1) ∨ v = (1, 0, -1)} := by rfl
@[simp, grind =] theorem mem_routeEX210_iff {m : ℕ} {v : Vertex m} : v ∈ routeEX210 m ↔
    (layerS v = 0 ∧ v.1 = 0 ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 1) ∨ v = (1, 0, -1) := by rfl
/-- Case II layer-0 defect family $Y_{102}$. -/
def routeEY102 (m : ℕ) : Set (Vertex m) := {v | v = (0, 0, 0) ∨
  (layerS v = 0 ∧ v.2.1 = 1 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 2, -1)}
lemma routeEY102_def (m : ℕ) : routeEY102 m = {v | v = (0, 0, 0) ∨
    (layerS v = 0 ∧ v.2.1 = 1 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 2, -1)} := by rfl
@[simp, grind =] theorem mem_routeEY102_iff {m : ℕ} {v : Vertex m} : v ∈ routeEY102 m ↔
    v = (0, 0, 0) ∨ (layerS v = 0 ∧ v.2.1 = 1 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
      v = (-1, 2, -1) := by rfl
/-- Case II layer-0 defect family $Y_{021}$. -/
def routeEY021 (m : ℕ) : Set (Vertex m) := {v | v = (0, 1, -1) ∨
  (layerS v = 0 ∧ v.2.2 = 0 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 0, 1)}
lemma routeEY021_def (m : ℕ) : routeEY021 m = {v | v = (0, 1, -1) ∨
    (layerS v = 0 ∧ v.2.2 = 0 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨ v = (-1, 0, 1)} := by rfl
@[simp, grind =] theorem mem_routeEY021_iff {m : ℕ} {v : Vertex m} : v ∈ routeEY021 m ↔
    v = (0, 1, -1) ∨ (layerS v = 0 ∧ v.2.2 = 0 ∧ 2 ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
      v = (-1, 0, 1) := by rfl
/-- The Case II repair enlargement $Y_{210}^{\mathrm{add}} \subseteq Y_{210}$. -/
def routeEY210Add (m : ℕ) : Set (Vertex m) := {v |
  (layerS v = 0 ∧ v.1 = 1 ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 2) ∨ v = (2, 0, -2) ∨ v = (2, -1, -1)}
lemma routeEY210Add_def (m : ℕ) : routeEY210Add m = {v | (layerS v = 0 ∧ v.1 = 1 ∧
    2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 2) ∨ v = (2, 0, -2) ∨ v = (2, -1, -1)} := by rfl
@[simp, grind =] theorem mem_routeEY210Add_iff {m : ℕ} {v : Vertex m} : v ∈ routeEY210Add m ↔
    (layerS v = 0 ∧ v.1 = 1 ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ m - 2) ∨
      v = (2, 0, -2) ∨ v = (2, -1, -1) := by rfl
/-- Case II layer-0 defect family $Y_{210} = X_{210} \cup Y_{210}^{\mathrm{add}}$. -/
def routeEY210 (m : ℕ) : Set (Vertex m) := routeEX210 m ∪ routeEY210Add m
lemma routeEY210_def (m : ℕ) : routeEY210 m = routeEX210 m ∪ routeEY210Add m := by rfl
@[simp, grind =] theorem mem_routeEY210_iff {m : ℕ} {v : Vertex m} :
    v ∈ routeEY210 m ↔ v ∈ routeEX210 m ∨ v ∈ routeEY210Add m := by rfl
/-- Case I isolated layer-0 defect set $D_{\mathrm{I}} = \{(-2, 1, 1)\}$. -/
def routeED_I (m : ℕ) : Set (Vertex m) := {(-2, 1, 1)}
lemma routeED_I_def (m : ℕ) : routeED_I m = {(-2, 1, 1)} := by rfl
@[simp, grind =] theorem mem_routeED_I_iff {m : ℕ} {v : Vertex m} :
    v ∈ routeED_I m ↔ v = (-2, 1, 1) := by rfl
/-- Case I isolated layer-0 defect set $E_{\mathrm{I}} = \{(-2, 2, 0)\}$. -/
def routeEE_I (m : ℕ) : Set (Vertex m) := {(-2, 2, 0)}
lemma routeEE_I_def (m : ℕ) : routeEE_I m = {(-2, 2, 0)} := by rfl
@[simp, grind =] theorem mem_routeEE_I_iff {m : ℕ} {v : Vertex m} :
    v ∈ routeEE_I m ↔ v = (-2, 2, 0) := by rfl
/-- Case II isolated layer-0 defect set $D_{\mathrm{II}} = \{(1, 1, -2), (-2, 1, 1)\}$. -/
def routeED_II (m : ℕ) : Set (Vertex m) := {(1, 1, -2), (-2, 1, 1)}
lemma routeED_II_def (m : ℕ) : routeED_II m = {(1, 1, -2), (-2, 1, 1)} := by rfl
@[simp, grind =] theorem mem_routeED_II_iff {m : ℕ} {v : Vertex m} :
    v ∈ routeED_II m ↔ v = (1, 1, -2) ∨ v = (-2, 1, 1) := by rfl
/-- Case II isolated layer-0 defect set $E_{\mathrm{II}} = \{(1, -1, 0), (-2, 2, 0)\}$. -/
def routeEE_II (m : ℕ) : Set (Vertex m) := {(1, -1, 0), (-2, 2, 0)}
lemma routeEE_II_def (m : ℕ) : routeEE_II m = {(1, -1, 0), (-2, 2, 0)} := by rfl
@[simp, grind =] theorem mem_routeEE_II_iff {m : ℕ} {v : Vertex m} :
    v ∈ routeEE_II m ↔ v = (1, -1, 0) ∨ v = (-2, 2, 0) := by rfl
/-- Default layer-0 region $F_{\mathrm{I}}$ in Case I. -/
def routeEF_I (m : ℕ) : Set (Vertex m) :=
  plane m 0 \ (routeEX102 m ∪ routeEX021 m ∪ routeEX210 m ∪ routeED_I m ∪ routeEE_I m)
lemma routeEF_I_def (m : ℕ) : routeEF_I m =
    plane m 0 \ (routeEX102 m ∪ routeEX021 m ∪ routeEX210 m ∪ routeED_I m ∪ routeEE_I m) := by rfl
theorem mem_routeEF_I_iff {m : ℕ} {v : Vertex m} : v ∈ routeEF_I m ↔ layerS v = 0 ∧
    v ∉ routeEX102 m ∧ v ∉ routeEX021 m ∧ v ∉ routeEX210 m ∧
      v ∉ routeED_I m ∧ v ∉ routeEE_I m := by
  simp only [routeEF_I_def, Set.mem_sdiff, Set.mem_union, mem_plane_iff, not_or]; tauto
/-- Default layer-0 region $F_{\mathrm{II}}$ in Case II. -/
def routeEF_II (m : ℕ) : Set (Vertex m) :=
  plane m 0 \ (routeEY102 m ∪ routeEY021 m ∪ routeEY210 m ∪ routeED_II m ∪ routeEE_II m)
lemma routeEF_II_def (m : ℕ) : routeEF_II m = plane m 0 \
    (routeEY102 m ∪ routeEY021 m ∪ routeEY210 m ∪ routeED_II m ∪ routeEE_II m) := by rfl
theorem mem_routeEF_II_iff {m : ℕ} {v : Vertex m} : v ∈ routeEF_II m ↔ layerS v = 0 ∧
    v ∉ routeEY102 m ∧ v ∉ routeEY021 m ∧ v ∉ routeEY210 m ∧
      v ∉ routeED_II m ∧ v ∉ routeEE_II m := by
  simp only [routeEF_II_def, Set.mem_sdiff, Set.mem_union, mem_plane_iff, not_or]; tauto

private lemma mem_line_j1 {m : ℕ} (hm : 6 ≤ m) (a : ℕ) (v : Vertex m) :
    (layerS v = 0 ∧ v.2.1 = 1 ∧ a ≤ v.1.val ∧ v.1.val ≤ m - 3) ↔
      ∃ i : ℕ, a ≤ i ∧ i ≤ m - 3 ∧ v = ((i : ZMod m), 1, ((m - 1 - i : ℕ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun ⟨hS, hv2, h1, h2⟩ ↦ ⟨v.1.val, h1, h2, Prod.ext (ZMod.natCast_zmod_val _).symm
    (Prod.ext hv2 ?_)⟩, fun ⟨i, h1, h2, h⟩ ↦ h ▸ ⟨?_, rfl, ?_, ?_⟩⟩
  · rw [zmod_sub1 (by omega : v.1.val + 1 ≤ m), ZMod.natCast_zmod_val]
    exact (eq_neg_of_add_eq_zero_right hS).trans (by rw [hv2]; ring)
  · rw [layerS_def, zmod_sub1 (by omega : i + 1 ≤ m)]; ring
  all_goals rwa [zmod_val (by omega : i < m)]
private lemma mem_line_k0 {m : ℕ} (hm : 6 ≤ m) (a : ℕ) (v : Vertex m) :
    (layerS v = 0 ∧ v.2.2 = 0 ∧ a ≤ v.1.val ∧ v.1.val ≤ m - 3) ↔
      ∃ i : ℕ, a ≤ i ∧ i ≤ m - 3 ∧ v = ((i : ZMod m), ((m - i : ℕ) : ZMod m), 0) := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨fun ⟨hS, hv3, h1, h2⟩ ↦ ⟨v.1.val, h1, h2, Prod.ext (ZMod.natCast_zmod_val _).symm
    (Prod.ext ?_ hv3)⟩, fun ⟨i, h1, h2, h⟩ ↦ h ▸ ⟨?_, rfl, ?_, ?_⟩⟩
  · rw [zmod_neg (ZMod.val_lt v.1).le, ZMod.natCast_zmod_val]
    exact eq_neg_of_add_eq_zero_right (by rw [← hS, layerS_def, hv3]; ring)
  · rw [layerS_def, zmod_neg (by omega : i ≤ m), add_zero, add_neg_cancel]
  all_goals rwa [zmod_val (by omega : i < m)]
private lemma mem_line_snd {m : ℕ} (hm : 6 ≤ m) {s u : ℕ} (hs : s ≤ 1) (hu : u ≤ m - 1)
    (v : Vertex m) : (layerS v = 0 ∧ v.1 = (s : ZMod m) ∧ 2 ≤ v.2.1.val ∧ v.2.1.val ≤ u) ↔
      ∃ j : ℕ, 2 ≤ j ∧ j ≤ u ∧ v = ((s : ZMod m), (j : ZMod m), ((m - s - j : ℕ) : ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  have hc : ∀ j ≤ m - 1, ((m - s - j : ℕ) : ZMod m) = -(s : ZMod m) - (j : ZMod m) := fun j hj ↦
    by rw [show m - s - j = m - (s + j) by omega, zmod_neg (by omega)]; push_cast; ring
  refine ⟨fun ⟨hS, hv1, h2, h3⟩ ↦ ⟨v.2.1.val, h2, h3, Prod.ext hv1 (Prod.ext
    (ZMod.natCast_zmod_val _).symm ?_)⟩, fun ⟨j, h2, h3, h⟩ ↦ h ▸ ⟨?_, rfl, ?_, ?_⟩⟩
  · rw [hc _ (by omega), ZMod.natCast_zmod_val]
    exact (eq_neg_of_add_eq_zero_right hS).trans (by rw [hv1]; ring)
  · rw [layerS_def, hc _ (by omega)]; ring
  all_goals rwa [zmod_val (by omega)]

theorem mem_routeEX102_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEX102 m ↔
    v = (0, 0, 0) ∨ (∃ i : ℕ, 1 ≤ i ∧ i ≤ m - 3 ∧
      v = ((i : ZMod m), 1, ((m - 1 - i : ℕ) : ZMod m))) ∨
      v = (((m - 1 : ℕ) : ZMod m), 2, ((m - 1 : ℕ) : ZMod m)) := by
  rw [mem_routeEX102_iff, zmod_neg (by omega : 1 ≤ m), Nat.cast_one]
  exact or_congr_right (or_congr_left (mem_line_j1 hm 1 v))
theorem mem_routeEX021_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEX021 m ↔
    v = (0, 1, ((m - 1 : ℕ) : ZMod m)) ∨ (∃ i : ℕ, 1 ≤ i ∧ i ≤ m - 3 ∧
      v = ((i : ZMod m), ((m - i : ℕ) : ZMod m), 0)) ∨ v = (((m - 1 : ℕ) : ZMod m), 0, 1) := by
  rw [mem_routeEX021_iff, zmod_neg (by omega : 1 ≤ m), Nat.cast_one]
  exact or_congr_right (or_congr_left (mem_line_k0 hm 1 v))
theorem mem_routeEX210_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEX210 m ↔
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ m - 1 ∧ v = (0, (j : ZMod m), ((m - j : ℕ) : ZMod m))) ∨
      v = (1, 0, ((m - 1 : ℕ) : ZMod m)) := by
  rw [mem_routeEX210_iff, zmod_neg (by omega : 1 ≤ m), Nat.cast_one]
  simpa using or_congr_left (mem_line_snd hm (s := 0) (u := m - 1) (by omega) le_rfl v)
theorem mem_routeEY102_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEY102 m ↔
    v = (0, 0, 0) ∨ (∃ i : ℕ, 2 ≤ i ∧ i ≤ m - 3 ∧
      v = ((i : ZMod m), 1, ((m - 1 - i : ℕ) : ZMod m))) ∨
      v = (((m - 1 : ℕ) : ZMod m), 2, ((m - 1 : ℕ) : ZMod m)) := by
  rw [mem_routeEY102_iff, zmod_neg (by omega : 1 ≤ m), Nat.cast_one]
  exact or_congr_right (or_congr_left (mem_line_j1 hm 2 v))
theorem mem_routeEY021_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEY021 m ↔
    v = (0, 1, ((m - 1 : ℕ) : ZMod m)) ∨ (∃ i : ℕ, 2 ≤ i ∧ i ≤ m - 3 ∧
      v = ((i : ZMod m), ((m - i : ℕ) : ZMod m), 0)) ∨ v = (((m - 1 : ℕ) : ZMod m), 0, 1) := by
  rw [mem_routeEY021_iff, zmod_neg (by omega : 1 ≤ m), Nat.cast_one]
  exact or_congr_right (or_congr_left (mem_line_k0 hm 2 v))
theorem mem_routeEY210Add_iff_exists {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} : v ∈ routeEY210Add m ↔
    (∃ j : ℕ, 2 ≤ j ∧ j ≤ m - 2 ∧ v = (1, (j : ZMod m), ((m - 1 - j : ℕ) : ZMod m))) ∨
      v = (2, 0, ((m - 2 : ℕ) : ZMod m)) ∨
      v = (2, ((m - 1 : ℕ) : ZMod m), ((m - 1 : ℕ) : ZMod m)) := by
  rw [mem_routeEY210Add_iff, zmod_neg (by omega : 2 ≤ m), zmod_neg (by omega : 1 ≤ m),
    Nat.cast_two, Nat.cast_one]
  simpa using or_congr_left (mem_line_snd hm (s := 1) (u := m - 2) (by omega) (by omega) v)

private lemma p0_eq {m : ℕ} (i k a b c : ZMod m) (h : a + b + c = 0) :
    ((i, -i - k, k) : Vertex m) = (a, b, c) ↔ (i, k) = (a, c) := by
  simp only [Prod.mk.injEq]; refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
  rw [h1, h3]; exact eq_of_sub_eq_zero (by rw [show -a - c - b = -(a + b + c) by ring, h, neg_zero])
private lemma neg_val_iff {m : ℕ} (hm : 3 ≤ m) (k : ZMod m) :
    (2 ≤ (-k).val ∧ (-k).val ≤ m - 1) ↔ (1 ≤ k.val ∧ k.val ≤ m - 2) := by
  have : NeZero m := ⟨by omega⟩; have := ZMod.val_lt k; conv_lhs => rw [← ZMod.natCast_zmod_val k]
  by_cases hk : k.val = 0; · simp [hk]
  rw [← zmod_neg (by omega : k.val ≤ m), zmod_val (by omega)]; omega
private lemma neg1_sub_val_iff {m : ℕ} (hm : 4 ≤ m) (k : ZMod m) :
    (2 ≤ (-1 - k).val ∧ (-1 - k).val ≤ m - 2) ↔ (1 ≤ k.val ∧ k.val ≤ m - 3) := by
  have : NeZero m := ⟨by omega⟩; have := ZMod.val_lt k; conv_lhs => rw [← ZMod.natCast_zmod_val k]
  by_cases hk : k.val ≤ m - 2
  · rw [← zmod_sub1 (by omega : k.val + 1 ≤ m), zmod_val (by omega)]; omega
  · rw [show k.val = m - 1 by omega, zmod_neg (by omega : 1 ≤ m), Nat.cast_one, sub_self,
      ZMod.val_zero]; omega

theorem p0Param_mem_routeEX102_iff {m : ℕ} (i k : ZMod m) : (p0Param m (i, k)).1 ∈ routeEX102 m ↔
    (i, k) = (0, 0) ∨ (i + k = -1 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (-1, -1) := by
  rw [mem_routeEX102_iff, p0Param_coe_apply, p0_eq i k 0 0 0 (by ring),
    p0_eq i k (-1) 2 (-1) (by ring)]
  exact or_congr_right (or_congr_left ⟨fun ⟨_, h2, h3⟩ ↦ ⟨by rw [← h2]; ring, h3⟩, fun ⟨h1, h2⟩ ↦
    ⟨by simp [layerS_def]; ring, by rw [show -i - k = -(i + k) by ring, h1, neg_neg], h2⟩⟩)
theorem p0Param_mem_routeEX021_iff {m : ℕ} (i k : ZMod m) : (p0Param m (i, k)).1 ∈ routeEX021 m ↔
    (i, k) = (0, -1) ∨ (k = 0 ∧ 1 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (-1, 1) := by
  rw [mem_routeEX021_iff, p0Param_coe_apply, p0_eq i k 0 1 (-1) (by ring),
    p0_eq i k (-1) 0 1 (by ring)]
  exact or_congr_right (or_congr_left ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [layerS_def]; ring, h⟩⟩)
theorem p0Param_mem_routeEX210_iff {m : ℕ} (hm : 6 ≤ m) (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeEX210 m ↔
      (i = 0 ∧ 1 ≤ k.val ∧ k.val ≤ m - 2) ∨ (i, k) = (1, -1) := by
  have hn := neg_val_iff (m := m) (by omega) k
  rw [mem_routeEX210_iff, p0Param_coe_apply, p0_eq i k 1 0 (-1) (by ring)]
  exact or_congr_left ⟨by rintro ⟨_, rfl, h⟩; exact ⟨rfl, hn.mp (by simpa using h)⟩,
    by rintro ⟨rfl, h⟩; exact ⟨by simp [layerS_def], rfl, by simpa using hn.mpr h⟩⟩
theorem p0Param_mem_routeEY102_iff {m : ℕ} (i k : ZMod m) : (p0Param m (i, k)).1 ∈ routeEY102 m ↔
    (i, k) = (0, 0) ∨ (i + k = -1 ∧ 2 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (-1, -1) := by
  rw [mem_routeEY102_iff, p0Param_coe_apply, p0_eq i k 0 0 0 (by ring),
    p0_eq i k (-1) 2 (-1) (by ring)]
  exact or_congr_right (or_congr_left ⟨fun ⟨_, h2, h3⟩ ↦ ⟨by rw [← h2]; ring, h3⟩, fun ⟨h1, h2⟩ ↦
    ⟨by simp [layerS_def]; ring, by rw [show -i - k = -(i + k) by ring, h1, neg_neg], h2⟩⟩)
theorem p0Param_mem_routeEY021_iff {m : ℕ} (i k : ZMod m) : (p0Param m (i, k)).1 ∈ routeEY021 m ↔
    (i, k) = (0, -1) ∨ (k = 0 ∧ 2 ≤ i.val ∧ i.val ≤ m - 3) ∨ (i, k) = (-1, 1) := by
  rw [mem_routeEY021_iff, p0Param_coe_apply, p0_eq i k 0 1 (-1) (by ring),
    p0_eq i k (-1) 0 1 (by ring)]
  exact or_congr_right (or_congr_left ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [layerS_def]; ring, h⟩⟩)
theorem p0Param_mem_routeEY210Add_iff {m : ℕ} (hm : 6 ≤ m) (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeEY210Add m ↔
      (i = 1 ∧ 1 ≤ k.val ∧ k.val ≤ m - 3) ∨ (i, k) = (2, -2) ∨ (i, k) = (2, -1) := by
  rw [mem_routeEY210Add_iff, p0Param_coe_apply, p0_eq i k 2 0 (-2) (by ring),
    p0_eq i k 2 (-1) (-1) (by ring)]
  refine or_congr_left ⟨fun ⟨_, h1, h⟩ ↦ ⟨h1, (neg1_sub_val_iff (by omega) k).mp (h1 ▸ h)⟩,
    fun ⟨h1, h⟩ ↦ ⟨by simp [layerS_def]; ring, h1, h1.symm ▸ (neg1_sub_val_iff (by omega) k).mpr h⟩⟩
theorem p0Param_mem_routeEY210_iff {m : ℕ} (hm : 6 ≤ m) (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeEY210 m ↔
      (i = 0 ∧ 1 ≤ k.val ∧ k.val ≤ m - 2) ∨ (i = 1 ∧ 1 ≤ k.val ∧ k.val ≤ m - 3) ∨
        (i, k) = (1, -1) ∨ (i, k) = (2, -2) ∨ (i, k) = (2, -1) := by
  rw [mem_routeEY210_iff, p0Param_mem_routeEX210_iff hm, p0Param_mem_routeEY210Add_iff hm]; tauto
theorem p0Param_mem_routeED_I_iff {m : ℕ} (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeED_I m ↔ (i, k) = (-2, 1) := by
  rw [mem_routeED_I_iff, p0Param_coe_apply, p0_eq i k (-2) 1 1 (by ring)]
theorem p0Param_mem_routeEE_I_iff {m : ℕ} (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeEE_I m ↔ (i, k) = (-2, 0) := by
  rw [mem_routeEE_I_iff, p0Param_coe_apply, p0_eq i k (-2) 2 0 (by ring)]
theorem p0Param_mem_routeED_II_iff {m : ℕ} (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeED_II m ↔ (i, k) = (1, -2) ∨ (i, k) = (-2, 1) := by
  rw [mem_routeED_II_iff, p0Param_coe_apply, p0_eq i k 1 1 (-2) (by ring),
    p0_eq i k (-2) 1 1 (by ring)]
theorem p0Param_mem_routeEE_II_iff {m : ℕ} (i k : ZMod m) :
    (p0Param m (i, k)).1 ∈ routeEE_II m ↔ (i, k) = (1, 0) ∨ (i, k) = (-2, 0) := by
  rw [mem_routeEE_II_iff, p0Param_coe_apply, p0_eq i k 1 (-1) 0 (by ring),
    p0_eq i k (-2) 2 0 (by ring)]

/-- Direction triple `(a, b, d)` encoded as a function `Fin 3 → Fin 3`. -/
def dirTriple (a b d c : Fin 3) : Fin 3 := match c.val with | 0 => a | 1 => b | _ => d
lemma dirTriple_def (a b d c : Fin 3) :
    dirTriple a b d c = match c.val with | 0 => a | 1 => b | _ => d := by rfl
@[simp, grind =] theorem dirTriple_zero (a b d : Fin 3) : dirTriple a b d 0 = a := by rfl
@[simp, grind =] theorem dirTriple_one (a b d : Fin 3) : dirTriple a b d 1 = b := by rfl
@[simp, grind =] theorem dirTriple_two (a b d : Fin 3) : dirTriple a b d 2 = d := by rfl
theorem dirTriple_bijective {a b d : Fin 3} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Function.Bijective (dirTriple a b d) := by
  refine (Fintype.bijective_iff_injective_and_card (dirTriple a b d)).mpr ⟨fun x y hxy ↦ ?_, rfl⟩
  fin_cases x <;> fin_cases y <;> simp_all

/-- Case I (`m ≡ 0, 2 (mod 6)`) layer-0 direction assignment rule. -/
noncomputable def routeELayer0CaseI (m : ℕ) (v : Vertex m) (c : Fin 3) : Fin 3 := by
  classical exact if v ∈ routeEX102 m then dirTriple 1 0 2 c
    else if v ∈ routeEX021 m then dirTriple 0 2 1 c else if v ∈ routeEX210 m then dirTriple 2 1 0 c
    else if v ∈ routeED_I m then dirTriple 0 1 2 c else if v ∈ routeEE_I m then dirTriple 2 0 1 c
    else dirTriple 1 2 0 c
/-- Case II (`m ≡ 4 (mod 6)`) layer-0 direction assignment rule. -/
noncomputable def routeELayer0CaseII (m : ℕ) (v : Vertex m) (c : Fin 3) : Fin 3 := by
  classical exact if v ∈ routeEY102 m then dirTriple 1 0 2 c
    else if v ∈ routeEY021 m then dirTriple 0 2 1 c else if v ∈ routeEY210 m then dirTriple 2 1 0 c
    else if v ∈ routeED_II m then dirTriple 0 1 2 c else if v ∈ routeEE_II m then dirTriple 2 0 1 c
    else dirTriple 1 2 0 c

private lemma bij_cI (m : ℕ) (v : Vertex m) : Function.Bijective (routeELayer0CaseI m v) := by
  classical unfold routeELayer0CaseI; split_ifs <;> apply dirTriple_bijective <;> decide
private lemma bij_cII (m : ℕ) (v : Vertex m) : Function.Bijective (routeELayer0CaseII m v) := by
  classical unfold routeELayer0CaseII; split_ifs <;> apply dirTriple_bijective <;> decide
private def routeEHighDir {m : ℕ} (v : Vertex m) (c : Fin 3) : Fin 3 :=
  if layerS v = 1 then if v.1 = 0 then dirTriple 1 0 2 c else dirTriple 2 0 1 c
  else if layerS v = 2 then if v.2.1 = 0 then dirTriple 2 1 0 c else dirTriple 0 1 2 c else c
private lemma bij_high {m : ℕ} (v : Vertex m) : Function.Bijective (routeEHighDir v) := by
  unfold routeEHighDir; split_ifs; all_goals first
    | exact dirTriple_bijective (by decide) (by decide) (by decide) | exact Function.bijective_id

/-- Raw Route E direction function `Fin 3 → Vertex m → Fin 3`. -/
noncomputable def routeERawDir (m : ℕ) (c : Fin 3) (v : Vertex m) : Fin 3 :=
  if layerS v = 0 then if m % 6 = 4 then routeELayer0CaseII m v c else routeELayer0CaseI m v c
  else routeEHighDir v c
theorem routeERawDir_isDirectionAssignment (m : ℕ) : IsDirectionAssignment (routeERawDir m) :=
  fun v ↦ by unfold routeERawDir; split_ifs; exacts [bij_cII m v, bij_cI m v, bij_high v]
/-- The explicit Route E `DirectionAssignment m`. -/
noncomputable def routeEDir (m : ℕ) : DirectionAssignment m :=
  DirectionAssignment.mk (routeERawDir m) (routeERawDir_isDirectionAssignment m)
lemma routeEDir_def (m : ℕ) : routeEDir m =
    DirectionAssignment.mk (routeERawDir m) (routeERawDir_isDirectionAssignment m) := by rfl

private noncomputable def routeEPrimaryRawDir (m : ℕ) (c : Fin 3) (v : Vertex m) : Fin 3 :=
  if layerS v = 0 then routeELayer0CaseI m v c else routeEHighDir v c
private lemma pri_isDir (m : ℕ) : IsDirectionAssignment (routeEPrimaryRawDir m) :=
  fun v ↦ by unfold routeEPrimaryRawDir; split_ifs; exacts [bij_cI m v, bij_high v]
/-- The primary Route E geometry `DirectionAssignment m`. -/
noncomputable def routeEPrimaryDir (m : ℕ) : DirectionAssignment m :=
  DirectionAssignment.mk (routeEPrimaryRawDir m) (pri_isDir m)

private noncomputable def routeEBoundaryNoGoRawDir (m : ℕ) (c : Fin 3) (v : Vertex m) : Fin 3 := by
  classical exact if layerS v = 0 then
    if v ∈ routeEY210Add m then dirTriple 1 2 0 c else routeELayer0CaseII m v c
  else routeEHighDir v c
private lemma bng_isDir (m : ℕ) : IsDirectionAssignment (routeEBoundaryNoGoRawDir m) := fun v ↦ by
  classical unfold routeEBoundaryNoGoRawDir; split_ifs
  exacts [dirTriple_bijective (by decide) (by decide) (by decide), bij_cII m v, bij_high v]
/-- The auxiliary boundary no-go `DirectionAssignment m`. -/
noncomputable def routeEBoundaryNoGoDir (m : ℕ) : DirectionAssignment m :=
  DirectionAssignment.mk (routeEBoundaryNoGoRawDir m) (bng_isDir m)

private lemma one_ne0 {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := fun h ↦ by
  have := congrArg ZMod.val h; rw [val_one hm, ZMod.val_zero] at this; omega
private lemma two_ne0 {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := fun h ↦ by
  have := congrArg ZMod.val h; rw [val_two hm, ZMod.val_zero] at this; omega
private lemma two_ne1 {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 1 := fun h ↦ by
  have := congrArg ZMod.val h; rw [val_two hm, val_one (by omega)] at this; omega

theorem routeEDir_dir_layerZero_caseI {m : ℕ} (hm6 : m % 6 ≠ 4) {v : Vertex m} (hv : layerS v = 0)
    (c : Fin 3) : (routeEDir m).dir c v = routeELayer0CaseI m v c := by
  simp [routeEDir, routeERawDir, hv, hm6]
theorem routeEDir_dir_layerZero_caseII {m : ℕ} (hm6 : m % 6 = 4) {v : Vertex m} (hv : layerS v = 0)
    (c : Fin 3) : (routeEDir m).dir c v = routeELayer0CaseII m v c := by
  simp [routeEDir, routeERawDir, hv, hm6]
theorem routeEDir_dir_layerOne {m : ℕ} (hm : 2 ≤ m) {v : Vertex m} (hv : layerS v = 1)
    (c : Fin 3) : (routeEDir m).dir c v =
      if v.1 = 0 then dirTriple 1 0 2 c else dirTriple 2 0 1 c := by
  simp [routeEDir, routeERawDir, routeEHighDir, hv, one_ne0 hm]
theorem routeEDir_dir_layerTwo {m : ℕ} (hm : 3 ≤ m) {v : Vertex m} (hv : layerS v = 2)
    (c : Fin 3) : (routeEDir m).dir c v =
      if v.2.1 = 0 then dirTriple 2 1 0 c else dirTriple 0 1 2 c := by
  simp [routeEDir, routeERawDir, routeEHighDir, hv, two_ne0 hm, two_ne1 hm]
theorem routeEDir_dir_layerGeThree {m : ℕ} {v : Vertex m} (hv0 : layerS v ≠ 0)
    (hv1 : layerS v ≠ 1) (hv2 : layerS v ≠ 2) (c : Fin 3) : (routeEDir m).dir c v = c := by
  simp [routeEDir, routeERawDir, routeEHighDir, hv0, hv1, hv2]
theorem routeEPrimaryDir_dir_layerZero {m : ℕ} {v : Vertex m} (hv : layerS v = 0) (c : Fin 3) :
    (routeEPrimaryDir m).dir c v = routeELayer0CaseI m v c := by
  simp [routeEPrimaryDir, routeEPrimaryRawDir, hv]
theorem routeEPrimaryDir_eq_routeEDir_of_layerS_ne_zero {m : ℕ} (c : Fin 3) {v : Vertex m}
    (hv : layerS v ≠ 0) : (routeEPrimaryDir m).dir c v = (routeEDir m).dir c v := by
  simp [routeEPrimaryDir, routeEPrimaryRawDir, routeEDir, routeERawDir, hv]
theorem routeEPrimaryDir_dir_layerOne {m : ℕ} (hm : 2 ≤ m) {v : Vertex m} (hv : layerS v = 1)
    (c : Fin 3) : (routeEPrimaryDir m).dir c v =
      if v.1 = 0 then dirTriple 1 0 2 c else dirTriple 2 0 1 c :=
  (routeEPrimaryDir_eq_routeEDir_of_layerS_ne_zero c (hv ▸ one_ne0 hm)).trans
    (routeEDir_dir_layerOne hm hv c)
theorem routeEPrimaryDir_dir_layerTwo {m : ℕ} (hm : 3 ≤ m) {v : Vertex m} (hv : layerS v = 2)
    (c : Fin 3) : (routeEPrimaryDir m).dir c v =
      if v.2.1 = 0 then dirTriple 2 1 0 c else dirTriple 0 1 2 c :=
  (routeEPrimaryDir_eq_routeEDir_of_layerS_ne_zero c (hv ▸ two_ne0 hm)).trans
    (routeEDir_dir_layerTwo hm hv c)
theorem routeEPrimaryDir_dir_layerGeThree {m : ℕ} {v : Vertex m} (hv0 : layerS v ≠ 0)
    (hv1 : layerS v ≠ 1) (hv2 : layerS v ≠ 2) (c : Fin 3) : (routeEPrimaryDir m).dir c v = c :=
  (routeEPrimaryDir_eq_routeEDir_of_layerS_ne_zero c hv0).trans
    (routeEDir_dir_layerGeThree hv0 hv1 hv2 c)

private lemma ite_t {α : Sort*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h
private lemma ite_f {α : Sort*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

theorem routeEX102_subset_plane (m : ℕ) : routeEX102 m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | ⟨hS, _⟩ | rfl; exacts [by simp [layerS_def], hS, by simp [layerS_def]; ring]
theorem routeEX021_subset_plane (m : ℕ) : routeEX021 m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | ⟨hS, _⟩ | rfl <;> first | exact hS | simp [layerS_def]
theorem routeEX210_subset_plane (m : ℕ) : routeEX210 m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with ⟨hS, _⟩ | rfl <;> first | exact hS | simp [layerS_def]
theorem routeEY102_subset_plane (m : ℕ) : routeEY102 m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | ⟨hS, _⟩ | rfl; exacts [by simp [layerS_def], hS, by simp [layerS_def]; ring]
theorem routeEY021_subset_plane (m : ℕ) : routeEY021 m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | ⟨hS, _⟩ | rfl <;> first | exact hS | simp [layerS_def]
theorem routeEY210Add_subset_plane (m : ℕ) : routeEY210Add m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with ⟨hS, _⟩ | rfl | rfl; exacts [hS, by simp [layerS_def], by simp [layerS_def]; ring]
theorem routeEY210_subset_plane (m : ℕ) : routeEY210 m ⊆ plane m 0 :=
  Set.union_subset (routeEX210_subset_plane m) (routeEY210Add_subset_plane m)
theorem routeED_I_subset_plane (m : ℕ) : routeED_I m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl; simp [layerS_def]; ring
theorem routeEE_I_subset_plane (m : ℕ) : routeEE_I m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl; simp [layerS_def]
theorem routeED_II_subset_plane (m : ℕ) : routeED_II m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | rfl <;> (simp [layerS_def]; ring)
theorem routeEE_II_subset_plane (m : ℕ) : routeEE_II m ⊆ plane m 0 := fun _ hv ↦ by
  rcases hv with rfl | rfl <;> simp [layerS_def]

private lemma routeEBoundaryNoGoDir_dir_layerZero {m : ℕ} {v : Vertex m}
    [Decidable (v ∈ routeEY210Add m)] (hv : layerS v = 0) (c : Fin 3) :
    (routeEBoundaryNoGoDir m).dir c v =
      if v ∈ routeEY210Add m then dirTriple 1 2 0 c else routeELayer0CaseII m v c := by
  rw [routeEBoundaryNoGoDir, DirectionAssignment.dir_mk, routeEBoundaryNoGoRawDir, ite_t hv]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem routeEBoundaryNoGoDir_dir_layerZero_of_mem_add {m : ℕ} {v : Vertex m}
    (hv : v ∈ routeEY210Add m) (c : Fin 3) :
    (routeEBoundaryNoGoDir m).dir c v = dirTriple 1 2 0 c := by
  classical rw [routeEBoundaryNoGoDir_dir_layerZero (routeEY210Add_subset_plane m hv), ite_t hv]
theorem routeEBoundaryNoGoDir_dir_layerZero_of_notMem_add {m : ℕ} {v : Vertex m}
    (hvS : layerS v = 0) (hv : v ∉ routeEY210Add m) (c : Fin 3) :
    (routeEBoundaryNoGoDir m).dir c v = routeELayer0CaseII m v c := by
  classical rw [routeEBoundaryNoGoDir_dir_layerZero hvS, ite_f hv]
theorem routeEBoundaryNoGoDir_eq_routeEDir_of_layerS_ne_zero {m : ℕ} (c : Fin 3) {v : Vertex m}
    (hv : layerS v ≠ 0) : (routeEBoundaryNoGoDir m).dir c v = (routeEDir m).dir c v := by
  simp [routeEBoundaryNoGoDir, routeEBoundaryNoGoRawDir, routeEDir, routeERawDir, hv]
theorem routeEBoundaryNoGoDir_dir_layerOne {m : ℕ} (hm : 2 ≤ m) {v : Vertex m} (hv : layerS v = 1)
    (c : Fin 3) : (routeEBoundaryNoGoDir m).dir c v =
      if v.1 = 0 then dirTriple 1 0 2 c else dirTriple 2 0 1 c :=
  (routeEBoundaryNoGoDir_eq_routeEDir_of_layerS_ne_zero c (hv ▸ one_ne0 hm)).trans
    (routeEDir_dir_layerOne hm hv c)
theorem routeEBoundaryNoGoDir_dir_layerTwo {m : ℕ} (hm : 3 ≤ m) {v : Vertex m} (hv : layerS v = 2)
    (c : Fin 3) : (routeEBoundaryNoGoDir m).dir c v =
      if v.2.1 = 0 then dirTriple 2 1 0 c else dirTriple 0 1 2 c :=
  (routeEBoundaryNoGoDir_eq_routeEDir_of_layerS_ne_zero c (hv ▸ two_ne0 hm)).trans
    (routeEDir_dir_layerTwo hm hv c)
theorem routeEBoundaryNoGoDir_dir_layerGeThree {m : ℕ} {v : Vertex m} (hv0 : layerS v ≠ 0)
    (hv1 : layerS v ≠ 1) (hv2 : layerS v ≠ 2) (c : Fin 3) :
    (routeEBoundaryNoGoDir m).dir c v = c :=
  (routeEBoundaryNoGoDir_eq_routeEDir_of_layerS_ne_zero c hv0).trans
    (routeEDir_dir_layerGeThree hv0 hv1 hv2 c)

private lemma six_partition_cover {α : Type*} (P A0 A1 A2 A3 A4 : Set α) (f : α → ℕ)
    (h0 : A0 ⊆ P) (h1 : A1 ⊆ P) (h2 : A2 ⊆ P) (h3 : A3 ⊆ P) (h4 : A4 ⊆ P)
    (f0 : ∀ {v}, v ∈ A0 → f v = 0) (f1 : ∀ {v}, v ∈ A1 → f v = 1) (f2 : ∀ {v}, v ∈ A2 → f v = 2)
    (f3 : ∀ {v}, v ∈ A3 → f v = 3) (f4 : ∀ {v}, v ∈ A4 → f v = 4) :
    let parts : Fin 6 → Set α := fun i ↦ match i with
      | 0 => A0 | 1 => A1 | 2 => A2 | 3 => A3 | 4 => A4 | 5 => P \ (A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4)
    (∀ i, parts i ⊆ P) ∧ Pairwise (fun i j ↦ Disjoint (parts i) (parts j)) ∧
      (⋃ i, parts i) = P := by
  intro parts; let A : Fin 5 → Set α := ![A0, A1, A2, A3, A4]
  have hp : ∀ i, parts i ⊆ P := fun i ↦ by
    fin_cases i; exacts [h0, h1, h2, h3, h4, Set.sdiff_subset]
  have hf : ∀ (i : Fin 5) {v}, v ∈ A i → f v = i.val := fun i {v} hv ↦ by
    fin_cases i; exacts [f0 hv, f1 hv, f2 hv, f3 hv, f4 hv]
  have hd : ∀ (i j : Fin 5), i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ ha hb ↦ (Fin.val_ne_of_ne hij) ((hf i ha).symm.trans (hf j hb))
  have hlt : ∀ {i j : Fin 6}, i < j → Disjoint (parts i) (parts j) := fun {i j} hij ↦ by
    fin_cases i <;> fin_cases j <;> try contradiction
    exacts [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 0 4 (by decide),
      Set.disjoint_left.mpr fun _ h hF ↦ hF.2 (.inl (.inl (.inl (.inl h)))),
      hd 1 2 (by decide), hd 1 3 (by decide), hd 1 4 (by decide),
      Set.disjoint_left.mpr fun _ h hF ↦ hF.2 (.inl (.inl (.inl (.inr h)))),
      hd 2 3 (by decide), hd 2 4 (by decide),
      Set.disjoint_left.mpr fun _ h hF ↦ hF.2 (.inl (.inl (.inr h))),
      hd 3 4 (by decide), Set.disjoint_left.mpr fun _ h hF ↦ hF.2 (.inl (.inr h)),
      Set.disjoint_left.mpr fun _ h hF ↦ hF.2 (.inr h)]
  refine ⟨hp, fun _ _ hij ↦ hij.lt_or_gt.elim hlt fun h ↦ (hlt h).symm,
    Set.Subset.antisymm (Set.iUnion_subset hp) fun v hv ↦ Set.mem_iUnion.mpr ?_⟩
  by_cases c0 : v ∈ A0; · exact ⟨0, c0⟩
  by_cases c1 : v ∈ A1; · exact ⟨1, c1⟩
  by_cases c2 : v ∈ A2; · exact ⟨2, c2⟩
  by_cases c3 : v ∈ A3; · exact ⟨3, c3⟩
  by_cases c4 : v ∈ A4; · exact ⟨4, c4⟩
  exact ⟨5, hv, fun h ↦ by rcases h with ((((h | h) | h) | h) | h) <;> contradiction⟩

private def slotN (m c11 c1m cY i k : ℕ) : ℕ :=
  if i = 0 then if k = 0 then 0 else if k = m - 1 then 1 else 2
  else if i = 1 then if k = 0 then c1m else if k ≤ m - 3 then cY else if k = m - 2 then c11 else 2
  else if i = 2 then if k = 0 then 1 else if k = m - 3 then 0 else cY
  else if i ≤ m - 3 then if k = 0 then 1 else 0
  else if i = m - 2 then if k = 1 then 3 else 4
  else if k = 1 then 1 else 0
private def slotC (m c11 c1m cY : ℕ) (v : Vertex m) : ℕ := slotN m c11 c1m cY v.1.val v.2.2.val
private lemma slotC_mk {m c11 c1m cY : ℕ} (x y z : ZMod m) :
    slotC m c11 c1m cY (x, y, z) = slotN m c11 c1m cY x.val z.val := rfl
private lemma slotC_eval {m : ℕ} (a c11 c1m cY : ℕ) (hm : 6 ≤ m) (ha : 1 ≤ a)
    (hc1 : a = 1 → c11 = 0) (hc2 : a = 1 → c1m = 1) (v : Vertex m) :
    ((v = (0, 0, 0) ∨ (layerS v = 0 ∧ v.2.1 = 1 ∧ a ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
        v = (-1, 2, -1)) → slotC m c11 c1m cY v = 0) ∧
    ((v = (0, 1, -1) ∨ (layerS v = 0 ∧ v.2.2 = 0 ∧ a ≤ v.1.val ∧ v.1.val ≤ m - 3) ∨
        v = (-1, 0, 1)) → slotC m c11 c1m cY v = 1) ∧
    (v ∈ routeEX210 m → slotC m c11 c1m cY v = 2) := by
  have : NeZero m := ⟨by omega⟩; have h1 := val_one (m := m) (by omega)
  have hn1 := val_neg1 (m := m) (by omega); refine ⟨fun hv ↦ ?_, fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rcases hv with rfl | hmid | rfl
    · simp [slotC, slotN]
    · obtain ⟨i, hi1, hi2, rfl⟩ := (mem_line_j1 hm a v).mp hmid
      rw [slotC_mk, zmod_val (by omega : i < m), zmod_val (by omega : m - 1 - i < m)]
      unfold slotN; split_ifs <;> omega
    · rw [slotC_mk, hn1]; unfold slotN; split_ifs <;> omega
  · rcases hv with rfl | ⟨_, hk, h1a, h2a⟩ | rfl
    · rw [slotC_mk, ZMod.val_zero, hn1]; unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC, hk, ZMod.val_zero]; unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, hn1, h1]; unfold slotN; split_ifs <;> first | contradiction | omega
  · rcases (mem_routeEX210_iff_exists hm).mp hv with ⟨j, hj1, hj2, rfl⟩ | rfl
    · rw [slotC_mk, ZMod.val_zero, zmod_val (by omega : m - j < m)]
      unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, h1, zmod_val (by omega : m - 1 < m)]
      unfold slotN; split_ifs <;> first | contradiction | omega

/-- Case I layer-0 partition. -/
theorem routeE_layer0_partition_caseI {m : ℕ} (hm : 6 ≤ m) :
    let parts : Fin 6 → Set (Vertex m) := fun i ↦ match i with
      | 0 => routeEX102 m | 1 => routeEX021 m | 2 => routeEX210 m
      | 3 => routeED_I m | 4 => routeEE_I m | 5 => routeEF_I m
    (∀ i, parts i ⊆ plane m 0) ∧ Pairwise (fun i j ↦ Disjoint (parts i) (parts j)) ∧
      (⋃ i, parts i) = plane m 0 := by
  have hs := fun v ↦ slotC_eval 1 0 1 5 hm le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl) v
  refine six_partition_cover (plane m 0) (routeEX102 m) (routeEX021 m) (routeEX210 m)
    (routeED_I m) (routeEE_I m) (slotC m 0 1 5) (routeEX102_subset_plane m)
    (routeEX021_subset_plane m) (routeEX210_subset_plane m) (routeED_I_subset_plane m)
    (routeEE_I_subset_plane m) (fun {v} h ↦ (hs v).1 h) (fun {v} h ↦ (hs v).2.1 h)
    (fun {v} h ↦ (hs v).2.2 h) (fun {v} h ↦ ?_) (fun {v} h ↦ ?_)
  · rcases mem_routeED_I_iff.mp h with rfl; rw [slotC_mk, val_neg2 (by omega), val_one (by omega)]
    unfold slotN; split_ifs <;> first | contradiction | omega
  · rcases mem_routeEE_I_iff.mp h with rfl; rw [slotC_mk, val_neg2 (by omega), ZMod.val_zero]
    unfold slotN; split_ifs <;> first | contradiction | omega

/-- Case II layer-0 partition. -/
theorem routeE_layer0_partition_caseII {m : ℕ} (hm : 6 ≤ m) :
    let parts : Fin 6 → Set (Vertex m) := fun i ↦ match i with
      | 0 => routeEY102 m | 1 => routeEY021 m | 2 => routeEY210 m
      | 3 => routeED_II m | 4 => routeEE_II m | 5 => routeEF_II m
    (∀ i, parts i ⊆ plane m 0) ∧ Pairwise (fun i j ↦ Disjoint (parts i) (parts j)) ∧
      (⋃ i, parts i) = plane m 0 := by
  have hs := fun v ↦ slotC_eval 2 3 4 2 hm (by omega) (fun h ↦ by omega) (fun h ↦ by omega) v
  refine six_partition_cover (plane m 0) (routeEY102 m) (routeEY021 m) (routeEY210 m)
    (routeED_II m) (routeEE_II m) (slotC m 3 4 2) (routeEY102_subset_plane m)
    (routeEY021_subset_plane m) (routeEY210_subset_plane m) (routeED_II_subset_plane m)
    (routeEE_II_subset_plane m) (fun {v} h ↦ (hs v).1 h) (fun {v} h ↦ (hs v).2.1 h)
    (fun {v} h ↦ ?_) (fun {v} h ↦ ?_) (fun {v} h ↦ ?_)
  · refine (mem_routeEY210_iff.mp h).elim (hs v).2.2 fun ha ↦ ?_
    rcases (mem_routeEY210Add_iff_exists hm).mp ha with ⟨j, hj1, hj2, rfl⟩ | rfl | rfl
    · rw [slotC_mk, val_one (by omega), zmod_val (by omega : m - 1 - j < m)]
      unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, val_two (by omega), zmod_val (by omega : m - 2 < m)]
      unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, val_two (by omega), zmod_val (by omega : m - 1 < m)]
      unfold slotN; split_ifs <;> first | contradiction | omega
  · rcases mem_routeED_II_iff.mp h with rfl | rfl
    · rw [slotC_mk, val_one (by omega), val_neg2 (by omega)]
      unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, val_neg2 (by omega), val_one (by omega)]
      unfold slotN; split_ifs <;> first | contradiction | omega
  · rcases mem_routeEE_II_iff.mp h with rfl | rfl
    · rw [slotC_mk, val_one (by omega), ZMod.val_zero]
      unfold slotN; split_ifs <;> first | contradiction | omega
    · rw [slotC_mk, val_neg2 (by omega), ZMod.val_zero]
      unfold slotN; split_ifs <;> first | contradiction | omega

theorem disjoint_routeEX102_routeEX021 {m : ℕ} (hm : 6 ≤ m) :
    Disjoint (routeEX102 m) (routeEX021 m) :=
  (routeE_layer0_partition_caseI hm).2.1 (by decide : (0 : Fin 6) ≠ 1)
theorem disjoint_routeEX102_routeEX210 {m : ℕ} (hm : 6 ≤ m) :
    Disjoint (routeEX102 m) (routeEX210 m) :=
  (routeE_layer0_partition_caseI hm).2.1 (by decide : (0 : Fin 6) ≠ 2)
theorem disjoint_routeEX021_routeEX210 {m : ℕ} (hm : 6 ≤ m) :
    Disjoint (routeEX021 m) (routeEX210 m) :=
  (routeE_layer0_partition_caseI hm).2.1 (by decide : (1 : Fin 6) ≠ 2)
theorem disjoint_routeEX210_routeEY210Add {m : ℕ} (hm : 6 ≤ m) :
    Disjoint (routeEX210 m) (routeEY210Add m) := Set.disjoint_left.mpr fun v h1 h2 ↦ by
  have c1 : (v.1.val = 0 ∧ 2 ≤ v.2.1.val) ∨ (v.1.val = 1 ∧ v.2.1.val = 0) := by
    rcases h1 with ⟨_, hi, h2a, _⟩ | rfl
    exacts [.inl ⟨by rw [hi, ZMod.val_zero], h2a⟩, .inr ⟨val_one (by omega), ZMod.val_zero⟩]
  have c2 : (v.1.val = 1 ∧ 2 ≤ v.2.1.val) ∨ v.1.val = 2 := by
    rcases h2 with ⟨_, hi, h2a, _⟩ | rfl | rfl
    exacts [.inl ⟨by rw [hi, val_one (by omega)], h2a⟩, .inr (val_two (by omega)),
      .inr (val_two (by omega))]
  omega

private def layer0Triple (c : Fin 3) : Fin 6 → Fin 3
  | 0 => dirTriple 1 0 2 c | 1 => dirTriple 0 2 1 c | 2 => dirTriple 2 1 0 c
  | 3 => dirTriple 0 1 2 c | 4 => dirTriple 2 0 1 c | 5 => dirTriple 1 2 0 c
private lemma ite5_mem {α β : Type*} {P : Fin 6 → Set α}
    (hp : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (d : Fin 6 → β) {v : α} {i : Fin 6}
    (hi : i ≠ 5) (hv : v ∈ P i) : by
      classical exact (if v ∈ P 0 then d 0 else if v ∈ P 1 then d 1 else if v ∈ P 2 then d 2 else
        if v ∈ P 3 then d 3 else if v ∈ P 4 then d 4 else d 5) = d i := by
  classical
  have hne : ∀ {j}, j ≠ i → v ∉ P j := fun hj ↦ Set.disjoint_left.mp (hp hj.symm) hv
  split_ifs with h0 h1 h2 h3 h4
  exacts [(eq_or_ne i 0).elim (· ▸ rfl) fun h ↦ (hne h.symm h0).elim,
    (eq_or_ne i 1).elim (· ▸ rfl) fun h ↦ (hne h.symm h1).elim,
    (eq_or_ne i 2).elim (· ▸ rfl) fun h ↦ (hne h.symm h2).elim,
    (eq_or_ne i 3).elim (· ▸ rfl) fun h ↦ (hne h.symm h3).elim,
    (eq_or_ne i 4).elim (· ▸ rfl) fun h ↦ (hne h.symm h4).elim,
    by fin_cases i; exacts [absurd hv h0, absurd hv h1, absurd hv h2, absurd hv h3, absurd hv h4,
      absurd rfl hi]]

theorem routeE_layer0_branch_eq_X102 {m : ℕ} {v : Vertex m} (hv : v ∈ routeEX102 m) (c : Fin 3) :
    routeELayer0CaseI m v c = dirTriple 1 0 2 c := by classical rw [routeELayer0CaseI, ite_t hv]
theorem routeE_layer0_branch_eq_X021 {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEX021 m)
    (c : Fin 3) : routeELayer0CaseI m v c = dirTriple 0 2 1 c :=
  ite5_mem (routeE_layer0_partition_caseI hm).2.1 (layer0Triple c) (i := 1) (by decide) hv
theorem routeE_layer0_branch_eq_X210 {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEX210 m)
    (c : Fin 3) : routeELayer0CaseI m v c = dirTriple 2 1 0 c :=
  ite5_mem (routeE_layer0_partition_caseI hm).2.1 (layer0Triple c) (i := 2) (by decide) hv
theorem routeE_layer0_branch_eq_D_I {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeED_I m)
    (c : Fin 3) : routeELayer0CaseI m v c = dirTriple 0 1 2 c :=
  ite5_mem (routeE_layer0_partition_caseI hm).2.1 (layer0Triple c) (i := 3) (by decide) hv
theorem routeE_layer0_branch_eq_E_I {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEE_I m)
    (c : Fin 3) : routeELayer0CaseI m v c = dirTriple 2 0 1 c :=
  ite5_mem (routeE_layer0_partition_caseI hm).2.1 (layer0Triple c) (i := 4) (by decide) hv
theorem routeE_layer0_branch_eq_F_I {m : ℕ} {v : Vertex m} (h1 : v ∉ routeEX102 m)
    (h2 : v ∉ routeEX021 m) (h3 : v ∉ routeEX210 m) (h4 : v ∉ routeED_I m)
    (h5 : v ∉ routeEE_I m) (c : Fin 3) : routeELayer0CaseI m v c = dirTriple 1 2 0 c := by
  classical rw [routeELayer0CaseI, ite_f h1, ite_f h2, ite_f h3, ite_f h4, ite_f h5]
theorem routeE_layer0_branch_eq_Y102 {m : ℕ} {v : Vertex m} (hv : v ∈ routeEY102 m) (c : Fin 3) :
    routeELayer0CaseII m v c = dirTriple 1 0 2 c := by classical rw [routeELayer0CaseII, ite_t hv]
theorem routeE_layer0_branch_eq_Y021 {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEY021 m)
    (c : Fin 3) : routeELayer0CaseII m v c = dirTriple 0 2 1 c :=
  ite5_mem (routeE_layer0_partition_caseII hm).2.1 (layer0Triple c) (i := 1) (by decide) hv
theorem routeE_layer0_branch_eq_Y210 {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEY210 m)
    (c : Fin 3) : routeELayer0CaseII m v c = dirTriple 2 1 0 c :=
  ite5_mem (routeE_layer0_partition_caseII hm).2.1 (layer0Triple c) (i := 2) (by decide) hv
theorem routeE_layer0_branch_eq_D_II {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeED_II m)
    (c : Fin 3) : routeELayer0CaseII m v c = dirTriple 0 1 2 c :=
  ite5_mem (routeE_layer0_partition_caseII hm).2.1 (layer0Triple c) (i := 3) (by decide) hv
theorem routeE_layer0_branch_eq_E_II {m : ℕ} (hm : 6 ≤ m) {v : Vertex m} (hv : v ∈ routeEE_II m)
    (c : Fin 3) : routeELayer0CaseII m v c = dirTriple 2 0 1 c :=
  ite5_mem (routeE_layer0_partition_caseII hm).2.1 (layer0Triple c) (i := 4) (by decide) hv
theorem routeE_layer0_branch_eq_F_II {m : ℕ} {v : Vertex m} (h1 : v ∉ routeEY102 m)
    (h2 : v ∉ routeEY021 m) (h3 : v ∉ routeEY210 m) (h4 : v ∉ routeED_II m)
    (h5 : v ∉ routeEE_II m) (c : Fin 3) : routeELayer0CaseII m v c = dirTriple 1 2 0 c := by
  classical rw [routeELayer0CaseII, ite_f h1, ite_f h2, ite_f h3, ite_f h4, ite_f h5]

/-- Point `x` is a stall of `F` relative to generic branch `G` when `F x ≠ G x`. -/
def IsStall {X : Type*} (F G : X → X) (x : X) : Prop := F x ≠ G x
lemma isStall_def {X : Type*} (F G : X → X) (x : X) : IsStall F G x = (F x ≠ G x) := by rfl
@[simp, grind =] theorem isStall_iff {X : Type*} {F G : X → X} {x : X} :
    IsStall F G x ↔ ¬ F x = G x := by rfl

/-- Number of occurrences of direction `r : Fin 3` in a three-letter low-layer word `w`. -/
def wordCount (r : Fin 3) (w : Fin 3 × Fin 3 × Fin 3) : ℕ :=
  (if w.1 = r then 1 else 0) + (if w.2.1 = r then 1 else 0) + (if w.2.2 = r then 1 else 0)
lemma wordCount_def (r : Fin 3) (w : Fin 3 × Fin 3 × Fin 3) : wordCount r w =
    (if w.1 = r then 1 else 0) + (if w.2.1 = r then 1 else 0) +
      (if w.2.2 = r then 1 else 0) := by rfl
@[simp, grind =] theorem wordCount_mk (r a b d : Fin 3) : wordCount r (a, b, d) =
    (if a = r then 1 else 0) + (if b = r then 1 else 0) + (if d = r then 1 else 0) := by rfl
/-- Three-step low-layer direction word `ω_c(i, k)` on layers `S = 0, 1, 2`. -/
def routeEWord {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (i k : ZMod m) :
    Fin 3 × Fin 3 × Fin 3 :=
  let v₀ := (p0Param m (i, k)).1; let v₁ := δ.colorMap c v₀; let v₂ := δ.colorMap c v₁
  (δ.dir c v₀, δ.dir c v₁, δ.dir c v₂)
lemma routeEWord_def {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (i k : ZMod m) :
    routeEWord δ c i k = let v₀ := (p0Param m (i, k)).1; let v₁ := δ.colorMap c v₀
      let v₂ := δ.colorMap c v₁; (δ.dir c v₀, δ.dir c v₁, δ.dir c v₂) := by rfl
private lemma step_coords {m : ℕ} (δ : DirectionAssignment m) (c : Fin 3) (v : Vertex m) :
    δ.colorMap c v = (v.1 + (if δ.dir c v = 0 then 1 else 0),
      v.2.1 + (if δ.dir c v = 1 then 1 else 0), v.2.2 + (if δ.dir c v = 2 then 1 else 0)) := by
  rw [DirectionAssignment.colorMap_def]; generalize δ.dir c v = d
  fin_cases d <;> simp [bumpI_def, bumpJ_def, bumpK_def]
private lemma iter_from_three {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v)
    (c : Fin 3) (v₀ : Vertex m) (hv₀ : layerS v₀ = 0) {s : ℕ} (hs : s ≤ m - 3) :
    ((δ.colorMap c)^[3 + s]) v₀ =
      ((((δ.colorMap c)^[3]) v₀).1 + (if c = 0 then (s : ZMod m) else 0),
        (((δ.colorMap c)^[3]) v₀).2.1 + (if c = 1 then (s : ZMod m) else 0),
        (((δ.colorMap c)^[3]) v₀).2.2 + (if c = 2 then (s : ZMod m) else 0)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hlayer : layerS (((δ.colorMap c)^[3 + s]) v₀) = ((3 + s : ℕ) : ZMod m) := by
      rw [layerS_iterate _ (layerS_colorMap δ c), hv₀, zero_add]
    have hne : ∀ r : ℕ, r < 3 → layerS (((δ.colorMap c)^[3 + s]) v₀) ≠ (r : ZMod m) :=
      fun r hr h ↦ by
        have hv := congrArg ZMod.val h
        rw [hlayer, zmod_val (by omega : 3 + s < m), zmod_val (by omega)] at hv; omega
    rw [Nat.add_succ, Function.iterate_succ_apply' (δ.colorMap c), DirectionAssignment.colorMap_def,
      hδ c _ (by simpa using hne 0 (by omega)), routeEDir_dir_layerGeThree
        (by simpa using hne 0 (by omega)) (by simpa using hne 1 (by omega))
        (by simpa using hne 2 (by omega)) c, ih (by omega)]
    fin_cases c <;> simp [bumpI_def, bumpJ_def, bumpK_def, Nat.cast_succ, add_assoc]

/-- Three-step transducer reduction from `P₀` through layers `S = 0, 1, 2` and the identity bulk. -/
theorem routeE_transducer {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) (i k : ZMod m) :
    returnMap (δ.colorMap 0) (layerS_colorMap δ 0) (i, k) = (i + (wordCount 0
      (routeEWord δ 0 i k) : ZMod m) - 3, k + (wordCount 2 (routeEWord δ 0 i k) : ZMod m)) ∧
    returnMap (δ.colorMap 1) (layerS_colorMap δ 1) (i, k) = (i + (wordCount 0
      (routeEWord δ 1 i k) : ZMod m), k + (wordCount 2 (routeEWord δ 1 i k) : ZMod m)) ∧
    returnMap (δ.colorMap 2) (layerS_colorMap δ 2) (i, k) = (i + (wordCount 0
      (routeEWord δ 2 i k) : ZMod m), k + (wordCount 2 (routeEWord δ 2 i k) : ZMod m) - 3) ∧
    ((routeEWord δ 1 i k).2.1 = 0 ∧ (routeEWord δ 1 i k).2.2 = 1) ∧
    (routeEWord δ 0 i k).2.1 =
      (if i + (if (routeEWord δ 0 i k).1 = 0 then (1 : ZMod m) else 0) = 0 then 1 else 2) ∧
    (routeEWord δ 2 i k).2.1 =
      (if i + (if (routeEWord δ 2 i k).1 = 0 then (1 : ZMod m) else 0) = 0 then 2 else 1) ∧
    (routeEWord δ 0 i k).2.2 = (if (-i - k) +
      (if (routeEWord δ 0 i k).1 = 1 then (1 : ZMod m) else 0) +
      (if (routeEWord δ 0 i k).2.1 = 1 then 1 else 0) = 0 then 2 else 0) ∧
    (routeEWord δ 2 i k).2.2 = (if (-i - k) +
      (if (routeEWord δ 2 i k).1 = 1 then (1 : ZMod m) else 0) +
      (if (routeEWord δ 2 i k).2.1 = 1 then 1 else 0) = 0 then 0 else 2) := by
  have hret : ∀ c : Fin 3, returnMap (δ.colorMap c) (layerS_colorMap δ c) (i, k) =
      (i + (wordCount 0 (routeEWord δ c i k) : ZMod m) - (if c = 0 then 3 else 0),
        k + (wordCount 2 (routeEWord δ c i k) : ZMod m) - (if c = 2 then 3 else 0)) := fun c ↦ by
    let v₀ := (p0Param m (i, k)).1; let v₁ := δ.colorMap c v₀; let v₂ := δ.colorMap c v₁
    have h₁ := step_coords δ c v₀; have h₂ := step_coords δ c v₁; have h₃ := step_coords δ c v₂
    rw [returnMap_eq, congrArg (fun n ↦ ((δ.colorMap c)^[n]) v₀) (by omega : m = 3 + (m - 3)),
      iter_from_three hm δ hδ c v₀ (p0Param m (i, k)).2 le_rfl]
    have hx : (((δ.colorMap c)^[3]) v₀).1 = v₀.1 + (if δ.dir c v₀ = 0 then 1 else 0) +
        (if δ.dir c v₁ = 0 then 1 else 0) + (if δ.dir c v₂ = 0 then 1 else 0) :=
      (congrArg Prod.fst h₃).trans (by rw [congrArg Prod.fst h₂, congrArg Prod.fst h₁])
    have hz : (((δ.colorMap c)^[3]) v₀).2.2 = v₀.2.2 + (if δ.dir c v₀ = 2 then 1 else 0) +
        (if δ.dir c v₁ = 2 then 1 else 0) + (if δ.dir c v₂ = 2 then 1 else 0) :=
      (congrArg (fun p : Vertex m ↦ p.2.2) h₃).trans
        (by rw [congrArg (fun p : Vertex m ↦ p.2.2) h₂, congrArg (fun p : Vertex m ↦ p.2.2) h₁])
    have hsub3 : ((m - 3 : ℕ) : ZMod m) = -3 :=
      Nat.cast_ofNat (n := 3) (R := ZMod m) ▸ zmod_neg (by omega : 3 ≤ m)
    rw [hx, hz]; simp only [routeEWord_def, wordCount_mk, show v₀.1 = i from rfl,
      show v₀.2.2 = k from rfl, hsub3, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      v₀, v₁, v₂]
    fin_cases c <;> exact Prod.ext (by simp; ring) (by simp; ring)
  have hL1 : ∀ c : Fin 3, (routeEWord δ c i k).2.1 =
      (if i + (if (routeEWord δ c i k).1 = 0 then (1 : ZMod m) else 0) = 0 then dirTriple 1 0 2 c
        else dirTriple 2 0 1 c) := fun c ↦ by
    let v₁ := δ.colorMap c (p0Param m (i, k)).1
    have hv₁S : layerS v₁ = 1 := by rw [layerS_colorMap, (p0Param m (i, k)).2, zero_add]
    change δ.dir c v₁ = _; rw [hδ c v₁ (hv₁S ▸ one_ne0 (by omega)),
      routeEDir_dir_layerOne (by omega) hv₁S c, congrArg Prod.fst (step_coords δ c _)]; rfl
  have hL2 : ∀ c : Fin 3, (routeEWord δ c i k).2.2 =
      (if (-i - k) + (if (routeEWord δ c i k).1 = 1 then (1 : ZMod m) else 0) +
          (if (routeEWord δ c i k).2.1 = 1 then 1 else 0) = 0
        then dirTriple 2 1 0 c else dirTriple 0 1 2 c) := fun c ↦ by
    let v₀ := (p0Param m (i, k)).1; let v₂ := δ.colorMap c (δ.colorMap c v₀)
    have hv₂S : layerS v₂ = 2 := by
      rw [layerS_colorMap, layerS_colorMap, (p0Param m (i, k)).2, zero_add]; ring
    change δ.dir c v₂ = _; rw [hδ c v₂ (hv₂S ▸ two_ne0 (by omega)),
      routeEDir_dir_layerTwo (by omega) hv₂S c, congrArg (fun p : Vertex m ↦ p.2.1)
        (step_coords δ c _), congrArg (fun p : Vertex m ↦ p.2.1) (step_coords δ c v₀)]; rfl
  exact ⟨by simpa using hret 0, by simpa using hret 1, by simpa using hret 2,
    ⟨by have := hL1 1; split_ifs at this <;> exact this,
      by have := hL2 1; split_ifs at this <;> exact this⟩,
    by simpa using hL1 0, by simpa using hL1 2, by simpa using hL2 0, by simpa using hL2 2⟩

/-- Generic three-step word and bulk return vector for color `0`. -/
theorem routeE_generic_zero {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (ha : δ.dir 0 (p0Param m (i, k)).1 = 1) (hi : i ≠ 0) (hj : (-i - k) + 1 ≠ 0) :
    routeEWord δ 0 i k = (1, 2, 0) ∧
      returnMap (δ.colorMap 0) (layerS_colorMap δ 0) (i, k) = (i - 2, k + 1) := by
  have ht := routeE_transducer hm δ hδ i k; have ha' : (routeEWord δ 0 i k).1 = 1 := ha
  have hb : (routeEWord δ 0 i k).2.1 = 2 := by rw [ht.2.2.2.2.1, ha']; simp [hi]
  have hd : (routeEWord δ 0 i k).2.2 = 0 := by rw [ht.2.2.2.2.2.2.1, ha', hb]; simp [hj]
  have hw : routeEWord δ 0 i k = (1, 2, 0) := Prod.ext ha' (Prod.ext hb hd)
  exact ⟨hw, by rw [ht.1, hw]; simp only [wordCount_mk]; exact Prod.ext (by simp; ring) (by simp)⟩
/-- Generic three-step word and bulk return vector for color `1`. -/
theorem routeE_generic_one {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (ha : δ.dir 1 (p0Param m (i, k)).1 = 2) : routeEWord δ 1 i k = (2, 0, 1) ∧
      returnMap (δ.colorMap 1) (layerS_colorMap δ 1) (i, k) = (i + 1, k + 1) := by
  have ht := routeE_transducer hm δ hδ i k
  have hw : routeEWord δ 1 i k = (2, 0, 1) := Prod.ext ha (Prod.ext ht.2.2.2.1.1 ht.2.2.2.1.2)
  exact ⟨hw, by rw [ht.2.1, hw]; simp only [wordCount_mk]; exact Prod.ext (by simp) (by simp)⟩
/-- Generic three-step word and bulk return vector for color `2`. -/
theorem routeE_generic_two {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (ha : δ.dir 2 (p0Param m (i, k)).1 = 0) (hi : i + 1 ≠ 0) (hj : (-i - k) + 1 ≠ 0) :
    routeEWord δ 2 i k = (0, 1, 2) ∧
      returnMap (δ.colorMap 2) (layerS_colorMap δ 2) (i, k) = (i + 1, k - 2) := by
  have ht := routeE_transducer hm δ hδ i k; have ha' : (routeEWord δ 2 i k).1 = 0 := ha
  have hb : (routeEWord δ 2 i k).2.1 = 1 := by rw [ht.2.2.2.2.2.1, ha']; simp [hi]
  have hd : (routeEWord δ 2 i k).2.2 = 2 := by rw [ht.2.2.2.2.2.2.2, ha', hb]; simp [hj]
  have hw : routeEWord δ 2 i k = (0, 1, 2) := Prod.ext ha' (Prod.ext hb hd)
  exact ⟨hw, Prod.ext (by simp [ht.2.2.1, hw]) (by simp [ht.2.2.1, hw]; ring)⟩
/-- Combined generic three-step words and bulk return vectors. -/
theorem routeE_generic {m : ℕ} (hm : 6 ≤ m) (δ : DirectionAssignment m)
    (hδ : ∀ c v, layerS v ≠ 0 → δ.dir c v = (routeEDir m).dir c v) {i k : ZMod m}
    (hbase : (δ.dir 0 (p0Param m (i, k)).1, δ.dir 1 (p0Param m (i, k)).1,
      δ.dir 2 (p0Param m (i, k)).1) = (1, 2, 0))
    (hi0 : i ≠ 0) (hi1 : i + 1 ≠ 0) (hj2 : (-i - k) + 1 ≠ 0) :
    routeEWord δ 0 i k = (1, 2, 0) ∧ routeEWord δ 1 i k = (2, 0, 1) ∧
      routeEWord δ 2 i k = (0, 1, 2) ∧
      returnMap (δ.colorMap 0) (layerS_colorMap δ 0) (i, k) = (i - 2, k + 1) ∧
      returnMap (δ.colorMap 1) (layerS_colorMap δ 1) (i, k) = (i + 1, k + 1) ∧
      returnMap (δ.colorMap 2) (layerS_colorMap δ 2) (i, k) = (i + 1, k - 2) :=
  let ⟨hw0, hr0⟩ := routeE_generic_zero hm δ hδ (congrArg Prod.fst hbase) hi0 hj2
  let ⟨hw1, hr1⟩ := routeE_generic_one hm δ hδ (congrArg (fun p ↦ p.2.1) hbase)
  let ⟨hw2, hr2⟩ := routeE_generic_two hm δ hδ (congrArg (fun p ↦ p.2.2) hbase) hi1 hj2
  ⟨hw0, hw1, hw2, hr0, hr1, hr2⟩

end Papers.arxiv_2603_24708
