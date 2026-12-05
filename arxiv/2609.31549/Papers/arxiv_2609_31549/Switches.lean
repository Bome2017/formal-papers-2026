module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zak Smith, "2-colouring shift-chains",
   arXiv:2609.31549, https://arxiv.org/abs/2609.31549v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31549.Walls

/-!
# Monochromatic Blocks, Switch Sets, and Parity-Reconstructed Colorings

This module develops monochromatic vertex blocks `IsBlock`, the switch set `switchesOfColoring c`
of a two-coloring `c : Fin n → Bool`, the parity-reconstructed coloring `coloringOfSwitches S`
from a finset of walls `S`, uniqueness up to color inversion, and the switch-count parity
characterization between ordered vertices.

## Main declarations

- `Papers.arxiv_2609_31549.IsBlock`: maximal nonempty monochromatic intervals `Set.Icc u v`
  of `Fin n`.
- `Papers.arxiv_2609_31549.switchesOfColoring`,
  `Papers.arxiv_2609_31549.mem_switchesOfColoring_iff_exists_consecutive_blocks`: switches
  of `c : Fin n → Bool` and their consecutive-block characterization.
- `Papers.arxiv_2609_31549.coloringOfSwitches`,
  `Papers.arxiv_2609_31549.switchesOfColoring_coloringOfSwitches`,
  `Papers.arxiv_2609_31549.coloring_eq_coloringOfSwitches_iff`: parity reconstruction `c_S`
  from a wall set `S` and its uniqueness on normalized two-colorings.
- `Papers.arxiv_2609_31549.switchesOfColoring_eq_iff`,
  `Papers.arxiv_2609_31549.coloring_eq_iff_even_switches`: switch-set determination up to
  color swap and switch-count parity between ordered vertices.

## Source correspondence

Coverage of `main.tex`:
- Monochromatic blocks, switches $S(c)$, reconstructed coloring $c_S$, and uniqueness:
  `Papers.arxiv_2609_31549.IsBlock`, `Papers.arxiv_2609_31549.switchesOfColoring`,
  `Papers.arxiv_2609_31549.mem_switchesOfColoring_iff_exists_consecutive_blocks`,
  `Papers.arxiv_2609_31549.coloringOfSwitches`,
  `Papers.arxiv_2609_31549.switchesOfColoring_coloringOfSwitches`,
  `Papers.arxiv_2609_31549.coloring_eq_coloringOfSwitches_iff`,
  `Papers.arxiv_2609_31549.switchesOfColoring_eq_iff`,
  `Papers.arxiv_2609_31549.coloring_eq_iff_even_switches`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2609_31549

/-! ### Monochromatic blocks, switch sets `S(c)`, and reconstructed coloring `c_S` -/

section BlocksAndSwitches

variable {n : ℕ}

/-- A subset `B : Set (Fin n)` is a *block* of `c : Fin n → Bool` if `B` is a nonempty interval
`Set.Icc u v` (`u ≤ v`) on which `c` is constant and `B` is maximal under inclusion among all
intervals `Set.Icc u' v'` on which `c` is constant. -/
def IsBlock (c : Fin n → Bool) (B : Set (Fin n)) : Prop :=
  (∃ u v : Fin n, u ≤ v ∧ B = Set.Icc u v) ∧ (∀ x ∈ B, ∀ y ∈ B, c x = c y) ∧
    ∀ u' v' : Fin n, (∀ x ∈ Set.Icc u' v', ∀ y ∈ Set.Icc u' v', c x = c y) →
      B ⊆ Set.Icc u' v' → B = Set.Icc u' v'

lemma isBlock_def (c : Fin n → Bool) (B : Set (Fin n)) :
    IsBlock c B ↔ (∃ u v : Fin n, u ≤ v ∧ B = Set.Icc u v) ∧ (∀ x ∈ B, ∀ y ∈ B, c x = c y) ∧
      ∀ u' v' : Fin n, (∀ x ∈ Set.Icc u' v', ∀ y ∈ Set.Icc u' v', c x = c y) →
        B ⊆ Set.Icc u' v' → B = Set.Icc u' v' := Iff.rfl

/-- Explicit endpoint characterization of `IsBlock c (Set.Icc u v)`. -/
theorem isBlock_icc_iff {c : Fin n → Bool} {u v : Fin n} :
    IsBlock c (Set.Icc u v) ↔ u ≤ v ∧ (∀ z ∈ Set.Icc u v, c z = c u) ∧
      (∀ u₀ : Fin n, u₀.val + 1 = u.val → c u₀ ≠ c u) ∧
      (∀ v₁ : Fin n, v.val + 1 = v₁.val → c v ≠ c v₁) := by
  constructor
  · rintro ⟨⟨u₁, v₁, huv₁, heq⟩, hconst, hmax⟩
    have hu₁_mem : u₁ ∈ Set.Icc u v := heq ▸ Set.left_mem_Icc.mpr huv₁
    have huv : u ≤ v := hu₁_mem.1.trans hu₁_mem.2
    have huv_val : u.val ≤ v.val := huv
    refine ⟨huv, fun z hz ↦ hconst z hz u (Set.left_mem_Icc.mpr huv), ?_, ?_⟩
    · intro u₀ hu₀ hcu₀
      have hzu : ∀ z ∈ Set.Icc u₀ v, c z = c u := fun z hz ↦ by
        rcases eq_or_lt_of_le hz.1 with rfl | hlt
        · exact hcu₀
        · exact hconst z ⟨by rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hlt; omega, hz.2⟩
            u (Set.left_mem_Icc.mpr huv)
      have heq' := hmax u₀ v (fun x hx y hy ↦ (hzu x hx).trans (hzu y hy).symm)
        (Set.Icc_subset_Icc_left (by rw [Fin.le_iff_val_le_val]; omega))
      have hu₀_mem : u₀ ∈ Set.Icc u v :=
        heq'.symm ▸ Set.left_mem_Icc.mpr (by rw [Fin.le_iff_val_le_val]; omega)
      exact absurd hu₀_mem.1 (by change ¬ u.val ≤ u₀.val; omega)
    · intro v₁ hv₁ hcv₁
      have hcv : c v = c u := hconst v (Set.right_mem_Icc.mpr huv) u (Set.left_mem_Icc.mpr huv)
      have hzu : ∀ z ∈ Set.Icc u v₁, c z = c u := fun z hz ↦ by
        rcases lt_or_eq_of_le hz.2 with hlt | rfl
        · exact hconst z ⟨hz.1, by rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hlt; omega⟩
            u (Set.left_mem_Icc.mpr huv)
        · exact hcv₁.symm.trans hcv
      have heq' := hmax u v₁ (fun x hx y hy ↦ (hzu x hx).trans (hzu y hy).symm)
        (Set.Icc_subset_Icc_right (by rw [Fin.le_iff_val_le_val]; omega))
      have hv₁_mem : v₁ ∈ Set.Icc u v :=
        heq'.symm ▸ Set.right_mem_Icc.mpr (by rw [Fin.le_iff_val_le_val]; omega)
      exact absurd hv₁_mem.2 (by change ¬ v₁.val ≤ v.val; omega)
  · rintro ⟨huv, hconst, hleft, hright⟩
    refine ⟨⟨u, v, huv, rfl⟩, fun x hx y hy ↦ (hconst x hx).trans (hconst y hy).symm, ?_⟩
    intro u' v' hconst' hsub
    have hu_mem : u ∈ Set.Icc u' v' := hsub (Set.left_mem_Icc.mpr huv)
    have hv_mem : v ∈ Set.Icc u' v' := hsub (Set.right_mem_Icc.mpr huv)
    have hu'u : u' = u := by
      by_contra hne
      have hlt : u'.val < u.val := lt_of_le_of_ne hu_mem.1 (Fin.val_ne_of_ne hne)
      let u₀ : Fin n := ⟨u.val - 1, by omega⟩
      have hu₀_mem : u₀ ∈ Set.Icc u' v' := ⟨by rw [Fin.le_iff_val_le_val]; dsimp [u₀]; omega,
        by rw [Fin.le_iff_val_le_val]; dsimp [u₀]; have := hv_mem.2; omega⟩
      exact hleft u₀ (by dsimp [u₀]; omega) (hconst' u₀ hu₀_mem u hu_mem)
    have hvv' : v = v' := by
      by_contra hne
      have hlt : v.val < v'.val := lt_of_le_of_ne hv_mem.2 (Fin.val_ne_of_ne hne)
      let v₁ : Fin n := ⟨v.val + 1, by have := v'.isLt; omega⟩
      have hv₁_mem : v₁ ∈ Set.Icc u' v' :=
        ⟨by rw [Fin.le_iff_val_le_val]; dsimp [v₁]; have := hu_mem.1; omega,
         by rw [Fin.le_iff_val_le_val]; dsimp [v₁]; omega⟩
      exact hright v₁ rfl (hconst' v hv_mem v₁ hv₁_mem)
    rw [hu'u, hvv']

/-- The set `S(c)` of all *switches* of `c : Fin n → Bool`: walls `wallAfter u` separating
consecutive vertices `u.val + 1 = v.val` assigned distinct colors. -/
def switchesOfColoring (c : Fin n → Bool) : Finset (Wall n) :=
  Finset.univ.filter fun x ↦ ∃ u v : Fin n, u.val + 1 = v.val ∧ x = wallAfter u ∧ c u ≠ c v

lemma switchesOfColoring_def (c : Fin n → Bool) :
    switchesOfColoring c = Finset.univ.filter fun x ↦
      ∃ u v : Fin n, u.val + 1 = v.val ∧ x = wallAfter u ∧ c u ≠ c v := rfl

@[simp, grind =]
theorem mem_switchesOfColoring_iff {c : Fin n → Bool} {x : Wall n} :
    x ∈ switchesOfColoring c ↔
      ∃ u v : Fin n, u.val + 1 = v.val ∧ x = wallAfter u ∧ c u ≠ c v := by
  simp [switchesOfColoring_def]

/-- For consecutive vertices `u.val + 1 = v.val`, `wallAfter u` is a switch of `c` iff
`c u ≠ c v`. -/
theorem wallAfter_mem_switchesOfColoring_iff {c : Fin n → Bool} {u v : Fin n}
    (huv : u.val + 1 = v.val) : wallAfter u ∈ switchesOfColoring c ↔ c u ≠ c v := by
  rw [mem_switchesOfColoring_iff]
  refine ⟨fun ⟨u', v', hu'v', hw, hne⟩ ↦ ?_, fun hne ↦ ⟨u, v, huv, rfl, hne⟩⟩
  obtain rfl : u = u' := wallAfter_injective hw
  obtain rfl : v = v' := Fin.ext (by omega)
  exact hne

/-- Every switch of a coloring is an interior wall. -/
theorem isInterior_of_mem_switchesOfColoring {c : Fin n → Bool} {x : Wall n}
    (hx : x ∈ switchesOfColoring c) : x.IsInterior := by
  obtain ⟨u, v, huv, rfl, _⟩ := mem_switchesOfColoring_iff.mp hx
  rw [isInterior_wallAfter_iff, huv]; exact v.isLt

/-- The left boundary wall `⊥` is never a switch of `c`. -/
theorem bot_notMem_switchesOfColoring (c : Fin n → Bool) : ⊥ ∉ switchesOfColoring c :=
  fun h ↦ Wall.not_isInterior_bot n (isInterior_of_mem_switchesOfColoring h)

/-- The right boundary wall `⊤` is never a switch of `c`. -/
theorem top_notMem_switchesOfColoring (c : Fin n → Bool) : ⊤ ∉ switchesOfColoring c :=
  fun h ↦ Wall.not_isInterior_top n (isInterior_of_mem_switchesOfColoring h)

/-- **Consecutive-block characterization of switches.** A wall `x : Wall n` belongs to
`switchesOfColoring c` if and only if `x = wallAfter v` for two consecutive monochromatic blocks
`Set.Icc u v` and `Set.Icc v' w` (`v.val + 1 = v'.val`) of `c`. -/
theorem mem_switchesOfColoring_iff_exists_consecutive_blocks {c : Fin n → Bool} {x : Wall n} :
    x ∈ switchesOfColoring c ↔ ∃ u v v' w : Fin n,
      IsBlock c (Set.Icc u v) ∧ IsBlock c (Set.Icc v' w) ∧
        v.val + 1 = v'.val ∧ x = wallAfter v := by
  rw [mem_switchesOfColoring_iff]
  constructor
  · rintro ⟨v, v', hvv', rfl, hne⟩
    let L := Finset.univ.filter fun u : Fin n ↦ u ≤ v ∧ ∀ z ∈ Set.Icc u v, c z = c v
    have hvL : v ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, fun z hz ↦ by rw [le_antisymm hz.2 hz.1]⟩
    let u : Fin n := L.min' ⟨v, hvL⟩
    have hu_prop := (Finset.mem_filter.mp (Finset.min'_mem L ⟨v, hvL⟩)).2
    let R := Finset.univ.filter fun w : Fin n ↦ v' ≤ w ∧ ∀ z ∈ Set.Icc v' w, c z = c v'
    have hv'R : v' ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_rfl, fun z hz ↦ by rw [le_antisymm hz.2 hz.1]⟩
    let w : Fin n := R.max' ⟨v', hv'R⟩
    have hw_prop := (Finset.mem_filter.mp (Finset.max'_mem R ⟨v', hv'R⟩)).2
    refine ⟨u, v, v', w, isBlock_icc_iff.mpr ?_, isBlock_icc_iff.mpr ?_, hvv', rfl⟩
    · have hcu : c u = c v := hu_prop.2 u (Set.left_mem_Icc.mpr hu_prop.1)
      refine ⟨hu_prop.1, fun z hz ↦ (hu_prop.2 z hz).trans hcu.symm, fun u₀ hu₀ hcu₀ ↦ ?_,
        fun v₁ hv₁ ↦ by obtain rfl : v₁ = v' := Fin.ext (by omega); exact hne⟩
      have huv_val : u.val ≤ v.val := hu_prop.1
      have hu₀L : u₀ ∈ L := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Fin.le_iff_val_le_val]; omega, fun z hz ↦ by
          rcases eq_or_lt_of_le hz.1 with rfl | hlt
          · exact hcu₀.trans hcu
          · exact hu_prop.2 z
              ⟨by rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hlt; omega, hz.2⟩⟩
      have hmin : u.val ≤ u₀.val := Finset.min'_le L u₀ hu₀L; omega
    · refine ⟨hw_prop.1, hw_prop.2,
        fun u₀ hu₀ ↦ by obtain rfl : u₀ = v := Fin.ext (by omega); exact hne,
        fun w₁ hw₁ hcw₁ ↦ ?_⟩
      have hcw : c w = c v' := hw_prop.2 w (Set.right_mem_Icc.mpr hw_prop.1)
      have hv'w_val : v'.val ≤ w.val := hw_prop.1
      have hw₁R : w₁ ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Fin.le_iff_val_le_val]; omega, fun z hz ↦ by
          rcases lt_or_eq_of_le hz.2 with hlt | rfl
          · exact hw_prop.2 z ⟨hz.1, by rw [Fin.le_iff_val_le_val]; rw [Fin.lt_def] at hlt; omega⟩
          · exact hcw₁.symm.trans hcw⟩
      have hmax : w₁.val ≤ w.val := Finset.le_max' R w₁ hw₁R; omega
  · rintro ⟨u, v, v', w, hB₁, _, hvv', rfl⟩
    exact ⟨v, v', hvv', rfl, (isBlock_icc_iff.mp hB₁).2.2.2 v' hvv'⟩

/-- The reconstructed two-coloring `c_S : Fin n → Bool` associated to a finset `S` of walls:
vertex `v` receives color `true` iff an odd number of interior walls of `S` precede `v`. -/
def coloringOfSwitches (S : Finset (Wall n)) (v : Fin n) : Bool :=
  decide (Odd #((S.filter Wall.IsInterior).filter fun x ↦ WallLtVertex x v))

lemma coloringOfSwitches_def (S : Finset (Wall n)) (v : Fin n) :
    coloringOfSwitches S v =
      decide (Odd #((S.filter Wall.IsInterior).filter fun x ↦ WallLtVertex x v)) := rfl

/-- The first vertex `⟨0, hn⟩` always receives color `false` under `coloringOfSwitches S`. -/
@[simp]
theorem coloringOfSwitches_zero (hn : 1 ≤ n) (S : Finset (Wall n)) :
    coloringOfSwitches S ⟨0, hn⟩ = false := by
  have hemp : ((S.filter Wall.IsInterior).filter fun x ↦ WallLtVertex x ⟨0, hn⟩) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Wall.isInterior_iff_val, wallLtVertex_def, Finset.notMem_empty,
      iff_false]; omega
  rw [coloringOfSwitches_def, hemp, Finset.card_empty]; decide

private lemma wallLtVertex_succ_iff {u v : Fin n} (huv : u.val + 1 = v.val) (x : Wall n) :
    WallLtVertex x v ↔ WallLtVertex x u ∨ x = wallAfter u := by
  simp only [wallLtVertex_def, Wall.ext_iff, Fin.ext_iff, val_wallAfter_val]; omega

/-- For consecutive vertices `u.val + 1 = v.val`, `coloringOfSwitches S` assigns distinct colors
to `u` and `v` if and only if `wallAfter u ∈ S \ {⊥, ⊤}`. -/
theorem coloringOfSwitches_succ_ne_iff (S : Finset (Wall n)) {u v : Fin n}
    (huv : u.val + 1 = v.val) :
    coloringOfSwitches S u ≠ coloringOfSwitches S v ↔ wallAfter u ∈ S \ {⊥, ⊤} := by
  let A := S.filter Wall.IsInterior
  let Fu := A.filter fun x ↦ WallLtVertex x u
  let Fv := A.filter fun x ↦ WallLtVertex x v
  have hnotFu : wallAfter u ∉ Fu := by simp [Fu, wallLtVertex_def]
  rw [coloringOfSwitches_def, coloringOfSwitches_def, ← filter_isInterior_eq_sdiff]
  change decide (Odd #Fu) ≠ decide (Odd #Fv) ↔ wallAfter u ∈ A
  by_cases h : wallAfter u ∈ A
  · have hFv : Fv = insert (wallAfter u) Fu := by
      ext x; simp only [Fv, Fu, Finset.mem_filter, Finset.mem_insert, wallLtVertex_succ_iff huv]
      exact ⟨fun ⟨hxA, hxu⟩ ↦ hxu.elim (fun hx ↦ Or.inr ⟨hxA, hx⟩) Or.inl,
        fun hx ↦ hx.elim (fun hxeq ↦ ⟨hxeq ▸ h, Or.inr hxeq⟩) fun ⟨hxA, hxu⟩ ↦ ⟨hxA, Or.inl hxu⟩⟩
    rw [iff_true_right h, hFv, Finset.card_insert_of_notMem hnotFu, ne_eq, decide_eq_decide,
      Nat.odd_add_one]
    exact fun hiff ↦ not_iff_self hiff.symm
  · have hFv : Fv = Fu := by
      ext x; simp only [Fv, Fu, Finset.mem_filter, wallLtVertex_succ_iff huv]
      exact ⟨fun ⟨hxA, hxu⟩ ↦ ⟨hxA, hxu.resolve_right fun hxeq ↦ h (hxeq ▸ hxA)⟩,
        fun ⟨hxA, hxu⟩ ↦ ⟨hxA, Or.inl hxu⟩⟩
    simp [h, hFv]

/-- The switches of `coloringOfSwitches S` are precisely `S \ {⊥, ⊤}`. -/
@[simp]
theorem switchesOfColoring_coloringOfSwitches (S : Finset (Wall n)) :
    switchesOfColoring (coloringOfSwitches S) = S \ {⊥, ⊤} := by
  ext x
  by_cases hx : x.IsInterior
  · obtain ⟨u, v, huv, rfl, _⟩ := hx.exists_succ_eq_wallAfter
    rw [wallAfter_mem_switchesOfColoring_iff huv, coloringOfSwitches_succ_ne_iff S huv]
  · rw [← filter_isInterior_eq_sdiff]
    simp only [Finset.mem_filter, hx, and_false, iff_false]
    exact fun hmem ↦ hx (isInterior_of_mem_switchesOfColoring hmem)

/-- When every wall of `S` is interior, `switchesOfColoring (coloringOfSwitches S) = S`. -/
theorem switchesOfColoring_coloringOfSwitches_of_isInterior {S : Finset (Wall n)}
    (hS : ∀ x ∈ S, x.IsInterior) : switchesOfColoring (coloringOfSwitches S) = S := by
  rw [switchesOfColoring_coloringOfSwitches, ← filter_isInterior_eq_sdiff,
    Finset.filter_true_of_mem hS]

private lemma eq_of_zero_eq_of_switchesOfColoring_eq (hn : 1 ≤ n) {c₁ c₂ : Fin n → Bool}
    (h0 : c₁ ⟨0, hn⟩ = c₂ ⟨0, hn⟩) (hS : switchesOfColoring c₁ = switchesOfColoring c₂) :
    c₁ = c₂ := by
  have hall : ∀ k : ℕ, (hk : k < n) → c₁ ⟨k, hk⟩ = c₂ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => exact fun _ ↦ h0
    | succ k ih =>
      intro hk
      let u : Fin n := ⟨k, by omega⟩
      let v : Fin n := ⟨k + 1, hk⟩
      have huv : u.val + 1 = v.val := rfl
      have hcu : c₁ u = c₂ u := ih (by omega)
      have hiff : (c₁ u ≠ c₁ v) ↔ (c₂ u ≠ c₂ v) := by
        rw [← wallAfter_mem_switchesOfColoring_iff huv, hS,
          wallAfter_mem_switchesOfColoring_iff huv]
      revert hcu hiff; cases c₁ u <;> cases c₂ u <;> cases c₁ v <;> cases c₂ v <;> decide
  exact funext fun v ↦ hall v.val v.isLt

/-- **Uniqueness of the reconstructed coloring `c_S`.** For `1 ≤ n`, `coloringOfSwitches S` is the
unique two-coloring `c : Fin n → Bool` satisfying `c ⟨0, hn⟩ = false` and
`switchesOfColoring c = S \ {⊥, ⊤}`. -/
theorem coloring_eq_coloringOfSwitches_iff (hn : 1 ≤ n) (S : Finset (Wall n))
    (c : Fin n → Bool) :
    (c ⟨0, hn⟩ = false ∧ switchesOfColoring c = S \ {⊥, ⊤}) ↔ c = coloringOfSwitches S := by
  refine ⟨fun ⟨hc0, hcS⟩ ↦ eq_of_zero_eq_of_switchesOfColoring_eq hn
    (hc0.trans (coloringOfSwitches_zero hn S).symm)
    (hcS.trans (switchesOfColoring_coloringOfSwitches S).symm), ?_⟩
  rintro rfl; exact ⟨coloringOfSwitches_zero hn S, switchesOfColoring_coloringOfSwitches S⟩

/-- Two colorings on `Fin n` have the same switch set if and only if they are equal or pointwise
negations of each other (i.e., isomorphic up to color swap). -/
theorem switchesOfColoring_eq_iff {c₁ c₂ : Fin n → Bool} :
    switchesOfColoring c₁ = switchesOfColoring c₂ ↔ c₁ = c₂ ∨ c₁ = fun v ↦ !c₂ v := by
  have hnot : switchesOfColoring (fun v ↦ !c₂ v) = switchesOfColoring c₂ := by
    ext x; simp only [mem_switchesOfColoring_iff]
    refine exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ?_
    cases c₂ u <;> cases c₂ v <;> decide
  refine ⟨fun hS ↦ ?_, fun h ↦ h.elim (fun h' ↦ h' ▸ rfl) fun h' ↦ h' ▸ hnot⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl (funext fun v ↦ v.elim0)
  · by_cases h0 : c₁ ⟨0, hn⟩ = c₂ ⟨0, hn⟩
    · exact Or.inl (eq_of_zero_eq_of_switchesOfColoring_eq hn h0 hS)
    · refine Or.inr (eq_of_zero_eq_of_switchesOfColoring_eq hn ?_ (hS.trans hnot.symm))
      revert h0; cases c₁ ⟨0, hn⟩ <;> cases c₂ ⟨0, hn⟩ <;> decide

/-- **Switch-count parity between ordered vertices.** For `u ≤ v` in `Fin n`, `c u = c v` holds if
and only if `c` has an even number of switches `x` with `VertexLtWall u x` and
`WallLtVertex x v`. -/
theorem coloring_eq_iff_even_switches (c : Fin n → Bool) {u v : Fin n} (huv : u ≤ v) :
    c u = c v ↔
      Even #((switchesOfColoring c).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x v) := by
  have hmain : ∀ d : ℕ, (hd : u.val + d < n) →
      (c u = c ⟨u.val + d, hd⟩ ↔ Even #((switchesOfColoring c).filter
        fun x ↦ VertexLtWall u x ∧ WallLtVertex x ⟨u.val + d, hd⟩)) := by
    intro d; induction d with
    | zero =>
      intro hd
      have hu : (⟨u.val + 0, hd⟩ : Fin n) = u := Fin.ext (by simp)
      have hemp : ((switchesOfColoring c).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x u) =
          ∅ := by
        ext x; simp only [Finset.mem_filter, vertexLtWall_def, wallLtVertex_def,
          Finset.notMem_empty, iff_false, not_and]; omega
      rw [hu, hemp, Finset.card_empty]; simp
    | succ d ih =>
      intro hd
      let w : Fin n := ⟨u.val + d, by omega⟩
      let v' : Fin n := ⟨u.val + (d + 1), hd⟩
      have hwv' : w.val + 1 = v'.val := by dsimp [w, v']; omega
      let Fw := (switchesOfColoring c).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x w
      let Fv' := (switchesOfColoring c).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x v'
      have hih : c u = c w ↔ Even #Fw := ih (by omega)
      have hnotFw : wallAfter w ∉ Fw := by simp [Fw, wallLtVertex_def]
      have hsplit : ∀ x : Wall n, (VertexLtWall u x ∧ WallLtVertex x v') ↔
          (VertexLtWall u x ∧ WallLtVertex x w) ∨ x = wallAfter w := fun x ↦ by
        simp only [vertexLtWall_def, wallLtVertex_def, Wall.ext_iff, Fin.ext_iff,
          val_wallAfter_val, w, v']; omega
      change c u = c v' ↔ Even #Fv'
      by_cases hsw : wallAfter w ∈ switchesOfColoring c
      · have hne : c w ≠ c v' := (wallAfter_mem_switchesOfColoring_iff hwv').mp hsw
        have hFv' : Fv' = insert (wallAfter w) Fw := by
          ext x; simp only [Fv', Fw, Finset.mem_filter, Finset.mem_insert, hsplit]
          exact ⟨fun ⟨hxS, hxw⟩ ↦ hxw.elim (fun hx ↦ Or.inr ⟨hxS, hx⟩) Or.inl,
            fun hx ↦ hx.elim (fun hxeq ↦ ⟨hxeq ▸ hsw, Or.inr hxeq⟩)
              fun ⟨hxS, hxw⟩ ↦ ⟨hxS, Or.inl hxw⟩⟩
        have hceqv : (c u = c v') ↔ ¬ (c u = c w) := by
          revert hne; cases c u <;> cases c w <;> cases c v' <;> decide
        rw [hFv', Finset.card_insert_of_notMem hnotFw, Nat.even_add_one, hceqv, hih]
      · have heq : c w = c v' :=
          not_ne_iff.mp ((wallAfter_mem_switchesOfColoring_iff hwv').not.mp hsw)
        have hFv' : Fv' = Fw := by
          ext x; simp only [Fv', Fw, Finset.mem_filter, hsplit]
          exact ⟨fun ⟨hxS, hxw⟩ ↦ ⟨hxS, hxw.resolve_right fun hxeq ↦ hsw (hxeq ▸ hxS)⟩,
            fun ⟨hxS, hxw⟩ ↦ ⟨hxS, Or.inl hxw⟩⟩
        rw [hFv', ← heq, hih]
  have hv_eq : v = ⟨u.val + (v.val - u.val), by omega⟩ := Fin.ext (Nat.add_sub_of_le huv).symm
  rw [hv_eq]; exact hmain (v.val - u.val) (by omega)

/-- Odd-parity counterpart of `coloring_eq_iff_even_switches`: for `u ≤ v` in `Fin n`, `c u ≠ c v`
holds if and only if `c` has an odd number of switches strictly between `u` and `v`. -/
theorem coloring_ne_iff_odd_switches (c : Fin n → Bool) {u v : Fin n} (huv : u ≤ v) :
    c u ≠ c v ↔
      Odd #((switchesOfColoring c).filter fun x ↦ VertexLtWall u x ∧ WallLtVertex x v) := by
  rw [ne_eq, coloring_eq_iff_even_switches c huv, Nat.not_even_iff_odd]

end BlocksAndSwitches

end Papers.arxiv_2609_31549
