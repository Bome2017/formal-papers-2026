module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Bekos, Giordano Da Lozzo, Petr
   Hliněný, Michael Kaufmann, "Product Structure Meets Track Layouts", arXiv:2608.27096,
   https://arxiv.org/abs/2608.27096. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27096.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Track Number Bounds for Graphs Having a Product Structure

This module formalizes Section 3 and the main combinatorial theorem
(Theorem 1) of Michael A. Bekos, Giordano Da Lozzo, Petr Hliněný, and Michael
Kaufmann, *Product Structure Meets Track Layouts* (`arXiv:2608.27096`), together with the Table 2
product-structure corollaries and concrete non-vacuity witnesses.

## Main definitions

- `pathPowerTrackIndex`, `trackGroupIndex`: the explicit track index formula
  `t_Ψ(x_i, y) = (2h + 1) * t_L(y) + ((i + 1) mod (2h + 1))` (`L383`, `L440`, `L520`).
- `pathPowerTrackAssignment`, `pathPowerStrongProdTrackLayout`: constructive `(2h + 1) * t`-track
  layout of `P^h ⊠ H` for Lemma 2.
- `pathStrongProdTrackLayout`: constructive `3 * t`-track layout of `P ⊠ H` for Lemma 1.
- `completeStrongProdTrackLayout`: constructive `r * t`-track layout of `K_r ⊠ H` for Lemma 3.
- `productStructureTrackLayout`: constructive `(2h + 1) * r * t`-track layout of
  `P^h ⊠ K_r ⊠ H` for Theorem 1.

## Main results

- `pathPowerTrackAssignment_different_tracks`, `pathPowerTrackAssignment_common_tracks`:
  Properties P.1–P.4 (`\label{p:different-tracks}`–`\label{mp:common-tracks}`).
- `etrackNumber_le_of_isContained_path_strongProd`,
  `trackNumber_le_of_isContained_path_strongProd`: Lemma 1,
  `tn(G) ≤ 3 * tn(H)` for `G ⊆ P ⊠ H`.
- `etrackNumber_le_of_isContained_pathPower_strongProd`,
  `trackNumber_le_of_isContained_pathPower_strongProd`: Lemma 2,
  `tn(G) ≤ (2h + 1) * tn(H)` for `G ⊆ P^h ⊠ H`.
- `pathPowerTrackIndex_empty_tracks_of_complete`,
  `etrackNumber_le_of_isContained_complete_strongProd`,
  `trackNumber_le_of_isContained_complete_strongProd`: Lemma 3,
  `tn(G) ≤ r * tn(H)` for `G ⊆ K_r ⊠ H`.
- `etrackNumber_le_of_isContained_product_structure`,
  `trackNumber_le_of_isContained_product_structure`: Theorem 1,
  `tn(G) ≤ (2h + 1) * r * tn(H)` for `G ⊆ P^h ⊠ K_r ⊠ H`.
- Table 2 corollaries and non-vacuity / X-crossing sharpness witnesses.
-/

public section

open scoped SimpleGraph

namespace Papers.arxiv_2608_27096

/-! ### 1. Modular Track-Index Assignment and Lexicographic Track Order -/

section ModularConstruction

variable {W : Type*}

/-- Track index formula `t_Ψ(x_i, y) = (2h + 1) * a + ((i + 1) mod (2h + 1))` using the 1-based
path index `i.val + 1 ∈ {1, ..., p}` from Sections 3–4 (`L383`, `L440`, `L520`). -/
def pathPowerTrackIndex (h t : ℕ) {p : ℕ} (i : Fin p) (a : Fin t) : Fin ((2 * h + 1) * t) :=
  ⟨(2 * h + 1) * a.val + (i.val + 1) % (2 * h + 1), by
    have hmod : (i.val + 1) % (2 * h + 1) < 2 * h + 1 := Nat.mod_lt _ (by omega)
    have ha : a.val + 1 ≤ t := a.isLt
    have hmul : (2 * h + 1) * (a.val + 1) ≤ (2 * h + 1) * t := Nat.mul_le_mul_left _ ha
    linarith⟩

/-- Evaluation of `pathPowerTrackIndex` as a natural number. -/
@[simp]
theorem pathPowerTrackIndex_val (h t : ℕ) {p : ℕ} (i : Fin p) (a : Fin t) :
    (pathPowerTrackIndex h t i a).val = (2 * h + 1) * a.val + (i.val + 1) % (2 * h + 1) := by
  rfl

/-- Quotient recovery: dividing `pathPowerTrackIndex h t i a` by `2h + 1` recovers `a`. -/
theorem pathPowerTrackIndex_div (h t : ℕ) {p : ℕ} (i : Fin p) (a : Fin t) :
    (pathPowerTrackIndex h t i a).val / (2 * h + 1) = a.val := by
  dsimp [pathPowerTrackIndex]
  have hpos : 0 < 2 * h + 1 := by omega
  have hlt : (i.val + 1) % (2 * h + 1) < 2 * h + 1 := Nat.mod_lt _ hpos
  rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, add_zero]

/-- Remainder recovery: reducing `pathPowerTrackIndex h t i a` modulo `2h + 1` recovers
`(i + 1) mod (2h + 1)`. -/
theorem pathPowerTrackIndex_mod (h t : ℕ) {p : ℕ} (i : Fin p) (a : Fin t) :
    (pathPowerTrackIndex h t i a).val % (2 * h + 1) = (i.val + 1) % (2 * h + 1) := by
  dsimp [pathPowerTrackIndex]
  rw [Nat.mul_add_mod, Nat.mod_mod]

/-- Equality of `pathPowerTrackIndex` values splits into equality of `H`-tracks and congruence of
path indices modulo `2h + 1`. -/
theorem pathPowerTrackIndex_eq_iff {h t p : ℕ} {i j : Fin p} {a b : Fin t} :
    pathPowerTrackIndex h t i a = pathPowerTrackIndex h t j b ↔
      a = b ∧ (i.val + 1) % (2 * h + 1) = (j.val + 1) % (2 * h + 1) := by
  constructor
  · intro heq
    have hdiv := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val / (2 * h + 1)) heq
    have hmod := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val % (2 * h + 1)) heq
    rw [pathPowerTrackIndex_div, pathPowerTrackIndex_div] at hdiv
    rw [pathPowerTrackIndex_mod, pathPowerTrackIndex_mod] at hmod
    exact ⟨Fin.ext hdiv, hmod⟩
  · rintro ⟨rfl, hmod⟩
    apply Fin.ext
    dsimp [pathPowerTrackIndex]
    omega

/-- Two natural numbers `i, j` satisfy `(i + 1) % m = (j + 1) % m` iff `i % m = j % m`. -/
private theorem succ_mod_eq_iff {i j m : ℕ} :
    (i + 1) % m = (j + 1) % m ↔ i % m = j % m := by
  constructor
  · intro h
    rcases le_total i j with hij | hji
    · have hdvd : m ∣ (j + 1) - (i + 1) := (Nat.modEq_iff_dvd' (by omega)).mp h
      have hdvd' : m ∣ j - i := by simpa [Nat.succ_sub_succ_eq_sub] using hdvd
      exact (Nat.modEq_iff_dvd' hij).mpr hdvd'
    · have hdvd : m ∣ (i + 1) - (j + 1) := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
      have hdvd' : m ∣ i - j := by simpa [Nat.succ_sub_succ_eq_sub] using hdvd
      exact ((Nat.modEq_iff_dvd' hji).mpr hdvd').symm
  · intro h
    rw [Nat.add_mod, h, ← Nat.add_mod]

/-- Key modular gap lemma: if `i < j` and `(i + 1) % m = (j + 1) % m`, then `i + m ≤ j`. -/
private theorem add_le_of_lt_of_mod_eq {i j m : ℕ} (hlt : i < j)
    (hmod : (i + 1) % m = (j + 1) % m) : i + m ≤ j := by
  have hmod' : i % m = j % m := succ_mod_eq_iff.mp hmod
  have hdvd : m ∣ j - i := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod'
  have hpos : 0 < j - i := by omega
  have hle : m ≤ j - i := Nat.le_of_dvd hpos hdvd
  omega

/-- The `H`-track group index `ℓ / (2h + 1)` associated with track `ℓ : Fin ((2h + 1) * t)`. -/
def trackGroupIndex (h t : ℕ) (ℓ : Fin ((2 * h + 1) * t)) : Fin t :=
  ⟨ℓ.val / (2 * h + 1), by
    have hlt : ℓ.val < t * (2 * h + 1) := by
      have h1 := ℓ.isLt
      nlinarith
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * h + 1)).mpr hlt⟩

/-- Evaluation of `trackGroupIndex` as a natural number. -/
@[simp]
theorem trackGroupIndex_val (h t : ℕ) (ℓ : Fin ((2 * h + 1) * t)) :
    (trackGroupIndex h t ℓ).val = ℓ.val / (2 * h + 1) := by
  rfl

/-- Constructive lexicographic linear order on each track fiber of `P^h ⊠ H`. -/
@[instance_reducible]
private def pathPowerTrackOrder {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t) (p h : ℕ)
    (ℓ : Fin ((2 * h + 1) * t)) :
    LinearOrder {v : Fin p × W // pathPowerTrackIndex h t v.1 (L.track v.2) = ℓ} :=
  let a₀ : Fin t := trackGroupIndex h t ℓ
  let _ : LinearOrder {y : W // L.track y = a₀} := L.order a₀
  @LinearOrder.lift' _ (Fin p ×ₗ {y : W // L.track y = a₀}) inferInstance
    (fun x ↦
      toLex (x.1.1,
        (⟨x.1.2, by
          apply Fin.ext
          have hdiv := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val / (2 * h + 1)) x.2
          rw [pathPowerTrackIndex_div] at hdiv
          exact hdiv⟩ : {y : W // L.track y = a₀})))
    (fun a b hab ↦ by
      have hpair : (a.1.1, a.1.2) = (b.1.1, b.1.2) := by
        have h1 : a.1.1 = b.1.1 := congrArg (fun z ↦ (ofLex z).1) hab
        have h2 : a.1.2 = b.1.2 := congrArg (fun z ↦ (ofLex z).2.1) hab
        exact Prod.ext h1 h2
      exact Subtype.ext hpair)

/-- The `(2h + 1) * t`-track assignment `Ψ` of `P^h ⊠ H` constructed in Lemma 2 (`L438-448`) and
Lemma 1 (`L381-389` at `h = 1`). -/
def pathPowerTrackAssignment {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t) (p h : ℕ) :
    TrackAssignment (graphPower (SimpleGraph.pathGraph p) h ⊠ H) ((2 * h + 1) * t) where
  track v := pathPowerTrackIndex h t v.1 (L.track v.2)
  valid := by
    intro u v huv htr
    rw [SimpleGraph.strongProd_adj] at huv
    obtain ⟨hne, h1, h2⟩ := huv
    have hdist : Nat.dist u.1.val v.1.val ≤ h := eq_or_graphPower_pathGraph_adj.mp h1
    obtain ⟨hH, hmod⟩ := pathPowerTrackIndex_eq_iff.mp htr
    have hu1 : u.1 = v.1 := by
      by_contra hne1
      have hne_val : u.1.val ≠ v.1.val := fun hv ↦ hne1 (Fin.ext hv)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hgap := add_le_of_lt_of_mod_eq hlt hmod
        simp only [Nat.dist] at hdist
        omega
      · have hgap := add_le_of_lt_of_mod_eq hgt hmod.symm
        simp only [Nat.dist] at hdist
        omega
    rcases h2 with heq2 | hadj2
    · exact hne (Prod.ext hu1 heq2)
    · exact L.valid hadj2 hH
  order := pathPowerTrackOrder L p h

/-- Evaluation of the track function of `pathPowerTrackAssignment`. -/
@[simp]
theorem pathPowerTrackAssignment_track {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (p h : ℕ) (v : Fin p × W) :
    (pathPowerTrackAssignment L p h).track v = pathPowerTrackIndex h t v.1 (L.track v.2) := by
  rfl

/-- Recovering the `H`-track index from membership in a track fiber of
`pathPowerTrackAssignment`. -/
theorem track_snd_of_pathPowerTrackAssignment {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    {p h : ℕ} {ℓ : Fin ((2 * h + 1) * t)} {v : Fin p × W}
    (hv : (pathPowerTrackAssignment L p h).track v = ℓ) :
    L.track v.2 = trackGroupIndex h t ℓ := by
  apply Fin.ext
  have hdiv := congrArg (fun k : Fin ((2 * h + 1) * t) ↦ k.val / (2 * h + 1)) hv
  rw [pathPowerTrackAssignment_track, pathPowerTrackIndex_div] at hdiv
  exact hdiv

/-- Lexicographic order characterization of `pathPowerTrackAssignment`: on any track `ℓ`,
`(i, y) ≺_ℓ (i', y')` iff `i < i'` or (`i = i'` and `y ≺_a y'` in `L`), matching Section 4
(`L531`). -/
theorem pathPowerTrackAssignment_lt_iff {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (p h : ℕ) {ℓ : Fin ((2 * h + 1) * t)}
    (u v : {x : Fin p × W // (pathPowerTrackAssignment L p h).track x = ℓ}) :
    (pathPowerTrackAssignment L p h).lt u v ↔
      u.1.1 < v.1.1 ∨
      (u.1.1 = v.1.1 ∧
        L.lt
          (⟨u.1.2, track_snd_of_pathPowerTrackAssignment L u.2⟩ :
            {y : W // L.track y = trackGroupIndex h t ℓ})
          (⟨v.1.2, track_snd_of_pathPowerTrackAssignment L v.2⟩ :
            {y : W // L.track y = trackGroupIndex h t ℓ})) := by
  let _ : LinearOrder {y : W // L.track y = trackGroupIndex h t ℓ} :=
    L.order (trackGroupIndex h t ℓ)
  exact @Prod.Lex.lt_iff (Fin p) {y : W // L.track y = trackGroupIndex h t ℓ} _ _ _ _

/-- Properties P.1 (`\label{p:different-tracks}`, `h = 1`) and P.3:
whenever `i ≢ j mod (2h + 1)`, every vertex in `x_i[H]` lies on a different track from every vertex
in `x_j[H]`. -/
theorem pathPowerTrackAssignment_different_tracks {H : SimpleGraph W} {t : ℕ}
    (L : TrackLayout H t) (p h : ℕ) {i j : Fin p}
    (hmod : (i.val + 1) % (2 * h + 1) ≠ (j.val + 1) % (2 * h + 1)) (y z : W) :
    (pathPowerTrackAssignment L p h).track (i, y) ≠
      (pathPowerTrackAssignment L p h).track (j, z) := by
  intro heq
  rw [pathPowerTrackAssignment_track, pathPowerTrackAssignment_track] at heq
  exact hmod (pathPowerTrackIndex_eq_iff.mp heq).2

/-- Properties P.2 (`\label{p:common-tracks}`, `h = 1`) and P.4:
whenever `i < j` and `i ≡ j mod (2h + 1)`, vertices in `x_i[H]` and `x_j[H]` with the same
`H`-track share a track in `Ψ`, and the vertex in `x_i[H]` precedes the vertex in `x_j[H]`. -/
theorem pathPowerTrackAssignment_common_tracks {H : SimpleGraph W} {t : ℕ}
    (L : TrackLayout H t) (p h : ℕ) {i j : Fin p} (hij : i < j)
    (hmod : (i.val + 1) % (2 * h + 1) = (j.val + 1) % (2 * h + 1)) {y z : W}
    (hyz : L.track y = L.track z) :
    ∃ (ℓ : Fin ((2 * h + 1) * t))
      (hu : (pathPowerTrackAssignment L p h).track (i, y) = ℓ)
      (hv : (pathPowerTrackAssignment L p h).track (j, z) = ℓ),
      (pathPowerTrackAssignment L p h).lt ⟨(i, y), hu⟩ ⟨(j, z), hv⟩ := by
  refine ⟨pathPowerTrackIndex h t i (L.track y), rfl, ?_, ?_⟩
  · rw [pathPowerTrackAssignment_track]
    exact pathPowerTrackIndex_eq_iff.mpr ⟨hyz.symm, hmod.symm⟩
  · rw [pathPowerTrackAssignment_lt_iff]
    exact Or.inl hij

/-- Core X-crossing freedom proof for Lemma 2 and Lemma 1: `pathPowerTrackAssignment L p h` has
no X-crossings. -/
def pathPowerStrongProdTrackLayout {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (p h : ℕ) : TrackLayout (graphPower (SimpleGraph.pathGraph p) h ⊠ H) ((2 * h + 1) * t) where
  toTrackAssignment := pathPowerTrackAssignment L p h
  no_xCrossing := by
    rw [TrackAssignment.hasXCrossing_iff]
    rintro ⟨ℓ₁, ℓ₂, u, u', v, v', huv, hu'v', hu_lt, hv_lt⟩
    rw [SimpleGraph.strongProd_adj] at huv hu'v'
    have hdist1 : Nat.dist u.1.1.val v.1.1.val ≤ h :=
      eq_or_graphPower_pathGraph_adj.mp huv.2.1
    have hdist2 : Nat.dist u'.1.1.val v'.1.1.val ≤ h :=
      eq_or_graphPower_pathGraph_adj.mp hu'v'.2.1
    rw [pathPowerTrackAssignment_lt_iff] at hu_lt hv_lt
    have hu_eq_tr : pathPowerTrackIndex h t u.1.1 (L.track u.1.2) =
        pathPowerTrackIndex h t u'.1.1 (L.track u'.1.2) := u.2.trans u'.2.symm
    have hv_eq_tr : pathPowerTrackIndex h t v'.1.1 (L.track v'.1.2) =
        pathPowerTrackIndex h t v.1.1 (L.track v.1.2) := v'.2.trans v.2.symm
    have hmod_u : (u.1.1.val + 1) % (2 * h + 1) = (u'.1.1.val + 1) % (2 * h + 1) :=
      (pathPowerTrackIndex_eq_iff.mp hu_eq_tr).2
    have hmod_v : (v'.1.1.val + 1) % (2 * h + 1) = (v.1.1.val + 1) % (2 * h + 1) :=
      (pathPowerTrackIndex_eq_iff.mp hv_eq_tr).2
    have hu_le : u.1.1.val ≤ u'.1.1.val := by
      rcases hu_lt with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq (congrArg Fin.val heq)
    have hv_le : v'.1.1.val ≤ v.1.1.val := by
      rcases hv_lt with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq (congrArg Fin.val heq)
    -- Step 1: Modular gap forces `u.1.1 = u'.1.1` and `v'.1.1 = v.1.1`.
    have hu_eq : u.1.1 = u'.1.1 := by
      rcases eq_or_lt_of_le hu_le with heq | hlt
      · exact Fin.ext heq
      · have hgap := add_le_of_lt_of_mod_eq hlt hmod_u
        simp only [Nat.dist] at hdist1 hdist2
        omega
    have hv_eq : v'.1.1 = v.1.1 := by
      rcases eq_or_lt_of_le hv_le with heq | hlt
      · exact Fin.ext heq
      · have hgap := add_le_of_lt_of_mod_eq hlt hmod_v
        simp only [Nat.dist] at hdist1 hdist2
        omega
    -- Step 2: Therefore the strict track inequalities come from `L.lt` on the `H`-coordinates.
    let a₁ : Fin t := trackGroupIndex h t ℓ₁
    let a₂ : Fin t := trackGroupIndex h t ℓ₂
    have hua₁ : L.track u.1.2 = a₁ := track_snd_of_pathPowerTrackAssignment L u.2
    have hu'a₁ : L.track u'.1.2 = a₁ := track_snd_of_pathPowerTrackAssignment L u'.2
    have hva₂ : L.track v.1.2 = a₂ := track_snd_of_pathPowerTrackAssignment L v.2
    have hv'a₂ : L.track v'.1.2 = a₂ := track_snd_of_pathPowerTrackAssignment L v'.2
    have hu_H : L.lt (⟨u.1.2, hua₁⟩ : {y : W // L.track y = a₁})
        (⟨u'.1.2, hu'a₁⟩ : {y : W // L.track y = a₁}) := by
      rcases hu_lt with hlt | ⟨_, hltH⟩
      · exact absurd (hu_eq ▸ hlt) (lt_irrefl _)
      · exact hltH
    have hv_H : L.lt (⟨v'.1.2, hv'a₂⟩ : {y : W // L.track y = a₂})
        (⟨v.1.2, hva₂⟩ : {y : W // L.track y = a₂}) := by
      rcases hv_lt with hlt | ⟨_, hltH⟩
      · exact absurd (hv_eq ▸ hlt) (lt_irrefl _)
      · exact hltH
    -- Step 3: Split on whether the two `H`-track groups coincide or differ.
    by_cases ha : a₁ = a₂
    · -- Same `H`-track group: `H`-edges are forbidden, so `u.1.2 = v.1.2` and `u'.1.2 = v'.1.2`.
      have heq1 : u.1.2 = v.1.2 := huv.2.2.resolve_right fun hadj ↦
        L.valid hadj (hua₁.trans (ha.trans hva₂.symm))
      have heq2 : u'.1.2 = v'.1.2 := hu'v'.2.2.resolve_right fun hadj ↦
        L.valid hadj (hu'a₁.trans (ha.trans hv'a₂.symm))
      have hv_H' : L.lt (⟨u'.1.2, hu'a₁⟩ : {y : W // L.track y = a₁})
          (⟨u.1.2, hua₁⟩ : {y : W // L.track y = a₁}) := by
        have hcast := (L.toTrackAssignment.lt_cast ha.symm ⟨v'.1.2, hv'a₂⟩ ⟨v.1.2, hva₂⟩).mp hv_H
        have hsub1 : (⟨v'.1.2, hv'a₂.trans ha.symm⟩ : {y : W // L.track y = a₁}) =
            ⟨u'.1.2, hu'a₁⟩ := Subtype.ext heq2.symm
        have hsub2 : (⟨v.1.2, hva₂.trans ha.symm⟩ : {y : W // L.track y = a₁}) =
            ⟨u.1.2, hua₁⟩ := Subtype.ext heq1.symm
        rw [← hsub1, ← hsub2]
        exact hcast
      exact L.lt_asymm hu_H hv_H'
    · -- Different `H`-track groups: both pairs are edges of `H`, giving an X-crossing in `L`.
      have hadj1 : H.Adj u.1.2 v.1.2 := huv.2.2.resolve_left fun heq ↦
        ha (hua₁.symm.trans ((congrArg L.track heq).trans hva₂))
      have hadj2 : H.Adj u'.1.2 v'.1.2 := hu'v'.2.2.resolve_left fun heq ↦
        ha (hu'a₁.symm.trans ((congrArg L.track heq).trans hv'a₂))
      exact L.no_xCrossing (TrackAssignment.hasXCrossing_iff.mpr ⟨a₁, a₂, ⟨u.1.2, hua₁⟩,
        ⟨u'.1.2, hu'a₁⟩, ⟨v.1.2, hva₂⟩, ⟨v'.1.2, hv'a₂⟩, hadj1, hadj2, hu_H, hv_H⟩)

/-- The underlying track assignment of `pathPowerStrongProdTrackLayout` is
`pathPowerTrackAssignment`. -/
@[simp]
theorem pathPowerStrongProdTrackLayout_toTrackAssignment {H : SimpleGraph W} {t : ℕ}
    (L : TrackLayout H t) (p h : ℕ) :
    (pathPowerStrongProdTrackLayout L p h).toTrackAssignment =
      pathPowerTrackAssignment L p h := by
  rfl

/-- Track function of `pathPowerStrongProdTrackLayout`. -/
theorem pathPowerStrongProdTrackLayout_track {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (p h : ℕ) (v : Fin p × W) :
    (pathPowerStrongProdTrackLayout L p h).track v = pathPowerTrackIndex h t v.1 (L.track v.2) := by
  rfl

/-- Specialization of `pathPowerStrongProdTrackLayout` at `h = 1`: constructive `3t`-track layout
of `P ⊠ H` (Lemma 1). -/
def pathStrongProdTrackLayout {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t) (p : ℕ) :
    TrackLayout (SimpleGraph.pathGraph p ⊠ H) (3 * t) :=
  (pathPowerStrongProdTrackLayout L p 1).comap
    (SimpleGraph.Copy.ofLE _ _ (by rw [graphPower_one]))

end ModularConstruction

/-! ### 2. Lemmas 1, 2, 3 and Theorem 1 -/

section MainTheorems

variable {U V W : Type*}

/-- **Lemma 2 (`\label{lem:power}`, extended version)**: for any graph `G ⊑ P^h ⊠ H` where `P` is
a path graph, `etn(G) ≤ (2h + 1) * etn(H)`. -/
theorem etrackNumber_le_of_isContained_pathPower_strongProd {P : SimpleGraph U}
    {G : SimpleGraph V} {H : SimpleGraph W} {h : ℕ} (hP : IsPathGraph P)
    (hGH : G ⊑ graphPower P h ⊠ H) :
    etrackNumber G ≤ ((2 * h + 1 : ℕ) : ℕ∞) * etrackNumber H := by
  by_cases htop : etrackNumber H = ⊤
  · rw [htop, ENat.mul_top (by norm_cast : ((2 * h + 1 : ℕ) : ℕ∞) ≠ 0)]
    exact le_top
  · obtain ⟨t, ht, hL⟩ := exists_trackLayout_of_etrackNumber_ne_top htop
    obtain ⟨L⟩ := hasTrackLayout_iff.mp hL
    obtain ⟨p, _, ⟨eP⟩⟩ := isPathGraph_iff.mp hP
    have hcopy : G ⊑ graphPower (SimpleGraph.pathGraph p) h ⊠ H :=
      hGH.trans (strongProdCongr (graphPowerIso eP h) SimpleGraph.Iso.refl).isContained
    have hLG : HasTrackLayout G ((2 * h + 1) * t) :=
      HasTrackLayout.of_isContained hcopy
        (hasTrackLayout_iff.mpr ⟨pathPowerStrongProdTrackLayout L p h⟩)
    calc etrackNumber G ≤ (((2 * h + 1) * t : ℕ) : ℕ∞) :=
          etrackNumber_le_of_hasTrackLayout hLG
      _ = ((2 * h + 1 : ℕ) : ℕ∞) * (t : ℕ∞) := by push_cast; rfl
      _ = ((2 * h + 1 : ℕ) : ℕ∞) * etrackNumber H := by rw [ht]

/-- **Lemma 2 (`\label{lem:power}`, `main.tex:432-434`)**: for every finite graph `G` with
`G ⊑ P^h ⊠ H`, where `P` is a path graph, `tn(G) ≤ (2h + 1) * tn(H)`. -/
theorem trackNumber_le_of_isContained_pathPower_strongProd [Finite V] [Finite W]
    {P : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} {h : ℕ} (hP : IsPathGraph P)
    (hGH : G ⊑ graphPower P h ⊠ H) :
    trackNumber G ≤ (2 * h + 1) * trackNumber H := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, Nat.cast_mul, coe_trackNumber]
  exact etrackNumber_le_of_isContained_pathPower_strongProd hP hGH

/-- **Lemma 1 (`\label{lem:path}`, extended version)**: for any graph `G ⊑ P ⊠ H` where `P` is a
path graph, `etn(G) ≤ 3 * etn(H)`. -/
theorem etrackNumber_le_of_isContained_path_strongProd {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (hP : IsPathGraph P) (hGH : G ⊑ P ⊠ H) :
    etrackNumber G ≤ 3 * etrackNumber H := by
  have h1 : G ⊑ graphPower P 1 ⊠ H := by rwa [graphPower_one]
  simpa using etrackNumber_le_of_isContained_pathPower_strongProd hP h1

/-- **Lemma 1 (`\label{lem:path}`, `main.tex:376-378`)**: for every finite graph `G` with
`G ⊑ P ⊠ H`, where `P` is a path graph, `tn(G) ≤ 3 * tn(H)`. -/
theorem trackNumber_le_of_isContained_path_strongProd [Finite V] [Finite W]
    {P : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} (hP : IsPathGraph P)
    (hGH : G ⊑ P ⊠ H) :
    trackNumber G ≤ 3 * trackNumber H := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, Nat.cast_mul, coe_trackNumber]
  exact etrackNumber_le_of_isContained_path_strongProd hP hGH

/-- Empty-track property used in the proof of Lemma 3 (`L466`): when `P = pathGraph r` and
`h = r - 1` (`r ≥ 2`), the track layout `pathPowerStrongProdTrackLayout L r (r - 1)` assigns no
vertex to any track whose remainder modulo `2(r - 1) + 1` is `0` or lies strictly between `r` and
`2(r - 1) + 1`. -/
theorem pathPowerTrackIndex_empty_tracks_of_complete {r t : ℕ} (hr : 2 ≤ r) (i : Fin r)
    (a : Fin t) :
    let q := (pathPowerTrackIndex (r - 1) t i a).val % (2 * (r - 1) + 1)
    1 ≤ q ∧ q ≤ r := by
  rw [pathPowerTrackIndex_mod]
  have hlt : i.val + 1 < 2 * (r - 1) + 1 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

/-- Constructive `r * t`-track layout of `K_r ⊠ H`, obtained by compressing the `r - 1` empty track
groups from Lemma 2 applied to `P_r^{r - 1} = K_r` (Lemma 3, `L465-467`). -/
noncomputable def completeStrongProdTrackLayout {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (r : ℕ) : TrackLayout ((⊤ : SimpleGraph (Fin r)) ⊠ H) (r * t) := by
  rcases r with _ | r'
  · exact
      { track := fun x ↦ Fin.elim0 x.1
        valid := fun x ↦ Fin.elim0 x.1
        order := fun i ↦ Fin.elim0 (by simpa using i)
        no_xCrossing := by
          rw [TrackAssignment.hasXCrossing_iff]
          rintro ⟨i, _⟩
          exact Fin.elim0 (by simpa using i) }
  · let r := r' + 1
    let Ψ₀ : TrackLayout ((⊤ : SimpleGraph (Fin r)) ⊠ H) ((2 * (r - 1) + 1) * t) :=
      (pathPowerStrongProdTrackLayout L r (r - 1)).ofLE
        (by rw [graphPower_pathGraph_eq_top (by omega)])
    refine Ψ₀.relabelOfTrackEq
      (fun x ↦ ⟨r * (L.track x.2).val + x.1.val, by
        change r * (L.track x.2).val + x.1.val < r * t
        have h1 : x.1.val < r := x.1.isLt
        have h2 : (L.track x.2).val + 1 ≤ t := (L.track x.2).isLt
        have hmul : r * ((L.track x.2).val + 1) ≤ r * t := Nat.mul_le_mul_left _ h2
        linarith⟩) ?_
    intro u v heq
    have hval : r * (L.track u.2).val + u.1.val = r * (L.track v.2).val + v.1.val :=
      congrArg Fin.val heq
    have hrpos : 0 < r := Nat.succ_pos r'
    have hdiv : (r * (L.track u.2).val + u.1.val) / r =
        (r * (L.track v.2).val + v.1.val) / r := congrArg (· / r) hval
    have hmod : (r * (L.track u.2).val + u.1.val) % r =
        (r * (L.track v.2).val + v.1.val) % r := congrArg (· % r) hval
    rw [Nat.mul_add_div hrpos, Nat.div_eq_of_lt u.1.isLt, add_zero,
      Nat.mul_add_div hrpos, Nat.div_eq_of_lt v.1.isLt, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u.1.isLt,
      Nat.mul_add_mod, Nat.mod_eq_of_lt v.1.isLt] at hmod
    have htr : L.track u.2 = L.track v.2 := Fin.ext hdiv
    have hi : u.1 = v.1 := Fin.ext hmod
    simp only [Ψ₀, TrackLayout.ofLE_track, pathPowerStrongProdTrackLayout_track]
    exact pathPowerTrackIndex_eq_iff.mpr ⟨htr, by rw [hi]⟩

/-- **Lemma 3 (`\label{lem:complete}`, extended version)**: for any graph `G ⊑ K_r ⊠ H`,
`etn(G) ≤ r * etn(H)`. -/
theorem etrackNumber_le_of_isContained_complete_strongProd {G : SimpleGraph V} {H : SimpleGraph W}
    {r : ℕ} (hGH : G ⊑ (⊤ : SimpleGraph (Fin r)) ⊠ H) :
    etrackNumber G ≤ (r : ℕ∞) * etrackNumber H := by
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain ⟨f⟩ := hGH
    have : IsEmpty V := ⟨fun v ↦ Fin.elim0 (f v).1⟩
    calc etrackNumber G ≤ (0 : ℕ) := etrackNumber_le_of_hasTrackLayout
          (hasTrackLayout_zero_of_isEmpty G)
      _ = (0 : ℕ∞) * etrackNumber H := by simp
  · by_cases htop : etrackNumber H = ⊤
    · rw [htop, ENat.mul_top (by exact_mod_cast hr0)]
      exact le_top
    · obtain ⟨t, ht, hL⟩ := exists_trackLayout_of_etrackNumber_ne_top htop
      obtain ⟨L⟩ := hasTrackLayout_iff.mp hL
      have hLG : HasTrackLayout G (r * t) :=
        HasTrackLayout.of_isContained hGH
          (hasTrackLayout_iff.mpr ⟨completeStrongProdTrackLayout L r⟩)
      calc etrackNumber G ≤ ((r * t : ℕ) : ℕ∞) := etrackNumber_le_of_hasTrackLayout hLG
        _ = (r : ℕ∞) * (t : ℕ∞) := by push_cast; rfl
        _ = (r : ℕ∞) * etrackNumber H := by rw [ht]

/-- **Lemma 3 (`\label{lem:complete}`, `main.tex:462-464`)**: for every finite graph `G` with
`G ⊑ K_r ⊠ H`, `tn(G) ≤ r * tn(H)`. -/
theorem trackNumber_le_of_isContained_complete_strongProd [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : ℕ}
    (hGH : G ⊑ (⊤ : SimpleGraph (Fin r)) ⊠ H) :
    trackNumber G ≤ r * trackNumber H := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, Nat.cast_mul, coe_trackNumber]
  exact etrackNumber_le_of_isContained_complete_strongProd hGH

/-- Constructive `(2h + 1) * r * t`-track layout of `P^h ⊠ K_r ⊠ H` combining Lemma 3 and
Lemma 2 (`L469`). -/
noncomputable def productStructureTrackLayout {H : SimpleGraph W} {t : ℕ} (L : TrackLayout H t)
    (p h r : ℕ) :
    TrackLayout ((graphPower (SimpleGraph.pathGraph p) h ⊠ (⊤ : SimpleGraph (Fin r))) ⊠ H)
      ((2 * h + 1) * (r * t)) :=
  (pathPowerStrongProdTrackLayout (completeStrongProdTrackLayout L r) p h).comap
    (strongProdAssoc (graphPower (SimpleGraph.pathGraph p) h) (⊤ : SimpleGraph (Fin r)) H).toCopy

/-- **Theorem 1 (`\label{thm:main}`, extended version)**: for any graph `G ⊑ P^h ⊠ K_r ⊠ H` where
`P` is a path graph, `etn(G) ≤ (2h + 1) * r * etn(H)`. -/
theorem etrackNumber_le_of_isContained_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {h r : ℕ} (hP : IsPathGraph P)
    (hGH : G ⊑ (graphPower P h ⊠ (⊤ : SimpleGraph (Fin r))) ⊠ H) :
    etrackNumber G ≤ ((2 * h + 1 : ℕ) : ℕ∞) * (r : ℕ∞) * etrackNumber H := by
  have hG' : G ⊑ graphPower P h ⊠ ((⊤ : SimpleGraph (Fin r)) ⊠ H) :=
    hGH.trans (strongProdAssoc (graphPower P h) (⊤ : SimpleGraph (Fin r)) H).isContained
  calc etrackNumber G
      ≤ ((2 * h + 1 : ℕ) : ℕ∞) * etrackNumber ((⊤ : SimpleGraph (Fin r)) ⊠ H) :=
        etrackNumber_le_of_isContained_pathPower_strongProd hP hG'
    _ ≤ ((2 * h + 1 : ℕ) : ℕ∞) * ((r : ℕ∞) * etrackNumber H) := by
        gcongr
        exact etrackNumber_le_of_isContained_complete_strongProd SimpleGraph.IsContained.rfl
    _ = ((2 * h + 1 : ℕ) : ℕ∞) * (r : ℕ∞) * etrackNumber H := by rw [mul_assoc]

/-- **Theorem 1 (`\label{thm:main}`, `main.tex:265-267`)**: for every finite graph `G` such that
`G ⊑ P^h ⊠ K_r ⊠ H` (where `P` is a path graph), `tn(G) ≤ (2h + 1) * r * tn(H)`. -/
theorem trackNumber_le_of_isContained_product_structure [Finite V] [Finite W]
    {P : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} {h r : ℕ} (hP : IsPathGraph P)
    (hGH : G ⊑ (graphPower P h ⊠ (⊤ : SimpleGraph (Fin r))) ⊠ H) :
    trackNumber G ≤ (2 * h + 1) * r * trackNumber H := by
  rw [← ENat.natCast_le_natCast, coe_trackNumber, Nat.cast_mul, Nat.cast_mul, coe_trackNumber]
  exact etrackNumber_le_of_isContained_product_structure hP hGH

/-- Right-associated version of Theorem 1: `G ⊑ P^h ⊠ (K_r ⊠ H)` implies
`tn(G) ≤ (2h + 1) * r * tn(H)`. -/
theorem trackNumber_le_of_isContained_product_structure_right [Finite V] [Finite W]
    {P : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W} {h r : ℕ} (hP : IsPathGraph P)
    (hGH : G ⊑ graphPower P h ⊠ ((⊤ : SimpleGraph (Fin r)) ⊠ H)) :
    trackNumber G ≤ (2 * h + 1) * r * trackNumber H :=
  trackNumber_le_of_isContained_product_structure hP
    (hGH.trans (strongProdAssoc (graphPower P h) (⊤ : SimpleGraph (Fin r)) H).symm.isContained)

end MainTheorems

/-! ### 3. Table 2 Product-Structure Corollaries -/

section TableCorollaries

variable {U V W : Type*} [Finite V] [Finite W]

/-- Table 2, Row 1 (Planar graphs): `G ⊑ P ⊠ K_3 ⊠ H` with `tn(H) ≤ 25` gives `tn(G) ≤ 225`. -/
theorem trackNumber_le_225_of_planar_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (hP : IsPathGraph P)
    (hG : G ⊑ (P ⊠ (⊤ : SimpleGraph (Fin 3))) ⊠ H) (hH : trackNumber H ≤ 25) :
    trackNumber G ≤ 225 := by
  have h1 : G ⊑ (graphPower P 1 ⊠ (⊤ : SimpleGraph (Fin 3))) ⊠ H := by rwa [graphPower_one]
  have hle := trackNumber_le_of_isContained_product_structure hP h1
  omega

/-- Table 2, Row 2 (1-planar and optimal 2-planar graphs): `G ⊑ P^2 ⊠ K_3 ⊠ H` with `tn(H) ≤ 25`
gives `tn(G) ≤ 375`. -/
theorem trackNumber_le_375_of_onePlanar_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (hP : IsPathGraph P)
    (hG : G ⊑ (graphPower P 2 ⊠ (⊤ : SimpleGraph (Fin 3))) ⊠ H) (hH : trackNumber H ≤ 25) :
    trackNumber G ≤ 375 := by
  have hle := trackNumber_le_of_isContained_product_structure hP hG
  omega

/-- Table 2, Row 3 (Optimal 3-planar graphs): `G ⊑ P^3 ⊠ K_4 ⊠ H` with `tn(H) ≤ 25` gives
`tn(G) ≤ 700`. -/
theorem trackNumber_le_700_of_optimalThreePlanar_product_structure {P : SimpleGraph U}
    {G : SimpleGraph V} {H : SimpleGraph W} (hP : IsPathGraph P)
    (hG : G ⊑ (graphPower P 3 ⊠ (⊤ : SimpleGraph (Fin 4))) ⊠ H) (hH : trackNumber H ≤ 25) :
    trackNumber G ≤ 700 := by
  have hle := trackNumber_le_of_isContained_product_structure hP hG
  omega

/-- Table 2, Row 4 (Genus-`k` graphs): `G ⊑ P ⊠ K_{max(2k, 3)} ⊠ H` with `tn(H) ≤ 5 * 30^4`
(Wiechert's bound for `4`-trees) gives `tn(G) ≤ 15 * 30^4 * max (2 * k) 3`. -/
theorem trackNumber_le_genus_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (hP : IsPathGraph P)
    (hG : G ⊑ (P ⊠ (⊤ : SimpleGraph (Fin (max (2 * k) 3)))) ⊠ H)
    (hH : trackNumber H ≤ (4 + 1) * (2 ^ (4 + 1) - 2) ^ 4) :
    trackNumber G ≤ 15 * 30 ^ 4 * max (2 * k) 3 := by
  have h1 : G ⊑ (graphPower P 1 ⊠ (⊤ : SimpleGraph (Fin (max (2 * k) 3)))) ⊠ H := by
    rwa [graphPower_one]
  have hle := trackNumber_le_of_isContained_product_structure hP h1
  have hH' : trackNumber H ≤ 5 * 30 ^ 4 := by simpa using hH
  have hmul : 3 * max (2 * k) 3 * trackNumber H ≤ 3 * max (2 * k) 3 * (5 * 30 ^ 4) :=
    Nat.mul_le_mul_left _ hH'
  linarith

/-- Table 2, Row 5 (`k`-framed and `k`-map graphs): `G ⊑ P^{⌊k/2⌋} ⊠ K_{max(3, k - 2)} ⊠ H`
with `tn(H) ≤ 25` gives `tn(G) ≤ 25 * (2 * (k / 2) + 1) * max 3 (k - 2)`. -/
theorem trackNumber_le_kFramed_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (hP : IsPathGraph P)
    (hG : G ⊑ (graphPower P (k / 2) ⊠ (⊤ : SimpleGraph (Fin (max 3 (k - 2))))) ⊠ H)
    (hH : trackNumber H ≤ 25) :
    trackNumber G ≤ 25 * (2 * (k / 2) + 1) * max 3 (k - 2) := by
  have hle := trackNumber_le_of_isContained_product_structure hP hG
  have hmul := Nat.mul_le_mul_left ((2 * (k / 2) + 1) * max 3 (k - 2)) hH
  calc trackNumber G ≤ (2 * (k / 2) + 1) * max 3 (k - 2) * trackNumber H := hle
    _ ≤ (2 * (k / 2) + 1) * max 3 (k - 2) * 25 := hmul
    _ = 25 * (2 * (k / 2) + 1) * max 3 (k - 2) := by ring

/-- Table 2, Row 6 (`k`-planar graphs): `G ⊑ P ⊠ K_{18k^2 + 48k + 30} ⊠ H` with Wiechert's bound
at `λ = (k + 4).choose 3` gives `tn(G) ≤ 3 * (18k^2 + 48k + 30) * (λ + 1) * (2^{λ+1} - 2)^λ`. -/
theorem trackNumber_le_kPlanar_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (hP : IsPathGraph P)
    (hG : G ⊑ (P ⊠ (⊤ : SimpleGraph (Fin (18 * k ^ 2 + 48 * k + 30)))) ⊠ H)
    (hH : trackNumber H ≤
      (Nat.choose (k + 4) 3 + 1) * (2 ^ (Nat.choose (k + 4) 3 + 1) - 2) ^ Nat.choose (k + 4) 3) :
    trackNumber G ≤
      3 * (18 * k ^ 2 + 48 * k + 30) * (Nat.choose (k + 4) 3 + 1) *
        (2 ^ (Nat.choose (k + 4) 3 + 1) - 2) ^ Nat.choose (k + 4) 3 := by
  have h1 : G ⊑ (graphPower P 1 ⊠ (⊤ : SimpleGraph (Fin (18 * k ^ 2 + 48 * k + 30)))) ⊠ H := by
    rwa [graphPower_one]
  have hle := trackNumber_le_of_isContained_product_structure hP h1
  have hmul := Nat.mul_le_mul_left (3 * (18 * k ^ 2 + 48 * k + 30)) hH
  calc trackNumber G ≤ 3 * (18 * k ^ 2 + 48 * k + 30) * trackNumber H := hle
    _ ≤ 3 * (18 * k ^ 2 + 48 * k + 30) *
        ((Nat.choose (k + 4) 3 + 1) *
          (2 ^ (Nat.choose (k + 4) 3 + 1) - 2) ^ Nat.choose (k + 4) 3) := hmul
    _ = 3 * (18 * k ^ 2 + 48 * k + 30) * (Nat.choose (k + 4) 3 + 1) *
        (2 ^ (Nat.choose (k + 4) 3 + 1) - 2) ^ Nat.choose (k + 4) 3 := by ring

/-- Table 2, Row 7 (`k`-string graphs): `G ⊑ H ⊠ P` with `P` a path gives
`tn(G) ≤ 3 * tn(H)`. -/
theorem trackNumber_le_kString_product_structure {P : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (hP : IsPathGraph P) (hG : G ⊑ H ⊠ P) :
    trackNumber G ≤ 3 * trackNumber H :=
  trackNumber_le_of_isContained_path_strongProd hP (hG.trans (strongProdComm H P).isContained)

end TableCorollaries

/-! ### 4. Concrete Non-Vacuity and X-Crossing Sharpness Witnesses -/

section Witnesses

/-- Joint-hypothesis non-vacuity witness for Theorem 1 on a concrete nontrivial product graph
`G = P_4^2 ⊠ K_3 ⊠ K_2` (24 vertices, non-complete, nonempty edges): all hypotheses of Theorem 1
are jointly inhabited and yield `tn(G) ≤ (2 * 2 + 1) * 3 * tn(K_2) = 30`. -/
theorem product_structure_nonvacuity_witness :
    let P := SimpleGraph.pathGraph 4
    let H : SimpleGraph (Fin 2) := ⊤
    let G := (graphPower P 2 ⊠ (⊤ : SimpleGraph (Fin 3))) ⊠ H
    IsPathGraph P ∧
      G ⊑ (graphPower P 2 ⊠ (⊤ : SimpleGraph (Fin 3))) ⊠ H ∧
      trackNumber H = 2 ∧
      trackNumber G ≤ 30 := by
  refine ⟨isPathGraph_pathGraph (by omega), SimpleGraph.IsContained.rfl,
    trackNumber_completeGraph 2, ?_⟩
  have h := trackNumber_le_of_isContained_product_structure
    (isPathGraph_pathGraph (by omega : 1 ≤ 4))
    (h := 2) (r := 3) (H := (⊤ : SimpleGraph (Fin 2))) SimpleGraph.IsContained.rfl
  rw [trackNumber_completeGraph 2] at h
  exact h

/-- Sharpness witness for `HasXCrossing`: the complete bipartite graph `K_{2,2}` (`Fin 2 × Fin 2`
with vertices adjacent iff their first coordinates differ) admits a `2`-track assignment with an
X-crossing when the two tracks are ordered oppositely. -/
theorem hasXCrossing_witness :
    let G : SimpleGraph (Fin 2 × Fin 2) :=
      { Adj := fun a b ↦ a.1 ≠ b.1
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h rfl⟩ }
    ∃ A : TrackAssignment G 2, A.HasXCrossing := by
  let G : SimpleGraph (Fin 2 × Fin 2) :=
    { Adj := fun a b ↦ a.1 ≠ b.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }
  let A : TrackAssignment G 2 :=
    { track := Prod.fst
      valid := fun _ _ h ↦ h
      order := fun i ↦
        @LinearOrder.lift' _ (Fin 2) inferInstance
          (fun x : {v : Fin 2 × Fin 2 // v.1 = i} ↦ x.1.2)
          (fun a b h ↦ Subtype.ext (Prod.ext (a.2.trans b.2.symm) h)) }
  refine ⟨A, TrackAssignment.hasXCrossing_iff.mpr
    ⟨(0 : Fin 2), (1 : Fin 2), ⟨(0, 0), rfl⟩, ⟨(0, 1), rfl⟩,
      ⟨(1, 1), rfl⟩, ⟨(1, 0), rfl⟩, by decide, by decide,
      show (0 : Fin 2) < (1 : Fin 2) by decide,
      show (0 : Fin 2) < (1 : Fin 2) by decide⟩⟩

/-- Non-vacuity witness for `χ(P^2) = 3` (`L374`): the second power of `P_3` has chromatic number
exactly `3`. -/
theorem chromaticNumber_pathGraph_three_sq_witness :
    (graphPower (SimpleGraph.pathGraph 3) 2).chromaticNumber = 3 :=
  chromaticNumber_graphPower_pathGraph_eq (p := 3) (h := 1) (by omega)

end Witnesses

end Papers.arxiv_2608_27096
