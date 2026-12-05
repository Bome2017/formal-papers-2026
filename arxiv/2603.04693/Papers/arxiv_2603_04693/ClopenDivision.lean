module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.ClopenMarkers

import Mathlib.Tactic.Linarith

/-!
# Recursive Axis-Aligned Box Slicing for Regulated Partitions

This module formalizes the orthogonal box-layering data structure and the local finitary
axis-aligned division algorithm of Section 6 of Su Gao and Steve Jackson, *On regulated
partitions* (`arXiv:2603.04693v1`), together with its partition invariance, translation
equivariance, and face-provenance theorem. All results hold under standard Lean axioms.

## Main declarations

- Orthogonal box-layering data and distance helpers:
  `Papers.arxiv_2603_04693.OrthogonalBoxData`,
  `Papers.arxiv_2603_04693.exists_orthogonalBoxData`.
- Local axis-aligned slicing of $H_u = R_u \setminus \bigcup_{j < i} R_v$:
  `Papers.arxiv_2603_04693.inHole`,
  `Papers.arxiv_2603_04693.nearObs`,
  `Papers.arxiv_2603_04693.sliceIntervals`,
  `Papers.arxiv_2603_04693.sliceCoordZero`,
  `Papers.arxiv_2603_04693.divRectLocal`,
  `Papers.arxiv_2603_04693.divRectLocal_mem`,
  `Papers.arxiv_2603_04693.divRectLocal_subset`,
  `Papers.arxiv_2603_04693.divRectLocal_eq_of_mem`,
  `Papers.arxiv_2603_04693.divRectLocal_rectShift`,
  `Papers.arxiv_2603_04693.divRectLocal_face_provenance`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`),
  Section 6: local recursive division of
  $H_z = R_z \setminus \bigcup_{j < i} R_u$ and boundary-face provenance.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)
open Descriptive (intVecSupNorm intVecSupDist supBallFinset)

/-! ### 1. Orthogonal Box Layering Data and Distance Bounds -/

section OrthogonalBoxDataSection

/-- Bundled data of a `K`-layer orthogonal adjusted box system on a $\mathbb{Z}^n$-action,
capturing the geometric conclusions of `exists_orthogonal_box_layers`. -/
structure OrthogonalBoxData (n ℓ K : ℕ) {X : Type*} [AddAction (Fin n → ℤ) X] where
  /-- Layer index and centered adjusted integer box attached to each marker point. -/
  boxAt : X → Option (Fin K × GenIntRect n)
  /-- Every box contains `[-m, m]^n` and lies inside `[-(m+M), m+M]^n`. -/
  bounds : ∀ (x : X) (j : Fin K) (R : GenIntRect n), boxAt x = some (j, R) →
    ∀ c : Fin n, -((adjRadius n ℓ + adjMargin n ℓ : ℕ) : ℤ) ≤ R.lower c ∧
      R.lower c ≤ -(adjRadius n ℓ : ℤ) ∧
      (adjRadius n ℓ : ℤ) ≤ R.upper c ∧
      R.upper c ≤ ((adjRadius n ℓ + adjMargin n ℓ : ℕ) : ℤ)
  /-- Every point lies within $\ell_\infty$-distance `m` of some marker. -/
  cover : ∀ x : X, ∃ g ∈ supBallFinset n (adjRadius n ℓ),
    ∃ j R, boxAt (g +ᵥ x) = some (j, R)
  /-- Distinct markers in the same layer have $\ell_\infty$-distance strictly greater than `8 m`. -/
  sameLayerSep : ∀ (x : X) (g : Fin n → ℤ) (j : Fin K) (R₁ R₂ : GenIntRect n),
    g ≠ 0 → boxAt x = some (j, R₁) → boxAt (g +ᵥ x) = some (j, R₂) →
    8 * adjRadius n ℓ < intVecSupNorm g
  /-- Distinct markers within distance `8 m` lie in distinct layers and have all parallel faces
  separated by at least `ℓ`. -/
  faceSep : ∀ (x : X) (g₁ g₂ : Fin n → ℤ) (j₁ j₂ : Fin K) (R₁ R₂ : GenIntRect n),
    g₁ ≠ g₂ → intVecSupDist g₁ g₂ ≤ 8 * adjRadius n ℓ →
    boxAt (g₁ +ᵥ x) = some (j₁, R₁) → boxAt (g₂ +ᵥ x) = some (j₂, R₂) →
    j₁ ≠ j₂ ∧ ∀ c : Fin n,
      ∀ a ∈ ({(rectShift g₁ R₁).lower c, (rectShift g₁ R₁).upper c + 1} : Set ℤ),
      ∀ b ∈ ({(rectShift g₂ R₂).lower c, (rectShift g₂ R₂).upper c + 1} : Set ℤ),
      (ℓ : ℤ) ≤ |a - b|

/-- Construct `OrthogonalBoxData` directly from `exists_orthogonal_box_layers`. -/
theorem exists_orthogonalBoxData (n ℓ : ℕ)
    {X : Type*} [AddAction (Fin n → ℤ) X] (hfree : IsFreeAddAction n X)
    {ℱ : Set (Set X)} (hℱ : IsShiftClosed n ℱ)
    {S₁ S₂ : Set X} (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ)
    (hS₁_sep : IsActionSeparated n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₁_cov : IsActionCovering n ((adjRadius n ℓ : ℝ) + 1 / 2) S₁)
    (hS₂_sep : IsActionSeparated n ((10 * adjRadius n ℓ : ℝ) + 1) S₂)
    (hS₂_cov : IsActionCovering n ((13 * adjRadius n ℓ : ℝ) + 5 / 2) S₂) :
    ∃ (K : ℕ) (D : OrthogonalBoxData n ℓ K (X := X)),
      (∀ v : Option (Fin K × GenIntRect n), {x : X | D.boxAt x = v} ∈ ℱ) ∧
      (∀ x : X, (D.boxAt x).isSome ↔ x ∈ S₁) := by
  obtain ⟨K, boxAt, hmeas, hsome, hbounds, hcov, hsame, hface⟩ :=
    exists_orthogonal_box_layers n ℓ hfree hℱ hS₁_mem hS₂_mem hS₁_sep hS₁_cov hS₂_sep hS₂_cov
  exact ⟨K, ⟨boxAt, hbounds, hcov, hsame, hface⟩, hmeas, hsome⟩

lemma two_mul_radius_add_margin_le (n ℓ : ℕ) :
    2 * (adjRadius n ℓ + adjMargin n ℓ) ≤ 8 * adjRadius n ℓ := by
  rw [adjRadius_def, adjMargin_def]; omega

lemma four_mul_radius_add_margin_le (n ℓ : ℕ) :
    4 * (adjRadius n ℓ + adjMargin n ℓ) ≤ 8 * adjRadius n ℓ := by
  rw [adjRadius_def, adjMargin_def]; omega

lemma six_mul_radius_add_margin_add_two_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    6 * (adjRadius n ℓ + adjMargin n ℓ) + 2 ≤ 8 * adjRadius n ℓ := by
  rw [adjRadius_def, adjMargin_def]
  have h16 : 1 ≤ 16 ^ n := Nat.one_le_pow n 16 (by decide)
  omega

lemma intVecSupDist_triangle {n : ℕ} (u v w : Fin n → ℤ) :
    intVecSupDist u w ≤ intVecSupDist u v + intVecSupDist v w := by
  rw [Descriptive.intVecSupDist_def, Descriptive.intVecSupDist_def, Descriptive.intVecSupDist_def]
  have heq : u - w = (u - v) + (v - w) := by abel
  rw [heq]
  exact Descriptive.intVecSupNorm_add_le (u - v) (v - w)

lemma natAbs_le_of_bounds {a : ℤ} {B : ℕ} (hlo : -(B : ℤ) ≤ a) (hhi : a ≤ (B : ℤ)) :
    a.natAbs ≤ B := by
  have hZ : (a.natAbs : ℤ) ≤ (B : ℤ) := by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hlo, hhi⟩
  exact_mod_cast hZ

end OrthogonalBoxDataSection

/-! ### 2. Local Axis-Aligned Slicing of $H_u = R_u \setminus \bigcup_{O \in \mathrm{obs}} O$ -/

section LocalSlicing

variable {n : ℕ}

/-- Membership in the punctured box $H(R, \mathrm{obs}) = R \setminus \bigcup_{O \in \mathrm{obs}}
O$. -/
def inHole (R : GenIntRect n) (obs : Finset (GenIntRect n)) (z : Fin n → ℤ) : Prop :=
  z ∈ R.toSet ∧ ∀ O ∈ obs, z ∉ O.toSet

lemma inHole_def (R : GenIntRect n) (obs : Finset (GenIntRect n)) (z : Fin n → ℤ) :
    inHole R obs z = (z ∈ R.toSet ∧ ∀ O ∈ obs, z ∉ O.toSet) := by rfl

@[simp] lemma inHole_iff {R : GenIntRect n} {obs : Finset (GenIntRect n)} {z : Fin n → ℤ} :
    inHole R obs z ↔ z ∈ R.toSet ∧ ∀ O ∈ obs, z ∉ O.toSet := by rfl

/-- Obstacles from `obs` whose integer box intersects `R`. -/
noncomputable def nearObs (R : GenIntRect n) (obs : Finset (GenIntRect n)) :
    Finset (GenIntRect n) :=
  by classical exact obs.filter (fun O ↦
    ∀ c : Fin n, max (R.lower c) (O.lower c) ≤ min (R.upper c) (O.upper c))

lemma nearObs_def (R : GenIntRect n) (obs : Finset (GenIntRect n)) :
    nearObs R obs = (by classical exact obs.filter (fun O ↦
      ∀ c : Fin n, max (R.lower c) (O.lower c) ≤ min (R.upper c) (O.upper c))) := by rfl

lemma mem_nearObs_iff {R O : GenIntRect n} {obs : Finset (GenIntRect n)} :
    O ∈ nearObs R obs ↔ O ∈ obs ∧ (R.toSet ∩ O.toSet).Nonempty := by
  classical
  rw [nearObs_def, Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun c ↦ max (R.lower c) (O.lower c),
    fun c ↦ ⟨le_max_left _ _, (h c).trans (min_le_left _ _)⟩,
    fun c ↦ ⟨le_max_right _ _, (h c).trans (min_le_right _ _)⟩⟩, fun ⟨w, hwR, hwO⟩ c ↦ ?_⟩
  exact max_le (le_min ((hwR c).1.trans (hwR c).2) ((hwR c).1.trans (hwO c).2))
    (le_min ((hwO c).1.trans (hwR c).2) ((hwO c).1.trans (hwO c).2))

/-- Maximal contiguous integer subinterval `[lo, hi] ⊆ [a, b]` around `t` on which `P` holds. -/
private noncomputable def maxInterval (a b t : ℤ) (P : ℤ → Prop) : ℤ × ℤ :=
  by classical exact
    (if h : ((Finset.Icc a t).filter fun s ↦ ¬ P s).Nonempty then
       ((Finset.Icc a t).filter fun s ↦ ¬ P s).max' h + 1 else a,
     if h : ((Finset.Icc t b).filter fun s ↦ ¬ P s).Nonempty then
       ((Finset.Icc t b).filter fun s ↦ ¬ P s).min' h - 1 else b)

private lemma maxInterval_bounds {a b t : ℤ} {P : ℤ → Prop}
    (hat : a ≤ t) (htb : t ≤ b) (hPt : P t) :
    a ≤ (maxInterval a b t P).1 ∧ (maxInterval a b t P).1 ≤ t ∧
      t ≤ (maxInterval a b t P).2 ∧ (maxInterval a b t P).2 ≤ b := by
  classical
  dsimp only [maxInterval]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs with h
  · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1; omega
  · exact le_rfl
  · have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
    have := Finset.mem_Icc.mp hm.1
    have hne : ((Finset.Icc a t).filter fun s ↦ ¬ P s).max' h ≠ t := fun e ↦ hm.2 (e.symm ▸ hPt)
    omega
  · exact hat
  · have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    have := Finset.mem_Icc.mp hm.1
    have hne : ((Finset.Icc t b).filter fun s ↦ ¬ P s).min' h ≠ t := fun e ↦ hm.2 (e.symm ▸ hPt)
    omega
  · exact htb
  · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1; omega
  · exact le_rfl

private lemma maxInterval_holds {a b t : ℤ} {P : ℤ → Prop}
    (hat : a ≤ t) (htb : t ≤ b) (hPt : P t) {s : ℤ}
    (hlo : (maxInterval a b t P).1 ≤ s) (hhi : s ≤ (maxInterval a b t P).2) : P s := by
  classical
  have hb := maxInterval_bounds hat htb hPt
  by_contra hns
  rcases le_or_gt s t with hst | hts
  · have hs : s ∈ (Finset.Icc a t).filter fun u ↦ ¬ P u :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1.trans hlo, hst⟩, hns⟩
    dsimp only [maxInterval] at hlo; split_ifs at hlo with hne
    · have := Finset.le_max' _ s hs; omega
    · exact absurd ⟨s, hs⟩ hne
  · have hs : s ∈ (Finset.Icc t b).filter fun u ↦ ¬ P u :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hts.le, hhi.trans hb.2.2.2⟩, hns⟩
    dsimp only [maxInterval] at hhi; split_ifs at hhi with hne
    · have := Finset.min'_le _ s hs; omega
    · exact absurd ⟨s, hs⟩ hne

private lemma maxInterval_lo_boundary {a b t : ℤ} {P : ℤ → Prop} :
    (maxInterval a b t P).1 = a ∨
      (a ≤ (maxInterval a b t P).1 - 1 ∧ (maxInterval a b t P).1 - 1 ≤ t ∧
        ¬ P ((maxInterval a b t P).1 - 1)) := by
  classical
  dsimp only [maxInterval]; split_ifs with h
  · right; have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
    have := Finset.mem_Icc.mp hm.1
    exact ⟨by omega, by omega, by simpa [add_sub_cancel_right] using hm.2⟩
  · exact Or.inl rfl

private lemma maxInterval_hi_boundary {a b t : ℤ} {P : ℤ → Prop} :
    (maxInterval a b t P).2 = b ∨
      (t ≤ (maxInterval a b t P).2 + 1 ∧ (maxInterval a b t P).2 + 1 ≤ b ∧
        ¬ P ((maxInterval a b t P).2 + 1)) := by
  classical
  dsimp only [maxInterval]; split_ifs with h
  · right; have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    have := Finset.mem_Icc.mp hm.1
    exact ⟨by omega, by omega, by simpa [sub_add_cancel] using hm.2⟩
  · exact Or.inl rfl

private lemma maxInterval_eq_of_local_mem {a b t₁ t₂ : ℤ} {P₁ P₂ : ℤ → Prop}
    (hat₁ : a ≤ t₁) (ht₁b : t₁ ≤ b) (hP₁t₁ : P₁ t₁)
    (heq : ∀ s : ℤ, (maxInterval a b t₁ P₁).1 - 1 ≤ s → s ≤ (maxInterval a b t₁ P₁).2 + 1 →
      a ≤ s → s ≤ b → (P₁ s ↔ P₂ s))
    (hlo : (maxInterval a b t₁ P₁).1 ≤ t₂) (hhi : t₂ ≤ (maxInterval a b t₁ P₁).2) :
    maxInterval a b t₂ P₂ = maxInterval a b t₁ P₁ := by
  classical
  set lo := (maxInterval a b t₁ P₁).1; set hi := (maxInterval a b t₁ P₁).2
  have hb := maxInterval_bounds hat₁ ht₁b hP₁t₁
  refine Prod.ext ?_ ?_
  · change (maxInterval a b t₂ P₂).1 = lo
    dsimp only [maxInterval]; split_ifs with h
    · have hm := Finset.mem_filter.mp (Finset.max'_mem _ h); have hI := Finset.mem_Icc.mp hm.1
      have hmlt : ((Finset.Icc a t₂).filter fun s ↦ ¬ P₂ s).max' h < lo := by
        by_contra hge; push Not at hge
        exact hm.2 ((heq _ (by omega) (by omega) hI.1 (by omega)).mp
          (maxInterval_holds hat₁ ht₁b hP₁t₁ hge (hI.2.trans hhi)))
      rcases maxInterval_lo_boundary (a := a) (b := b) (t := t₁) (P := P₁) with hlo_a | hbd
      · omega
      · have hbad : lo - 1 ∈ (Finset.Icc a t₂).filter fun s ↦ ¬ P₂ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbd.1, by omega⟩, fun hP2 ↦
            hbd.2.2 ((heq (lo - 1) (by omega) (by omega) hbd.1 (by omega)).mpr hP2)⟩
        have := Finset.le_max' _ (lo - 1) hbad; omega
    · rcases maxInterval_lo_boundary (a := a) (b := b) (t := t₁) (P := P₁) with hlo_a | hbd
      · exact hlo_a.symm
      · exact absurd ⟨lo - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbd.1, by omega⟩,
          fun hP2 ↦ hbd.2.2 ((heq _ (by omega) (by omega) hbd.1 (by omega)).mpr hP2)⟩⟩ h
  · change (maxInterval a b t₂ P₂).2 = hi
    dsimp only [maxInterval]; split_ifs with h
    · have hm := Finset.mem_filter.mp (Finset.min'_mem _ h); have hI := Finset.mem_Icc.mp hm.1
      have hmgt : hi < ((Finset.Icc t₂ b).filter fun s ↦ ¬ P₂ s).min' h := by
        by_contra hle; push Not at hle
        exact hm.2 ((heq _ (by omega) (by omega) (by omega) hI.2).mp
          (maxInterval_holds hat₁ ht₁b hP₁t₁ (hlo.trans hI.1) hle))
      rcases maxInterval_hi_boundary (a := a) (b := b) (t := t₁) (P := P₁) with hhi_b | hbd
      · omega
      · have hbad : hi + 1 ∈ (Finset.Icc t₂ b).filter fun s ↦ ¬ P₂ s :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbd.2.1⟩, fun hP2 ↦
            hbd.2.2 ((heq (hi + 1) (by omega) (by omega) (by omega) hbd.2.1).mpr hP2)⟩
        have := Finset.min'_le _ (hi + 1) hbad; omega
    · rcases maxInterval_hi_boundary (a := a) (b := b) (t := t₁) (P := P₁) with hhi_b | hbd
      · exact hhi_b.symm
      · exact absurd ⟨hi + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbd.2.1⟩,
          fun hP2 ↦ hbd.2.2 ((heq _ (by omega) (by omega) (by omega) hbd.2.1).mpr hP2)⟩⟩ h

private lemma maxInterval_shift (a b t d : ℤ) (P : ℤ → Prop) :
    maxInterval (a + d) (b + d) (t + d) (fun s ↦ P (s - d)) =
      ((maxInterval a b t P).1 + d, (maxInterval a b t P).2 + d) := by
  classical
  have hImg : ∀ u v : ℤ, (Finset.Icc (u + d) (v + d)).filter (fun s ↦ ¬ P (s - d)) =
      ((Finset.Icc u v).filter fun s ↦ ¬ P s).image (· + d) := fun u v ↦ by
    ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨⟨h1, h2⟩, hP⟩ ↦ ⟨s - d, ⟨⟨by omega, by omega⟩, hP⟩, by omega⟩,
      fun ⟨x, ⟨⟨h1, h2⟩, hP⟩, hx⟩ ↦
        ⟨⟨by omega, by omega⟩, by rw [← hx, add_sub_cancel_right]; exact hP⟩⟩
  refine Prod.ext ?_ ?_ <;> (dsimp only [maxInterval]; split_ifs with h1 h2 h2)
  · have hmax : ((Finset.Icc (a + d) (t + d)).filter fun s ↦ ¬ P (s - d)).max' h1 =
        ((Finset.Icc a t).filter fun s ↦ ¬ P s).max' h2 + d := le_antisymm
      (Finset.max'_le _ _ _ fun s hs ↦ by
        rw [hImg] at hs; rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
        have := Finset.le_max' _ u hu; omega)
      (Finset.le_max' _ _ (by rw [hImg]; exact Finset.mem_image_of_mem _ (Finset.max'_mem _ h2)))
    rw [hmax]; ring
  · rw [hImg] at h1; exact absurd (Finset.Nonempty.of_image h1) h2
  · exact absurd (by rw [hImg]; exact Finset.Nonempty.image h2 _) h1
  · rfl
  · have hmin : ((Finset.Icc (t + d) (b + d)).filter fun s ↦ ¬ P (s - d)).min' h1 =
        ((Finset.Icc t b).filter fun s ↦ ¬ P s).min' h2 + d := le_antisymm
      (Finset.min'_le _ _ (by rw [hImg]; exact Finset.mem_image_of_mem _ (Finset.min'_mem _ h2)))
      (Finset.le_min' _ _ _ fun s hs ↦ by
        rw [hImg] at hs; rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
        have := Finset.min'_le _ u hu; omega)
    rw [hmin]; ring
  · rw [hImg] at h1; exact absurd (Finset.Nonempty.of_image h1) h2
  · exact absurd (by rw [hImg]; exact Finset.Nonempty.image h2 _) h1
  · rfl

/-- Stage-`k` local slicing intervals `(lo_c, hi_c)` for coordinates `c < k`, built bottom-up from
coordinate `0` ($e_1$, never extended across obstacles) up to coordinate `k - 1`. -/
noncomputable def sliceIntervals (R : GenIntRect n) (obs : Finset (GenIntRect n)) :
    ℕ → (Fin n → ℤ) → (Fin n → ℤ × ℤ)
  | 0, _ => fun i ↦ (R.lower i, R.upper i)
  | k + 1, z =>
    let prev := sliceIntervals R obs k
    if hk : k < n then
      let c : Fin n := ⟨k, hk⟩
      Function.update (prev z) c (maxInterval (R.lower c) (R.upper c) (z c) fun t ↦
        inHole R obs (Function.update z c t) ∧
          ∀ j : Fin n, j.val < k → prev (Function.update z c t) j = prev z j)
    else prev z

private lemma sliceIntervals_succ_lt (R : GenIntRect n) (obs : Finset (GenIntRect n))
    (k : ℕ) (z : Fin n → ℤ) {j : Fin n} (hj : j.val < k) :
    sliceIntervals R obs (k + 1) z j = sliceIntervals R obs k z j := by
  dsimp only [sliceIntervals]; split_ifs with hk
  · exact Function.update_of_ne
      (fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega) _ _
  · rfl

private lemma sliceIntervals_succ_self (R : GenIntRect n) (obs : Finset (GenIntRect n))
    {k : ℕ} (hk : k < n) (z : Fin n → ℤ) :
    sliceIntervals R obs (k + 1) z ⟨k, hk⟩ =
      maxInterval (R.lower ⟨k, hk⟩) (R.upper ⟨k, hk⟩) (z ⟨k, hk⟩) fun t ↦
        inHole R obs (Function.update z ⟨k, hk⟩ t) ∧
          ∀ j : Fin n, j.val < k →
            sliceIntervals R obs k (Function.update z ⟨k, hk⟩ t) j =
              sliceIntervals R obs k z j := by
  dsimp only [sliceIntervals]; split_ifs; exact Function.update_self _ _ _

private lemma sliceIntervals_eq_of_ge (R : GenIntRect n) (obs : Finset (GenIntRect n))
    {m : ℕ} {j : Fin n} (hm : j.val + 1 ≤ m) (z : Fin n → ℤ) :
    sliceIntervals R obs m z j = sliceIntervals R obs (j.val + 1) z j := by
  induction hm with
  | refl => rfl
  | @step m' hm' ih => rw [sliceIntervals_succ_lt R obs m' z (Nat.lt_of_succ_le hm'), ih]

/-- The coordinate-`0` maximal interval of $H(R, \mathrm{obs})$ through `z`. -/
noncomputable def sliceCoordZero (R : GenIntRect n) (obs : Finset (GenIntRect n))
    (hn : 0 < n) (z : Fin n → ℤ) : ℤ × ℤ :=
  maxInterval (R.lower ⟨0, hn⟩) (R.upper ⟨0, hn⟩) (z ⟨0, hn⟩) fun t ↦
    inHole R obs (Function.update z ⟨0, hn⟩ t)

private lemma sliceCoordZero_eq_sliceIntervals (R : GenIntRect n) (obs : Finset (GenIntRect n))
    (hn : 0 < n) (z : Fin n → ℤ) :
    sliceCoordZero R obs hn z = sliceIntervals R obs 1 z ⟨0, hn⟩ := by
  rw [sliceIntervals_succ_self R obs hn z]; dsimp only [sliceCoordZero]; congr 1; ext t; simp

private lemma sliceIntervals_bounds {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    (k : ℕ) {z : Fin n → ℤ} (hz : inHole R obs z) (j : Fin n) (hj : j.val < k) :
    R.lower j ≤ (sliceIntervals R obs k z j).1 ∧ (sliceIntervals R obs k z j).1 ≤ z j ∧
      z j ≤ (sliceIntervals R obs k z j).2 ∧ (sliceIntervals R obs k z j).2 ≤ R.upper j := by
  rw [sliceIntervals_eq_of_ge R obs (by omega : j.val + 1 ≤ k)]
  have hself := sliceIntervals_succ_self R obs j.isLt z
  rw [Fin.eta j j.isLt] at hself; rw [hself]
  exact maxInterval_bounds (hz.1 j).1 (hz.1 j).2
    ⟨by simpa [Function.update_eq_self] using hz, fun _ _ ↦ by simp [Function.update_eq_self]⟩

private lemma sliceIntervals_inHole_and_eq {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    (k : ℕ) :
    ∀ {z w : Fin n → ℤ}, inHole R obs z →
      (∀ j : Fin n, j.val < k →
        (sliceIntervals R obs k z j).1 ≤ w j ∧ w j ≤ (sliceIntervals R obs k z j).2) →
      (∀ j : Fin n, k ≤ j.val → w j = z j) →
      inHole R obs w ∧ ∀ j : Fin n, j.val < k →
        sliceIntervals R obs k w j = sliceIntervals R obs k z j := by
  induction k with
  | zero =>
    intro z w hz _ hge
    exact ⟨(funext fun j ↦ hge j (Nat.zero_le _) : w = z) ▸ hz,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro z w hz hlt hge
    by_cases hk : k < n
    · set c : Fin n := ⟨k, hk⟩
      have hzc := sliceIntervals_succ_self R obs hk z
      have hwc := hlt c (Nat.lt_succ_self k); rw [hzc] at hwc
      have hPt_z : inHole R obs (Function.update z c (z c)) ∧ ∀ j : Fin n, j.val < k →
          sliceIntervals R obs k (Function.update z c (z c)) j = sliceIntervals R obs k z j :=
        ⟨by simpa [Function.update_eq_self] using hz, fun _ _ ↦ by simp [Function.update_eq_self]⟩
      have hz' := maxInterval_holds (hz.1 c).1 (hz.1 c).2 hPt_z hwc.1 hwc.2
      have hw_z' := ih hz'.1 (w := w)
        (fun j hj ↦ by
          rw [hz'.2 j hj, ← sliceIntervals_succ_lt R obs k z hj]; exact hlt j (by omega))
        (fun j hj ↦ by
          rcases eq_or_lt_of_le hj with heq | hgt
          · have : j = c := Fin.ext heq.symm; subst this; simp [c]
          · have hne : j ≠ c := fun h ↦ by
              have := congr_arg Fin.val h; dsimp [c] at this; omega
            rw [Function.update_of_ne hne]
            exact hge j (by omega))
      have hprev : ∀ j : Fin n, j.val < k →
          sliceIntervals R obs k w j = sliceIntervals R obs k z j :=
        fun j hj ↦ (hw_z'.2 j hj).trans (hz'.2 j hj)
      refine ⟨hw_z'.1, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
      · rw [sliceIntervals_succ_lt R obs k w hjk, sliceIntervals_succ_lt R obs k z hjk]
        exact hprev j hjk
      · have hjc : j = c := Fin.ext hjk; subst hjc
        rw [sliceIntervals_succ_self R obs hk w, hzc]
        refine maxInterval_eq_of_local_mem (hz.1 c).1 (hz.1 c).2 hPt_z (fun s _ _ _ _ ↦ ?_)
          hwc.1 hwc.2
        have hstep_ge : ∀ (a b : Fin n → ℤ), (∀ i : Fin n, k + 1 ≤ i.val → a i = b i) →
            ∀ i : Fin n, k ≤ i.val → Function.update a c s i = Function.update b c s i :=
          fun a b hab i hi ↦ by
            rcases eq_or_lt_of_le hi with heq | hgt
            · have : i = c := Fin.ext heq.symm; subst this; simp [c]
            · have hne : i ≠ c := fun h ↦ by have := congr_arg Fin.val h; dsimp [c] at this; omega
              rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hab i (by omega)
        refine ⟨fun ⟨hsz, hsp⟩ ↦ ?_, fun ⟨hsw, hsp⟩ ↦ ?_⟩
        · have hws := ih hsz (w := Function.update w c s)
            (fun i hi ↦ by
              have hne : i ≠ c := fun h ↦ by have := congr_arg Fin.val h; dsimp [c] at this; omega
              rw [Function.update_of_ne hne, hsp i hi, ← sliceIntervals_succ_lt R obs k z hi]
              exact hlt i (by omega)) (hstep_ge w z hge)
          exact ⟨hws.1, fun i hi ↦ (hws.2 i hi).trans ((hsp i hi).trans (hprev i hi).symm)⟩
        · have hzs := ih hsw (w := Function.update z c s)
            (fun i hi ↦ by
              have hne : i ≠ c := fun h ↦ by have := congr_arg Fin.val h; dsimp [c] at this; omega
              rw [Function.update_of_ne hne, hsp i hi, hprev i hi]
              have hb := sliceIntervals_bounds k hz i hi; exact ⟨hb.2.1, hb.2.2.1⟩)
            (hstep_ge z w fun i hi ↦ (hge i hi).symm)
          exact ⟨hzs.1, fun i hi ↦ (hzs.2 i hi).trans ((hsp i hi).trans (hprev i hi))⟩
    · have hstep : ∀ u, sliceIntervals R obs (k + 1) u = sliceIntervals R obs k u := fun u ↦ by
        dsimp only [sliceIntervals]; split_ifs; rfl
      simp only [hstep] at hlt ⊢
      have hres := ih hz (fun j hj ↦ hlt j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ by omega)
      exact ⟨hres.1, fun j _ ↦ hres.2 j (by omega)⟩

/-- Local axis-aligned rectangle of the Section 6 recursive slicing containing `z ∈ H(R, obs)`. -/
noncomputable def divRectLocal (R : GenIntRect n) (obs : Finset (GenIntRect n))
    (z : Fin n → ℤ) : GenIntRect n :=
  by classical exact
    if hz : inHole R obs z then
      ⟨fun i ↦ (sliceIntervals R obs n z i).1, fun i ↦ (sliceIntervals R obs n z i).2,
       fun i ↦ (sliceIntervals_bounds n hz i i.isLt).2.1.trans
         (sliceIntervals_bounds n hz i i.isLt).2.2.1⟩
    else R

lemma divRectLocal_lower {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z : Fin n → ℤ} (hz : inHole R obs z) (i : Fin n) :
    (divRectLocal R obs z).lower i = (sliceIntervals R obs n z i).1 := by
  classical dsimp only [divRectLocal]; split_ifs; rfl

lemma divRectLocal_upper {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z : Fin n → ℤ} (hz : inHole R obs z) (i : Fin n) :
    (divRectLocal R obs z).upper i = (sliceIntervals R obs n z i).2 := by
  classical dsimp only [divRectLocal]; split_ifs; rfl

/-- Every point `z ∈ H(R, obs)` lies in its own local slice rectangle `divRectLocal R obs z`. -/
theorem divRectLocal_mem {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z : Fin n → ℤ} (hz : inHole R obs z) : z ∈ (divRectLocal R obs z).toSet := fun i ↦ by
  rw [divRectLocal_lower hz, divRectLocal_upper hz]
  have hb := sliceIntervals_bounds n hz i i.isLt; exact ⟨hb.2.1, hb.2.2.1⟩

/-- Every local slice rectangle `divRectLocal R obs z` lies inside `R` and is disjoint from every
obstacle `O ∈ obs`. -/
theorem divRectLocal_subset {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z : Fin n → ℤ} (hz : inHole R obs z) :
    (divRectLocal R obs z).toSet ⊆ R.toSet ∧
      ∀ O ∈ obs, Disjoint (divRectLocal R obs z).toSet O.toSet := by
  have hin : ∀ w ∈ (divRectLocal R obs z).toSet, inHole R obs w := fun w hw ↦
    (sliceIntervals_inHole_and_eq n hz
      (fun j _ ↦ by rw [← divRectLocal_lower hz, ← divRectLocal_upper hz]; exact hw j)
      (fun j hj ↦ absurd j.isLt (not_lt.mpr hj))).1
  exact ⟨fun w hw ↦ (hin w hw).1, fun O hO ↦ Set.disjoint_left.mpr fun w hw ↦ (hin w hw).2 O hO⟩

/-- Partition invariance: any point `w` in `divRectLocal R obs z` yields the same local
rectangle. -/
theorem divRectLocal_eq_of_mem {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z w : Fin n → ℤ} (hz : inHole R obs z) (hw : w ∈ (divRectLocal R obs z).toSet) :
    divRectLocal R obs w = divRectLocal R obs z := by
  have hres := sliceIntervals_inHole_and_eq n hz
    (fun j _ ↦ by rw [← divRectLocal_lower hz, ← divRectLocal_upper hz]; exact hw j)
    (fun j hj ↦ absurd j.isLt (not_lt.mpr hj))
  ext i
  · rw [divRectLocal_lower hres.1, divRectLocal_lower hz, hres.2 i i.isLt]
  · rw [divRectLocal_upper hres.1, divRectLocal_upper hz, hres.2 i i.isLt]

lemma inHole_rectShift_iff {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {g z : Fin n → ℤ} :
    inHole (rectShift g R) (obs.image (rectShift g)) (z + g) ↔ inHole R obs z := by
  classical
  simp only [inHole_iff, mem_rectShift_toSet_iff, add_sub_cancel_right]
  refine and_congr_right fun _ ↦ ⟨fun h O hO hzO ↦ h _ (Finset.mem_image_of_mem _ hO)
    (by simpa [mem_rectShift_toSet_iff] using hzO), fun h O' hO' hzO' ↦ ?_⟩
  rcases Finset.mem_image.mp hO' with ⟨O, hO, rfl⟩
  exact h O hO (by simpa [mem_rectShift_toSet_iff] using hzO')

private lemma sliceIntervals_rectShift (R : GenIntRect n) (obs : Finset (GenIntRect n))
    (g : Fin n → ℤ) (k : ℕ) :
    ∀ (z : Fin n → ℤ) (j : Fin n), j.val < k →
      sliceIntervals (rectShift g R) (obs.image (rectShift g)) k (z + g) j =
        ((sliceIntervals R obs k z j).1 + g j, (sliceIntervals R obs k z j).2 + g j) := by
  induction k with
  | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    intro z j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk
    · rw [sliceIntervals_succ_lt _ _ k _ hjk, sliceIntervals_succ_lt _ _ k _ hjk]; exact ih z j hjk
    · have hk : k < n := hjk ▸ j.isLt; have hjc : j = ⟨k, hk⟩ := Fin.ext hjk; subst hjc
      rw [sliceIntervals_succ_self _ _ hk (z + g), sliceIntervals_succ_self _ _ hk z,
        rectShift_lower, rectShift_upper, Pi.add_apply]
      have hpred : (fun s : ℤ ↦
          inHole (rectShift g R) (obs.image (rectShift g)) (Function.update (z + g) ⟨k, hk⟩ s) ∧
            ∀ i : Fin n, i.val < k →
              sliceIntervals (rectShift g R) (obs.image (rectShift g)) k
                (Function.update (z + g) ⟨k, hk⟩ s) i =
                sliceIntervals (rectShift g R) (obs.image (rectShift g)) k (z + g) i) =
          (fun s : ℤ ↦ inHole R obs (Function.update z ⟨k, hk⟩ (s - g ⟨k, hk⟩)) ∧
            ∀ i : Fin n, i.val < k →
              sliceIntervals R obs k (Function.update z ⟨k, hk⟩ (s - g ⟨k, hk⟩)) i =
                sliceIntervals R obs k z i) := by
        ext s
        have hupd : Function.update (z + g) ⟨k, hk⟩ s =
            Function.update z ⟨k, hk⟩ (s - g ⟨k, hk⟩) + g := funext fun i ↦ by
          by_cases hic : i = ⟨k, hk⟩
          · subst hic; simp
          · simp [Function.update_of_ne hic]
        rw [hupd, inHole_rectShift_iff]
        refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
        rw [ih _ i hi, ih z i hi, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext (by omega) (by omega), fun h ↦ by rw [h]; exact ⟨rfl, rfl⟩⟩
      rw [hpred]
      exact maxInterval_shift (R.lower ⟨k, hk⟩) (R.upper ⟨k, hk⟩) (z ⟨k, hk⟩) (g ⟨k, hk⟩)
        (fun t ↦ inHole R obs (Function.update z ⟨k, hk⟩ t) ∧
          ∀ i : Fin n, i.val < k →
            sliceIntervals R obs k (Function.update z ⟨k, hk⟩ t) i = sliceIntervals R obs k z i)

/-- Translation equivariance of `divRectLocal`. -/
theorem divRectLocal_rectShift {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {g z : Fin n → ℤ} (hz : inHole R obs z) :
    divRectLocal (rectShift g R) (obs.image (rectShift g)) (z + g) =
      rectShift g (divRectLocal R obs z) := by
  have hzg := inHole_rectShift_iff (g := g).mpr hz
  ext i
  · rw [divRectLocal_lower hzg, rectShift_lower, divRectLocal_lower hz,
      sliceIntervals_rectShift R obs g n z i i.isLt]
  · rw [divRectLocal_upper hzg, rectShift_upper, divRectLocal_upper hz,
      sliceIntervals_rectShift R obs g n z i i.isLt]

private lemma sliceIntervals_eq_of_tail_obs_equiv {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    (k : ℕ) {z₁ z₂ : Fin n → ℤ}
    (hR1 : ∀ j : Fin n, k ≤ j.val → R.lower j ≤ z₁ j ∧ z₁ j ≤ R.upper j)
    (hR2 : ∀ j : Fin n, k ≤ j.val → R.lower j ≤ z₂ j ∧ z₂ j ≤ R.upper j)
    (hobs : ∀ O ∈ obs, (∀ j : Fin n, k ≤ j.val → O.lower j ≤ z₁ j ∧ z₁ j ≤ O.upper j) ↔
      (∀ j : Fin n, k ≤ j.val → O.lower j ≤ z₂ j ∧ z₂ j ≤ O.upper j)) :
    ∀ (m : ℕ), m ≤ k → ∀ (u₁ u₂ : Fin n → ℤ),
      (∀ j : Fin n, j.val < k → u₁ j = u₂ j) →
      (∀ j : Fin n, k ≤ j.val → u₁ j = z₁ j ∧ u₂ j = z₂ j) →
      (inHole R obs u₁ ↔ inHole R obs u₂) ∧
        ∀ j : Fin n, j.val < m → sliceIntervals R obs m u₁ j = sliceIntervals R obs m u₂ j := by
  have hIn : ∀ u₁ u₂ : Fin n → ℤ, (∀ j : Fin n, j.val < k → u₁ j = u₂ j) →
      (∀ j : Fin n, k ≤ j.val → u₁ j = z₁ j ∧ u₂ j = z₂ j) →
      (inHole R obs u₁ ↔ inHole R obs u₂) := fun u₁ u₂ hlt hge ↦ by
    simp only [inHole_iff, GenIntRect.mem_toSet]
    refine and_congr (forall_congr' fun j ↦ ?_)
      (forall_congr' fun O ↦ forall_congr' fun hO ↦ not_congr ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩)
    · by_cases hj : j.val < k
      · rw [hlt j hj]
      · have hjk := not_lt.mp hj; rw [(hge j hjk).1, (hge j hjk).2]
        exact ⟨fun _ ↦ hR2 j hjk, fun _ ↦ hR1 j hjk⟩
    · by_cases hj : j.val < k
      · rw [← hlt j hj]; exact h j
      · have hjk := not_lt.mp hj; rw [(hge j hjk).2]
        exact (hobs O hO).mp (fun i hi ↦ (hge i hi).1 ▸ h i) j hjk
    · by_cases hj : j.val < k
      · rw [hlt j hj]; exact h j
      · have hjk := not_lt.mp hj; rw [(hge j hjk).1]
        exact (hobs O hO).mpr (fun i hi ↦ (hge i hi).2 ▸ h i) j hjk
  intro m hm; induction m with
  | zero => intro u₁ u₂ hlt hge; exact ⟨hIn u₁ u₂ hlt hge, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro u₁ u₂ hlt hge; have hmk : m < k := Nat.lt_of_succ_le hm
    refine ⟨hIn u₁ u₂ hlt hge, fun j hj ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | hjm
    · rw [sliceIntervals_succ_lt _ _ m _ hjm, sliceIntervals_succ_lt _ _ m _ hjm]
      exact (ih (Nat.le_of_lt hmk) u₁ u₂ hlt hge).2 j hjm
    · have hmn : m < n := hjm ▸ j.isLt; have hjc : j = ⟨m, hmn⟩ := Fin.ext hjm; subst hjc
      rw [sliceIntervals_succ_self _ _ hmn u₁, sliceIntervals_succ_self _ _ hmn u₂,
        hlt ⟨m, hmn⟩ hmk]
      congr 1; funext t; apply propext
      have hprev := ih (Nat.le_of_lt hmk) u₁ u₂ hlt hge
      have hprev_t := ih (Nat.le_of_lt hmk) (Function.update u₁ ⟨m, hmn⟩ t)
        (Function.update u₂ ⟨m, hmn⟩ t)
        (fun i hi ↦ by
          by_cases him : i = ⟨m, hmn⟩
          · subst him; simp
          · simp [Function.update_of_ne him, hlt i hi])
        (fun i hi ↦ by
          have him : i ≠ ⟨m, hmn⟩ := fun e ↦ by have := congr_arg Fin.val e; dsimp at this; omega
          rw [Function.update_of_ne him, Function.update_of_ne him]; exact hge i hi)
      exact and_congr hprev_t.1 (forall_congr' fun i ↦ forall_congr' fun hi ↦ by
        rw [hprev_t.2 i hi, hprev.2 i hi])

private lemma sliceIntervals_one_eq_of_local_obs_equiv {R : GenIntRect n}
    {obs : Finset (GenIntRect n)} (h0 : 0 < n) {z₁ z₂ : Fin n → ℤ}
    (hz₁ : inHole R obs z₁) (h0eq : z₁ ⟨0, h0⟩ = z₂ ⟨0, h0⟩)
    (hR2 : ∀ j : Fin n, 1 ≤ j.val → R.lower j ≤ z₂ j ∧ z₂ j ≤ R.upper j)
    (hobs : ∀ O ∈ obs, O.lower ⟨0, h0⟩ ≤ (sliceIntervals R obs 1 z₁ ⟨0, h0⟩).2 + 1 →
      (sliceIntervals R obs 1 z₁ ⟨0, h0⟩).1 - 1 ≤ O.upper ⟨0, h0⟩ →
      ((∀ j : Fin n, 1 ≤ j.val → O.lower j ≤ z₁ j ∧ z₁ j ≤ O.upper j) ↔
        (∀ j : Fin n, 1 ≤ j.val → O.lower j ≤ z₂ j ∧ z₂ j ≤ O.upper j))) :
    inHole R obs z₂ ∧
      sliceIntervals R obs 1 z₂ ⟨0, h0⟩ = sliceIntervals R obs 1 z₁ ⟨0, h0⟩ := by
  set c0 : Fin n := ⟨0, h0⟩
  have hb0 := sliceIntervals_bounds 1 hz₁ c0 (by simp [c0])
  have hIn_t : ∀ t : ℤ, (sliceIntervals R obs 1 z₁ c0).1 - 1 ≤ t →
      t ≤ (sliceIntervals R obs 1 z₁ c0).2 + 1 → R.lower c0 ≤ t → t ≤ R.upper c0 →
      (inHole R obs (Function.update z₁ c0 t) ↔ inHole R obs (Function.update z₂ c0 t)) := by
    intro t htlo hthi _ _
    simp only [inHole_iff, GenIntRect.mem_toSet]
    refine and_congr (forall_congr' fun j ↦ ?_)
      (forall_congr' fun O ↦ forall_congr' fun hO ↦ not_congr ?_)
    · by_cases hj : j = c0
      · subst hj; simp
      · simp only [Function.update_of_ne hj]
        exact ⟨fun _ ↦ hR2 j (by have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); omega),
          fun _ ↦ hz₁.1 j⟩
    · by_cases hOt : O.lower c0 ≤ t ∧ t ≤ O.upper c0
      · have hOeq := hobs O hO (hOt.1.trans hthi) (htlo.trans hOt.2)
        refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩ <;>
          (by_cases hj : j = c0; · subst hj; simpa using hOt)
        · rw [Function.update_of_ne hj]
          exact hOeq.mp (fun i hi ↦ by
            have hic : i ≠ c0 := fun e ↦ by have := congr_arg Fin.val e; dsimp [c0] at this; omega
            simpa [Function.update_of_ne hic] using h i) j
            (by have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); omega)
        · rw [Function.update_of_ne hj]
          exact hOeq.mpr (fun i hi ↦ by
            have hic : i ≠ c0 := fun e ↦ by have := congr_arg Fin.val e; dsimp [c0] at this; omega
            simpa [Function.update_of_ne hic] using h i) j
            (by have : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); omega)
      · exact ⟨fun h ↦ absurd (by simpa using h c0) hOt, fun h ↦ absurd (by simpa using h c0) hOt⟩
  have hz₂ : inHole R obs z₂ := by
    have h1 := hIn_t (z₁ c0) (by omega) (by omega) (hz₁.1 c0).1 (hz₁.1 c0).2
    rw [Function.update_eq_self, h0eq, Function.update_eq_self] at h1; exact h1.mp hz₁
  refine ⟨hz₂, ?_⟩
  rw [← sliceCoordZero_eq_sliceIntervals] at hb0 ⊢
  rw [← sliceCoordZero_eq_sliceIntervals]
  dsimp only [sliceCoordZero] at hb0 ⊢
  refine maxInterval_eq_of_local_mem (hz₁.1 c0).1 (hz₁.1 c0).2
    (by simpa [Function.update_eq_self] using hz₁) (fun s h1 h2 h3 h4 ↦ hIn_t s
      (by rwa [← sliceCoordZero_eq_sliceIntervals])
      (by rwa [← sliceCoordZero_eq_sliceIntervals]) h3 h4)
    (by rw [← h0eq]; exact hb0.2.1) (by rw [← h0eq]; exact hb0.2.2.1)

/-- Face provenance for `divRectLocal`: every coordinate boundary of `divRectLocal R obs z`
either lies on the corresponding face of `R`, or comes from a face of some obstacle `O ∈ obs`
that contains `z` in all coordinates strictly above `c`, directly touches `z` for `c = 0`, and
intersects the closed real `0`-interval of `divRectLocal R obs z` for `c = 1`. -/
theorem divRectLocal_face_provenance {R : GenIntRect n} {obs : Finset (GenIntRect n)}
    {z : Fin n → ℤ} (hz : inHole R obs z) (c : Fin n) (b : Bool) :
    (let Q := divRectLocal R obs z
     let lvl : ℤ := if b then Q.upper c + 1 else Q.lower c
     let rLvl : ℤ := if b then R.upper c + 1 else R.lower c
     lvl = rLvl ∨
       ∃ O ∈ obs,
         (lvl = O.lower c ∨ lvl = O.upper c + 1) ∧
         (∀ d : Fin n, c < d → O.lower d ≤ z d ∧ z d ≤ O.upper d) ∧
         (c.val = 0 → lvl = if b then O.lower c else O.upper c + 1) ∧
         (c.val = 1 → ∀ h0 : 0 < n,
           O.lower ⟨0, h0⟩ ≤ Q.upper ⟨0, h0⟩ + 1 ∧ Q.lower ⟨0, h0⟩ - 1 ≤ O.upper ⟨0, h0⟩)) := by
  dsimp only; set Q := divRectLocal R obs z
  let P : ℤ → Prop := fun t ↦ inHole R obs (Function.update z c t) ∧ ∀ j : Fin n, j.val < c.val →
    sliceIntervals R obs c.val (Function.update z c t) j = sliceIntervals R obs c.val z j
  have hQ_lo : Q.lower c = (sliceIntervals R obs (c.val + 1) z c).1 := by
    rw [divRectLocal_lower hz, sliceIntervals_eq_of_ge R obs c.isLt]
  have hQ_hi : Q.upper c = (sliceIntervals R obs (c.val + 1) z c).2 := by
    rw [divRectLocal_upper hz, sliceIntervals_eq_of_ge R obs c.isLt]
  have hself :
      sliceIntervals R obs (c.val + 1) z c = maxInterval (R.lower c) (R.upper c) (z c) P := by
    simpa [Fin.eta, P] using sliceIntervals_succ_self R obs c.isLt z
  have hPt_z : P (z c) :=
    ⟨by simpa [Function.update_eq_self] using hz, fun _ _ ↦ by simp [Function.update_eq_self]⟩
  have hb_c := sliceIntervals_bounds (c.val + 1) hz c (Nat.lt_succ_self _)
  have hExtract : ∀ (t_in t_out lvl : ℤ), R.lower c ≤ t_in → t_in ≤ R.upper c →
      R.lower c ≤ t_out → t_out ≤ R.upper c →
      ((t_in = lvl ∧ t_out = lvl - 1) ∨ (t_in = lvl - 1 ∧ t_out = lvl)) → P t_in → ¬ P t_out →
      ∃ O ∈ obs, (lvl = O.lower c ∨ lvl = O.upper c + 1) ∧
        (∀ d : Fin n, c < d → O.lower d ≤ z d ∧ z d ≤ O.upper d) ∧
        (c.val = 0 → (t_out = lvl - 1 → lvl = O.upper c + 1) ∧ (t_out = lvl → lvl = O.lower c)) ∧
        (c.val = 1 → ∀ h0 : 0 < n,
          O.lower ⟨0, h0⟩ ≤ Q.upper ⟨0, h0⟩ + 1 ∧ Q.lower ⟨0, h0⟩ - 1 ≤ O.upper ⟨0, h0⟩) := by
    intro t_in t_out lvl hin1 hin2 hout1 hout2 hadj hgood hbad
    set z1 := Function.update z c t_in; set z2 := Function.update z c t_out
    have hR : ∀ (u : ℤ), R.lower c ≤ u → u ≤ R.upper c →
        ∀ j : Fin n, c.val ≤ j.val → R.lower j ≤ Function.update z c u j ∧
          Function.update z c u j ≤ R.upper j := fun u hu1 hu2 j _ ↦ by
      by_cases hj : j = c
      · subst hj; simpa using ⟨hu1, hu2⟩
      · simpa [Function.update_of_ne hj] using hz.1 j
    have hDiff : ∀ O : GenIntRect n,
        ¬ ((∀ j : Fin n, c.val ≤ j.val → O.lower j ≤ z1 j ∧ z1 j ≤ O.upper j) ↔
           (∀ j : Fin n, c.val ≤ j.val → O.lower j ≤ z2 j ∧ z2 j ≤ O.upper j)) →
        (lvl = O.lower c ∨ lvl = O.upper c + 1) ∧
          ∀ d : Fin n, c < d → O.lower d ≤ z d ∧ z d ≤ O.upper d := fun O hne ↦ by
      have hgt : ∀ d : Fin n, c < d → O.lower d ≤ z d ∧ z d ≤ O.upper d := fun d hd ↦ by
        by_contra hnd; apply hne
        exact ⟨fun h ↦ absurd
            (by simpa [z1, Function.update_of_ne (ne_of_gt hd)] using h d hd.le) hnd,
          fun h ↦ absurd
            (by simpa [z2, Function.update_of_ne (ne_of_gt hd)] using h d hd.le) hnd⟩
      refine ⟨?_, hgt⟩
      have hc_ne : ¬ ((O.lower c ≤ t_in ∧ t_in ≤ O.upper c) ↔
          (O.lower c ≤ t_out ∧ t_out ≤ O.upper c)) := fun hiff ↦ hne <|
        forall_congr' fun j ↦ forall_congr' fun _ ↦ by
          by_cases hjc : j = c
          · subst hjc; simpa [z1, z2] using hiff
          · simp [z1, z2, Function.update_of_ne hjc]
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    by_cases hc0 : c.val = 0
    · have hnotIn : ¬ inHole R obs z2 := fun h2 ↦ hbad ⟨h2, fun _ hj ↦ absurd hj (by omega)⟩
      rw [inHole_iff] at hnotIn; push Not at hnotIn
      obtain ⟨O, hO, hz2O⟩ := hnotIn fun j ↦ hR t_out hout1 hout2 j (by omega)
      have hgt : ∀ d : Fin n, c < d → O.lower d ≤ z d ∧ z d ≤ O.upper d := fun d hd ↦ by
        simpa [z2, Function.update_of_ne (ne_of_gt hd)] using hz2O d
      have ht_out_in : O.lower c ≤ t_out ∧ t_out ≤ O.upper c := by simpa [z2] using hz2O c
      have ht_in_out : ¬ (O.lower c ≤ t_in ∧ t_in ≤ O.upper c) := fun hinc ↦
        hgood.1.2 O hO fun j ↦ by
          by_cases hj : j = c
          · subst hj; simpa [z1] using hinc
          · simpa [z1, Function.update_of_ne hj] using
              (by simpa [z2, Function.update_of_ne hj] using hz2O j)
      refine ⟨O, hO, ?_, hgt, fun _ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun hc1 ↦ absurd hc1 (by omega)⟩
      · rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · rcases hadj with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega
      · rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · by_cases hc1 : c.val = 1
      · have h0 : 0 < n := by have := c.isLt; omega
        have hlo0 : Q.lower ⟨0, h0⟩ = (sliceIntervals R obs 1 z1 ⟨0, h0⟩).1 := by
          rw [divRectLocal_lower hz, sliceIntervals_eq_of_ge R obs (show 0 + 1 ≤ n by omega)]
          have h1 := hgood.2 ⟨0, h0⟩ (by simp [hc1]); rw [hc1] at h1
          exact congr_arg Prod.fst h1.symm
        have hhi0 : Q.upper ⟨0, h0⟩ = (sliceIntervals R obs 1 z1 ⟨0, h0⟩).2 := by
          rw [divRectLocal_upper hz, sliceIntervals_eq_of_ge R obs (show 0 + 1 ≤ n by omega)]
          have h1 := hgood.2 ⟨0, h0⟩ (by simp [hc1]); rw [hc1] at h1
          exact congr_arg Prod.snd h1.symm
        by_contra hno
        have hne0c : (⟨0, h0⟩ : Fin n) ≠ c := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        have hres := sliceIntervals_one_eq_of_local_obs_equiv (R := R) (obs := obs) h0 hgood.1
          (by simp [Function.update_of_ne hne0c])
          (fun j hj ↦ hR t_out hout1 hout2 j (by omega))
          (fun O hO h1 h2 ↦ by
            by_contra hne
            have hfc := hDiff O (fun hiff ↦ hne (by simpa [hc1] using hiff))
            rw [← hhi0] at h1; rw [← hlo0] at h2
            exact hno ⟨O, hO, hfc.1, hfc.2, fun h ↦ absurd h hc0, fun _ _ ↦ ⟨h1, h2⟩⟩)
        apply hbad; refine ⟨hres.1, fun j hj ↦ ?_⟩
        have hj0 : j = ⟨0, h0⟩ := Fin.ext (by dsimp; omega)
        subst hj0
        have h2 := hgood.2 ⟨0, h0⟩ (by simp [hc1])
        rw [hc1] at h2 ⊢
        exact hres.2.trans h2
      · by_contra hno
        have hres := sliceIntervals_eq_of_tail_obs_equiv (R := R) (obs := obs) c.val
          (hR t_in hin1 hin2) (hR t_out hout1 hout2)
          (fun O hO ↦ by
            by_contra hne; have hfc := hDiff O hne
            exact hno ⟨O, hO, hfc.1, hfc.2, fun h ↦ absurd h hc0, fun h ↦ absurd h hc1⟩)
          c.val le_rfl z1 z2
          (fun j hj ↦ by simp [z1, z2, Function.update_of_ne (fun h ↦ by subst h; omega : j ≠ c)])
          (fun _ _ ↦ ⟨rfl, rfl⟩)
        exact hbad ⟨hres.1.mp hgood.1, fun j hj ↦ (hres.2 j hj).symm.trans (hgood.2 j hj)⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbd := maxInterval_lo_boundary (a := R.lower c) (b := R.upper c) (t := z c) (P := P)
    rw [← hself, ← hQ_lo] at hbd
    rcases hbd with hloR | ⟨hlo1, hlo2, hlo_bad⟩
    · exact Or.inl hloR
    · right
      have hgood := maxInterval_holds (hz.1 c).1 (hz.1 c).2 hPt_z (s := Q.lower c)
        (by rw [← hself, ← hQ_lo]) (by rw [← hself, ← hQ_hi]; exact Q.le c)
      obtain ⟨O, hO, hface, hgt, hc0, hc1⟩ := hExtract (Q.lower c) (Q.lower c - 1) (Q.lower c)
        (by rw [hQ_lo]; exact hb_c.1) (by rw [hQ_lo]; exact hb_c.2.1.trans (hz.1 c).2)
        hlo1 (hlo2.trans (hz.1 c).2) (Or.inl ⟨rfl, rfl⟩) hgood hlo_bad
      exact ⟨O, hO, hface, hgt, fun h ↦ (hc0 h).1 rfl, hc1⟩
  · simp only [↓reduceIte]
    have hbd := maxInterval_hi_boundary (a := R.lower c) (b := R.upper c) (t := z c) (P := P)
    rw [← hself, ← hQ_hi] at hbd
    rcases hbd with hhiR | ⟨hhi1, hhi2, hhi_bad⟩
    · exact Or.inl (by omega)
    · right
      have hgood := maxInterval_holds (hz.1 c).1 (hz.1 c).2 hPt_z (s := Q.upper c)
        (by rw [← hself, ← hQ_lo]; exact Q.le c) (by rw [← hself, ← hQ_hi])
      obtain ⟨O, hO, hface, hgt, hc0, hc1⟩ := hExtract (Q.upper c) (Q.upper c + 1) (Q.upper c + 1)
        (by rw [hQ_hi]; exact (hz.1 c).1.trans hb_c.2.2.1) (by rw [hQ_hi]; exact hb_c.2.2.2)
        ((hz.1 c).1.trans hhi1) hhi2 (Or.inr ⟨by omega, rfl⟩) hgood hhi_bad
      exact ⟨O, hO, hface, hgt, fun h ↦ (hc0 h).2 rfl, hc1⟩

end LocalSlicing

end Papers.arxiv_2603_04693
