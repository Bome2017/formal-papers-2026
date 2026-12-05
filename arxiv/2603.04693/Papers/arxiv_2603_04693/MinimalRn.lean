module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.SeparativeMatrix

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Minimal Regulated Partitions of $\mathbb{R}^n$ and $\mathbb{Z}^n$

This module formalizes Section 4 and the Section 6 $\mathbb{Z}^n$ existence
lemma of Su Gao and Steve Jackson, *On regulated partitions* (`arXiv:2603.04693v1`), together with
a counterexample and sharp repair for the upper-bound clause of Lemma
`\label{lem:minimalregulated}`.

## Main declarations

- Box translation, scaling, and coordinate-extension helpers:
  `Papers.arxiv_2603_04693.shiftBox`, `Papers.arxiv_2603_04693.shiftPartition`,
  `Papers.arxiv_2603_04693.scaleBox`, `Papers.arxiv_2603_04693.scalePartition`,
  `Papers.arxiv_2603_04693.snocBox`, `Papers.arxiv_2603_04693.shiftIntRect`.
- Regulation-number bounds and formalization note:
  `Papers.arxiv_2603_04693.not_minimalregulated_upper_literal`,
  `Papers.arxiv_2603_04693.isGammaRegulated_two_pow`,
  `Papers.arxiv_2603_04693.exists_partitionNum_ge_add_one`,
  `Papers.arxiv_2603_04693.minimalregulated_lower`.
- Local characterization of minimality:
  `Papers.arxiv_2603_04693.partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated`,
  `Papers.arxiv_2603_04693.isMinimalRegulated_iff_forall_partitionNum_eq`.
- Existence of orthogonal minimal regulated partitions of $\mathbb{R}^n$:
  `Papers.arxiv_2603_04693.HasEvenCoords`,
  `Papers.arxiv_2603_04693.evenCoordMinimalPartition`,
  `Papers.arxiv_2603_04693.hasEvenCoords_evenCoordMinimalPartition`,
  `Papers.arxiv_2603_04693.isMinimalRegulated_evenCoordMinimalPartition`,
  `Papers.arxiv_2603_04693.isOrthogonalRegulated_shift_one_of_hasEvenCoords`,
  `Papers.arxiv_2603_04693.exists_orthogonal_minimal_regulated`,
  `Papers.arxiv_2603_04693.exists_minimal_regulated`.
- Existence of orthogonal minimal regulated partitions of $\mathbb{Z}^n$ (Section 6):
  `Papers.arxiv_2603_04693.exists_orthogonal_minimal_regulated_int`,
  `Papers.arxiv_2603_04693.exists_minimal_regulated_int`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 4 (`\label{sec:minR}`, lines 790–850): `\label{lem:minimalregulated}` (with
    counterexample and sharp repair), and
    `\label{lem:orthogonal}`.
  - Section 6 (`\label{sec:6}`, lines 1220–1227): existence of orthogonal minimal regulated
    partitions of $\mathbb{Z}^n$.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)

/-! ### 1. Geometric Box Transformations -/

section BoxTransformations

variable {n : ℕ}

private lemma box_eq_of_bounds {R₁ R₂ : Box (Fin n)}
    (hlo : ∀ i : Fin n, R₁.lower i = R₂.lower i)
    (hup : ∀ i : Fin n, R₁.upper i = R₂.upper i) : R₁ = R₂ := by
  cases R₁
  cases R₂
  congr 1
  · funext i; exact hlo i
  · funext i; exact hup i

/-- Translate an $n$-dimensional box `R` by a vector `v : Fin n → ℝ`. -/
def shiftBox (v : Fin n → ℝ) (R : Box (Fin n)) : Box (Fin n) where
  lower := fun i ↦ R.lower i + v i
  upper := fun i ↦ R.upper i + v i
  lower_lt_upper := fun i ↦ by linarith [R.lower_lt_upper i]

lemma shiftBox_def (v : Fin n → ℝ) (R : Box (Fin n)) :
    shiftBox v R =
      ⟨fun i ↦ R.lower i + v i, fun i ↦ R.upper i + v i,
        fun i ↦ by linarith [R.lower_lt_upper i]⟩ := by
  rfl

@[simp] lemma shiftBox_lower (v : Fin n → ℝ) (R : Box (Fin n)) (i : Fin n) :
    (shiftBox v R).lower i = R.lower i + v i := by
  rfl

@[simp] lemma shiftBox_upper (v : Fin n → ℝ) (R : Box (Fin n)) (i : Fin n) :
    (shiftBox v R).upper i = R.upper i + v i := by
  rfl

/-- Translate every box of a collection `P` by `v : Fin n → ℝ`. -/
def shiftPartition (v : Fin n → ℝ) (P : Set (Box (Fin n))) : Set (Box (Fin n)) :=
  shiftBox v '' P

lemma shiftPartition_def (v : Fin n → ℝ) (P : Set (Box (Fin n))) :
    shiftPartition v P = shiftBox v '' P := by
  rfl

@[simp] lemma mem_shiftPartition_iff {v : Fin n → ℝ} {P : Set (Box (Fin n))} {B : Box (Fin n)} :
    B ∈ shiftPartition v P ↔ ∃ R ∈ P, shiftBox v R = B := by
  rfl

/-- Scale an $n$-dimensional box `R` by a positive factor `c > 0`. -/
def scaleBox (c : ℝ) (hc : 0 < c) (R : Box (Fin n)) : Box (Fin n) where
  lower := fun i ↦ c * R.lower i
  upper := fun i ↦ c * R.upper i
  lower_lt_upper := fun i ↦ mul_lt_mul_of_pos_left (R.lower_lt_upper i) hc

lemma scaleBox_def (c : ℝ) (hc : 0 < c) (R : Box (Fin n)) :
    scaleBox c hc R =
      ⟨fun i ↦ c * R.lower i, fun i ↦ c * R.upper i,
        fun i ↦ mul_lt_mul_of_pos_left (R.lower_lt_upper i) hc⟩ := by
  rfl

@[simp] lemma scaleBox_lower (c : ℝ) (hc : 0 < c) (R : Box (Fin n)) (i : Fin n) :
    (scaleBox c hc R).lower i = c * R.lower i := by
  rfl

@[simp] lemma scaleBox_upper (c : ℝ) (hc : 0 < c) (R : Box (Fin n)) (i : Fin n) :
    (scaleBox c hc R).upper i = c * R.upper i := by
  rfl

/-- Scale every box of a collection `P` by a positive factor `c > 0`. -/
def scalePartition (c : ℝ) (hc : 0 < c) (P : Set (Box (Fin n))) : Set (Box (Fin n)) :=
  scaleBox c hc '' P

lemma scalePartition_def (c : ℝ) (hc : 0 < c) (P : Set (Box (Fin n))) :
    scalePartition c hc P = scaleBox c hc '' P := by
  rfl

@[simp] lemma mem_scalePartition_iff {c : ℝ} {hc : 0 < c} {P : Set (Box (Fin n))}
    {B : Box (Fin n)} :
    B ∈ scalePartition c hc P ↔ ∃ R ∈ P, scaleBox c hc R = B := by
  rfl

/-- Product of an $n$-dimensional box `R` with an interval `[a, b]` in the last coordinate. -/
def snocBox (R : Box (Fin n)) (a b : ℝ) (hab : a < b) : Box (Fin (n + 1)) where
  lower := Fin.snoc R.lower a
  upper := Fin.snoc R.upper b
  lower_lt_upper := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.snoc_last] using hab
    · simpa only [Fin.snoc_castSucc] using R.lower_lt_upper j

lemma snocBox_def (R : Box (Fin n)) (a b : ℝ) (hab : a < b) :
    snocBox R a b hab =
      ⟨Fin.snoc R.lower a, Fin.snoc R.upper b, fun i ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Fin.snoc_last] using hab
        · simpa only [Fin.snoc_castSucc] using R.lower_lt_upper j⟩ := by
  rfl

@[simp] lemma snocBox_lower_castSucc (R : Box (Fin n)) (a b : ℝ) (hab : a < b) (j : Fin n) :
    (snocBox R a b hab).lower j.castSucc = R.lower j := by
  simp [snocBox]

@[simp] lemma snocBox_lower_last (R : Box (Fin n)) (a b : ℝ) (hab : a < b) :
    (snocBox R a b hab).lower (Fin.last n) = a := by
  simp [snocBox]

@[simp] lemma snocBox_upper_castSucc (R : Box (Fin n)) (a b : ℝ) (hab : a < b) (j : Fin n) :
    (snocBox R a b hab).upper j.castSucc = R.upper j := by
  simp [snocBox]

@[simp] lemma snocBox_upper_last (R : Box (Fin n)) (a b : ℝ) (hab : a < b) :
    (snocBox R a b hab).upper (Fin.last n) = b := by
  simp [snocBox]

private lemma shiftBox_injective (v : Fin n → ℝ) : Function.Injective (@shiftBox n v) := by
  intro R₁ R₂ h
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)
  · have hlo := congr_fun (congr_arg Box.lower h) i
    simp only [shiftBox_lower] at hlo
    linarith
  · have hup := congr_fun (congr_arg Box.upper h) i
    simp only [shiftBox_upper] at hup
    linarith

private lemma mem_boxIcc_shiftBox_iff (v : Fin n → ℝ) (R : Box (Fin n)) (x : Fin n → ℝ) :
    x ∈ Box.Icc (shiftBox v R) ↔ (fun i ↦ x i - v i) ∈ Box.Icc R := by
  simp only [mem_boxIcc_iff, shiftBox_lower, shiftBox_upper]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

private lemma mem_boxIoo_shiftBox_iff (v : Fin n → ℝ) (R : Box (Fin n)) (x : Fin n → ℝ) :
    x ∈ Box.Ioo (shiftBox v R) ↔ (fun i ↦ x i - v i) ∈ Box.Ioo R := by
  simp only [mem_boxIoo_iff, shiftBox_lower, shiftBox_upper]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> constructor <;> linarith

private lemma boundaryIncidence_shiftBox (v : Fin n → ℝ) (R : Box (Fin n))
    (x : Fin n → ℝ) (i : Fin n) :
    boundaryIncidence (shiftBox v R) x i = boundaryIncidence R (fun j ↦ x j - v j) i := by
  classical
  rw [boundaryIncidence_def, boundaryIncidence_def]
  simp only [shiftBox_lower, shiftBox_upper]
  have h1 : (x i = R.lower i + v i) ↔ (x i - v i = R.lower i) := by
    constructor <;> intro h <;> linarith
  have h2 : (x i = R.upper i + v i) ↔ (x i - v i = R.upper i) := by
    constructor <;> intro h <;> linarith
  simp only [h1, h2]

private lemma boundaryVecs_shiftPartition (v : Fin n → ℝ) (P : Set (Box (Fin n)))
    (x : Fin n → ℝ) :
    boundaryVecs (shiftPartition v P) x = boundaryVecs P (fun j ↦ x j - v j) := by
  ext i
  simp only [mem_boundaryVecs_iff, isBoundaryVec_def, mem_shiftPartition_iff]
  constructor
  · rintro ⟨_, ⟨R, hRP, rfl⟩, hx, hne⟩
    rw [mem_boxIcc_shiftBox_iff] at hx
    rw [boundaryIncidence_shiftBox] at hne
    exact ⟨R, hRP, hx, hne⟩
  · rintro ⟨R, hRP, hx, hne⟩
    refine ⟨shiftBox v R, ⟨R, hRP, rfl⟩, (mem_boxIcc_shiftBox_iff v R x).mpr hx, ?_⟩
    rwa [boundaryIncidence_shiftBox]

private lemma partitionNum_shiftPartition (v : Fin n → ℝ) (P : Set (Box (Fin n)))
    (x : Fin n → ℝ) :
    partitionNum (shiftPartition v P) x = partitionNum P (fun j ↦ x j - v j) := by
  rw [partitionNum_def, partitionNum_def]
  have heq : containingBoxes (shiftPartition v P) x =
      shiftBox v '' containingBoxes P (fun j ↦ x j - v j) := by
    ext B
    simp only [mem_containingBoxes_iff, mem_shiftPartition_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨R, hRP, rfl⟩, hx⟩
      exact ⟨R, ⟨hRP, (mem_boxIcc_shiftBox_iff v R x).mp hx⟩, rfl⟩
    · rintro ⟨R, ⟨hRP, hx⟩, rfl⟩
      exact ⟨⟨R, hRP, rfl⟩, (mem_boxIcc_shiftBox_iff v R x).mpr hx⟩
  rw [heq, Set.ncard_image_of_injective _ (shiftBox_injective v)]

private lemma isRegulatedPartition_shiftPartition_const (c : ℝ) {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) :
    IsRegulatedPartition (shiftPartition (fun _ ↦ c) P) := by
  rw [isRegulatedPartition_def, isRegulatedCover_def] at hP ⊢
  rcases hP with ⟨⟨⟨d, hd⟩, hcov⟩, hdisj⟩
  rw [hasDiscretenessConst_def] at hd
  rcases hd with ⟨hdpos, D, hsep, hmemD⟩
  refine ⟨⟨⟨d, ?_⟩, ?_⟩, ?_⟩
  · rw [hasDiscretenessConst_def]
    refine ⟨hdpos, (· + c) '' D, ?_, ?_⟩
    · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne
      have hrne : r₁ ≠ r₂ := fun h ↦ hne (by rw [h])
      have hdiff : (r₁ + c) - (r₂ + c) = r₁ - r₂ := by ring
      rw [hdiff]
      exact hsep r₁ hr₁ r₂ hr₂ hrne
    · rintro _ ⟨R, hRP, rfl⟩ i
      exact ⟨⟨R.lower i, (hmemD R hRP i).1, rfl⟩, ⟨R.upper i, (hmemD R hRP i).2, rfl⟩⟩
  · intro x
    obtain ⟨R, hRP, hxR⟩ := hcov (fun j ↦ x j - c)
    exact ⟨shiftBox (fun _ ↦ c) R, ⟨R, hRP, rfl⟩,
      (mem_boxIcc_shiftBox_iff (fun _ ↦ c) R x).mpr hxR⟩
  · rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne
    have hRne : R₁ ≠ R₂ := fun h ↦ hne (congr_arg _ h)
    change Disjoint (Box.Ioo (shiftBox (fun _ ↦ c) R₁)) (Box.Ioo (shiftBox (fun _ ↦ c) R₂))
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hdisj hR₁ hR₂ hRne)
      ((mem_boxIoo_shiftBox_iff (fun _ ↦ c) R₁ x).mp hx₁)
      ((mem_boxIoo_shiftBox_iff (fun _ ↦ c) R₂ x).mp hx₂)

private lemma isGammaRegulated_shiftPartition_const (c : ℝ) {γ : ℕ} {P : Set (Box (Fin n))}
    (hP : IsGammaRegulated γ P) :
    IsGammaRegulated γ (shiftPartition (fun _ ↦ c) P) := by
  rw [isGammaRegulated_def] at hP ⊢
  refine ⟨isRegulatedPartition_shiftPartition_const c hP.1, fun x ↦ ?_⟩
  rw [partitionNum_shiftPartition]
  exact hP.2 (fun j ↦ x j - c)

private lemma isMinimalRegulated_shiftPartition_const (c : ℝ) {P : Set (Box (Fin n))}
    (hP : IsMinimalRegulated P) :
    IsMinimalRegulated (shiftPartition (fun _ ↦ c) P) := by
  rw [isMinimalRegulated_def] at hP ⊢
  exact isGammaRegulated_shiftPartition_const c hP

private lemma isOrthogonalRegulated_shiftPartition_const (c : ℝ) {P Q : Set (Box (Fin n))}
    (hPQ : IsOrthogonalRegulated P Q) :
    IsOrthogonalRegulated (shiftPartition (fun _ ↦ c) P) (shiftPartition (fun _ ↦ c) Q) := by
  rw [isOrthogonalRegulated_def] at hPQ ⊢
  refine ⟨isRegulatedPartition_shiftPartition_const c hPQ.1,
    isRegulatedPartition_shiftPartition_const c hPQ.2.1, fun x ↦ ?_⟩
  rw [boundaryVecs_shiftPartition, boundaryVecs_shiftPartition]
  exact hPQ.2.2 (fun j ↦ x j - c)

private lemma mem_boxIcc_scaleBox_iff {c : ℝ} (hc : 0 < c) (R : Box (Fin n)) (x : Fin n → ℝ) :
    x ∈ Box.Icc (scaleBox c hc R) ↔ (fun i ↦ x i / c) ∈ Box.Icc R := by
  simp only [mem_boxIcc_iff, scaleBox_lower, scaleBox_upper]
  refine forall_congr' fun i ↦ ?_
  rw [le_div_iff₀ hc, div_le_iff₀ hc, mul_comm (R.lower i) c, mul_comm (R.upper i) c]

private lemma mem_boxIoo_scaleBox_iff {c : ℝ} (hc : 0 < c) (R : Box (Fin n)) (x : Fin n → ℝ) :
    x ∈ Box.Ioo (scaleBox c hc R) ↔ (fun i ↦ x i / c) ∈ Box.Ioo R := by
  simp only [mem_boxIoo_iff, scaleBox_lower, scaleBox_upper]
  refine forall_congr' fun i ↦ ?_
  rw [lt_div_iff₀ hc, div_lt_iff₀ hc, mul_comm (R.lower i) c, mul_comm (R.upper i) c]

private lemma mem_boxIcc_snocBox_iff (R : Box (Fin n)) (a b : ℝ) (hab : a < b)
    (x : Fin (n + 1) → ℝ) :
    x ∈ Box.Icc (snocBox R a b hab) ↔
      Fin.init x ∈ Box.Icc R ∧ a ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ b := by
  simp only [mem_boxIcc_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h j.castSucc
      simpa only [snocBox_lower_castSucc, snocBox_upper_castSucc, Fin.init] using hj
    · have hl := h (Fin.last n)
      simpa only [snocBox_lower_last, snocBox_upper_last] using hl
  · rintro ⟨hinit, hlo, hup⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [snocBox_lower_last, snocBox_upper_last] using ⟨hlo, hup⟩
    · simpa only [snocBox_lower_castSucc, snocBox_upper_castSucc, Fin.init] using hinit j

private lemma mem_boxIoo_snocBox_iff (R : Box (Fin n)) (a b : ℝ) (hab : a < b)
    (x : Fin (n + 1) → ℝ) :
    x ∈ Box.Ioo (snocBox R a b hab) ↔
      Fin.init x ∈ Box.Ioo R ∧ a < x (Fin.last n) ∧ x (Fin.last n) < b := by
  simp only [mem_boxIoo_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h j.castSucc
      simpa only [snocBox_lower_castSucc, snocBox_upper_castSucc, Fin.init] using hj
    · have hl := h (Fin.last n)
      simpa only [snocBox_lower_last, snocBox_upper_last] using hl
  · rintro ⟨hinit, hlo, hup⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [snocBox_lower_last, snocBox_upper_last] using ⟨hlo, hup⟩
    · simpa only [snocBox_lower_castSucc, snocBox_upper_castSucc, Fin.init] using hinit j

private def initBox (B : Box (Fin (n + 1))) : Box (Fin n) where
  lower := fun j ↦ B.lower j.castSucc
  upper := fun j ↦ B.upper j.castSucc
  lower_lt_upper := fun j ↦ B.lower_lt_upper j.castSucc

private lemma half_initBox_snoc_double (R : Box (Fin n)) (a b : ℝ) (hab : a < b) :
    scaleBox (1 / 2) (by norm_num)
      (initBox (snocBox (scaleBox 2 (by norm_num) R) a b hab)) = R := by
  refine box_eq_of_bounds (fun j ↦ ?_) (fun j ↦ ?_)
  · simp [initBox]
  · simp [initBox]

end BoxTransformations

/-! ### 2. Regulation-Number Bounds, Formalization Note, and Local Minimality -/

section LocalMinimalityAndBounds

variable {n : ℕ}

/-- Every regulated partition of $\mathbb{R}^n$ is $2^n$-regulated. -/
theorem isGammaRegulated_two_pow {P : Set (Box (Fin n))} (hP : IsRegulatedPartition P) :
    IsGammaRegulated (2 ^ n) P := by
  rw [isGammaRegulated_def]
  exact ⟨hP, fun x ↦ partitionNum_le_two_pow hP x⟩

/-- Counterexample to the literal upper-bound clause $\gamma \le 2^n$: the unit-interval partition
$\{[k, k+1] : k \in \mathbb{Z}\}$ of $\mathbb{R}^1$ is $3$-regulated under the "at most $\gamma$"
definition, yet $3 \not\le 2^1$. -/
theorem not_minimalregulated_upper_literal :
    ∃ P : Set (Box (Fin 1)), IsGammaRegulated 3 P ∧ ¬ (3 ≤ 2 ^ 1) := by
  let unitInterval (k : ℤ) : Box (Fin 1) :=
    ⟨fun _ ↦ (k : ℝ), fun _ ↦ (k : ℝ) + 1, fun _ ↦ by linarith⟩
  let P : Set (Box (Fin 1)) := Set.range unitInterval
  have hP : IsRegulatedPartition P := by
    rw [isRegulatedPartition_def, isRegulatedCover_def]
    refine ⟨⟨⟨1 / 2, ?_⟩, ?_⟩, ?_⟩
    · rw [hasDiscretenessConst_def]
      refine ⟨by norm_num, Set.range ((↑) : ℤ → ℝ), ?_, ?_⟩
      · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
        have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
          have h1 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk)
          exact_mod_cast h1
        linarith
      · rintro _ ⟨k, rfl⟩ _
        exact ⟨⟨k, rfl⟩, ⟨k + 1, by push_cast; rfl⟩⟩
    · intro x
      refine ⟨unitInterval ⌊x 0⌋, ⟨⌊x 0⌋, rfl⟩, mem_boxIcc_iff.mpr fun i ↦ ?_⟩
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      exact ⟨Int.floor_le (x 0), (Int.lt_floor_add_one (x 0)).le⟩
    · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
      have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      change Disjoint (Box.Ioo (unitInterval k₁)) (Box.Ioo (unitInterval k₂))
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 := mem_boxIoo_iff.mp hx₁ 0
      have h2 := mem_boxIoo_iff.mp hx₂ 0
      have hlt₁ : (k₁ : ℝ) < (k₂ : ℝ) + 1 := h1.1.trans h2.2
      have hlt₂ : (k₂ : ℝ) < (k₁ : ℝ) + 1 := h2.1.trans h1.2
      have hz₁ : k₁ < k₂ + 1 := by exact_mod_cast hlt₁
      have hz₂ : k₂ < k₁ + 1 := by exact_mod_cast hlt₂
      omega
  refine ⟨P, ?_, by omega⟩
  rw [isGammaRegulated_def]
  exact ⟨hP, fun x ↦ (partitionNum_le_two_pow hP x).trans (by norm_num)⟩

/-- Any nonempty open interval contains a point outside a `d`-separated subset of $\mathbb{R}$. -/
private lemma exists_mem_Ioo_not_mem_of_sep {d u v : ℝ} {D : Set ℝ}
    (hd : 0 < d) (hsep : ∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → d < |r₁ - r₂|) (huv : u < v) :
    ∃ t : ℝ, u < t ∧ t < v ∧ t ∉ D := by
  let m : ℝ := (u + v) / 2
  have hum : u < m := by dsimp [m]; linarith
  by_cases hm : m ∈ D
  · let t : ℝ := (m + min v (m + d)) / 2
    have hlt_min : m < min v (m + d) := lt_min (by dsimp [m]; linarith) (by linarith)
    refine ⟨t, by dsimp [t]; linarith, ?_, fun ht ↦ ?_⟩
    · have hle_v : min v (m + d) ≤ v := min_le_left _ _
      dsimp [t]; linarith
    · have hle_d : min v (m + d) ≤ m + d := min_le_right _ _
      have hmt : m < t := by dsimp [t]; linarith
      have hgap : t - m < d := by dsimp [t]; linarith
      have hsep' := hsep t ht m hm hmt.ne'
      rw [abs_of_pos (sub_pos.mpr hmt)] at hsep'
      linarith
  · exact ⟨m, hum, by dsimp [m]; linarith, hm⟩

/-- If `t ∈ [a, b] ∩ (u, v)` with `a < b`, then `(a, b) ∩ (u, v)` is nonempty. -/
private lemma exists_mem_Ioo_inter_of_mem_Icc_Ioo {a b u v t : ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) (hut : u < t) (htv : t < v) :
    ∃ w : ℝ, (a < w ∧ w < b) ∧ (u < w ∧ w < v) := by
  by_cases hlt : t < b
  · have hmin : t < min b v := lt_min hlt htv
    have hle1 : min b v ≤ b := min_le_left _ _
    have hle2 : min b v ≤ v := min_le_right _ _
    refine ⟨(t + min b v) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hta : a < t := by linarith
    have hmax : max a u < t := max_lt hta hut
    have hle1 : a ≤ max a u := le_max_left _ _
    have hle2 : u ≤ max a u := le_max_right _ _
    refine ⟨(max a u + t) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every point `y ∈ ℝ^n` has an open neighborhood box `R_y` such that any box `P' ∈ P` meeting
`Box.Ioo R_y` contains `y`, and moreover any box `P' ∈ P` containing `y` spans `R_y` in every
non-boundary coordinate of `y`. -/
private lemma exists_nhd_box_of_isRegulatedPartition {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) (y : Fin n → ℝ) :
    ∃ R_y : Box (Fin n), y ∈ Box.Ioo R_y ∧
      (∀ P' ∈ P, ∀ z ∈ Box.Ioo R_y, z ∈ Box.Icc P' → y ∈ Box.Icc P') ∧
      (∀ P' ∈ P, y ∈ Box.Icc P' → ∀ j : Fin n, j ∉ boundaryVecs P y →
        P'.lower j ≤ R_y.lower j ∧ R_y.upper j ≤ P'.upper j) := by
  let B : Box (Fin n) := ⟨fun j ↦ y j - 1, fun j ↦ y j + 1, fun j ↦ by linarith⟩
  have hyB : y ∈ Box.Ioo B := mem_boxIoo_iff.mpr fun j ↦ by dsimp [B]; constructor <;> linarith
  obtain ⟨Q₀, hQ₀set, hQ₀part, -⟩ := isLocallyRegulatedPartition_restrictSet hP B
  obtain ⟨R_y, hRyB, hyRy, hQ'part, hQ'ab, -, -, -, -⟩ :=
    exists_restrict_isAbout_of_partition hQ₀part hyB
  refine ⟨R_y, hyRy, ?_, ?_⟩
  · intro P' hP' z hzRy hzP'
    have hRyB_bds := Box.le_iff_bounds.mp hRyB
    have hzB : z ∈ Box.Ioo B := mem_boxIoo_iff.mpr fun j ↦
      ⟨(hRyB_bds.1 j).trans_lt (mem_boxIoo_iff.mp hzRy j).1,
        (mem_boxIoo_iff.mp hzRy j).2.trans_le (hRyB_bds.2 j)⟩
    obtain ⟨Q₁, hQ₁, hzQ₁⟩ := exists_interBox_of_mem_boxIoo hzP' hzB
    have hQ₁_Icc : Box.Icc Q₁ = Box.Icc P' ∩ Box.Icc B := interBox_eq_some_iff.mp hQ₁
    have hQ₁mem : Q₁ ∈ Q₀ := by
      have : Q₁ ∈ (Q₀ : Set (Box (Fin n))) := by
        rw [hQ₀set, mem_restrictSet_iff]
        exact ⟨P', hP', hQ₁_Icc⟩
      exact this
    obtain ⟨Q', hQ', -⟩ := exists_interBox_of_mem_boxIoo hzQ₁ hzRy
    have hQ'_Icc : Box.Icc Q' = Box.Icc Q₁ ∩ Box.Icc R_y := interBox_eq_some_iff.mp hQ'
    have hQ'mem : Q' ∈ restrictFinset Q₀ R_y := mem_restrictFinset_iff.mpr ⟨Q₁, hQ₁mem, hQ'_Icc⟩
    have hyQ' : y ∈ Box.Icc Q' := mem_boxIcc_of_isAbout hQ'part.isCover hQ'ab hQ'mem
    exact (hQ₁_Icc ▸ (hQ'_Icc ▸ hyQ').1).1
  · intro P' hP' hyP' j hj
    obtain ⟨Q₁, hQ₁, hyQ₁⟩ := exists_interBox_of_mem_boxIoo hyP' hyB
    have hQ₁_Icc : Box.Icc Q₁ = Box.Icc P' ∩ Box.Icc B := interBox_eq_some_iff.mp hQ₁
    have hQ₁mem : Q₁ ∈ Q₀ := by
      have : Q₁ ∈ (Q₀ : Set (Box (Fin n))) := by
        rw [hQ₀set, mem_restrictSet_iff]
        exact ⟨P', hP', hQ₁_Icc⟩
      exact this
    obtain ⟨Q', hQ', -⟩ := exists_interBox_of_mem_boxIoo hyQ₁ hyRy
    have hQ'_Icc : Box.Icc Q' = Box.Icc Q₁ ∩ Box.Icc R_y := interBox_eq_some_iff.mp hQ'
    have hQ'mem : Q' ∈ restrictFinset Q₀ R_y := mem_restrictFinset_iff.mpr ⟨Q₁, hQ₁mem, hQ'_Icc⟩
    have hIcc_eq : Box.Icc Q' = Box.Icc P' ∩ Box.Icc R_y := by
      rw [hQ'_Icc, hQ₁_Icc, Set.inter_assoc,
        Set.inter_eq_right.mpr (Box.le_iff_Icc.mp hRyB)]
    have hQ'leP' : Q' ≤ P' := Box.le_iff_Icc.mpr (hIcc_eq ▸ Set.inter_subset_left)
    have hcoords := ((isAbout_iff_coords hQ'part.isCover).mp hQ'ab).2 Q' hQ'mem j
    have hincP' : boundaryIncidence P' y j = 0 := by
      by_contra hne
      exact hj (mem_boundaryVecs_iff.mpr (by rw [isBoundaryVec_def]; exact ⟨P', hP', hyP', hne⟩))
    have hincQ' : boundaryIncidence Q' y j = 0 := by
      rw [boundaryIncidence_eq_of_boxIcc_inter hIcc_eq hyRy j, hincP']
    have hneq := boundaryIncidence_eq_zero_iff.mp hincQ'
    have hlo : Q'.lower j = R_y.lower j := by
      rcases hcoords.1 with h | h
      · exact absurd h.symm hneq.1
      · exact h
    have hup : Q'.upper j = R_y.upper j := by
      rcases hcoords.2 with h | h
      · exact absurd h.symm hneq.2
      · exact h
    have hle := Box.le_iff_bounds.mp hQ'leP'
    exact ⟨hlo ▸ hle.1 j, hup ▸ hle.2 j⟩

/-- Key step-up lemma for regulated partitions: if coordinate `i` is not a boundary vector of `x`,
then there is a point `y` obtained by perturbing `x` slightly off the discrete endpoint set in the
other non-boundary coordinates and sliding coordinate `i` up to the nearest upper box face, such
that `boundaryVecs P y = insert i (boundaryVecs P x)` and `partitionNum P x + 1 ≤ partitionNum P y`.
-/
private lemma exists_step_up_of_not_mem_boundaryVecs {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) (x : Fin n → ℝ) {i : Fin n} (hi : i ∉ boundaryVecs P x) :
    ∃ y : Fin n → ℝ,
      boundaryVecs P y = insert i (boundaryVecs P x) ∧
      partitionNum P x + 1 ≤ partitionNum P y := by
  classical
  have hP_unp := hP
  rw [isRegulatedPartition_def, isRegulatedCover_def] at hP_unp
  obtain ⟨⟨⟨d, hd⟩, hcov⟩, hdisj⟩ := hP_unp
  have hd_unp := hd
  rw [hasDiscretenessConst_def] at hd_unp
  rcases hd_unp with ⟨hdpos, D, hsep, hmemD⟩
  obtain ⟨R_x, hxRx, hRx_in, hRx_span⟩ := exists_nhd_box_of_isRegulatedPartition hP x
  have hpick : ∀ j : Fin n,
      ∃ t : ℝ, R_x.lower j < t ∧ t < R_x.upper j ∧
        ((j ∈ boundaryVecs P x ∨ j = i) → t = x j) ∧
        (j ∉ boundaryVecs P x ∧ j ≠ i → t ∉ D) := by
    intro j
    by_cases hj : j ∈ boundaryVecs P x ∨ j = i
    · have hxj := mem_boxIoo_iff.mp hxRx j
      exact ⟨x j, hxj.1, hxj.2, fun _ ↦ rfl, fun h ↦ by rcases hj with h1 | h2 <;> tauto⟩
    · obtain ⟨t, h1, h2, htD⟩ := exists_mem_Ioo_not_mem_of_sep hdpos hsep (R_x.lower_lt_upper j)
      exact ⟨t, h1, h2, fun h ↦ absurd h hj, fun _ ↦ htD⟩
  choose x' hx' using hpick
  have hx'Rx : x' ∈ Box.Ioo R_x := mem_boxIoo_iff.mpr fun j ↦ ⟨(hx' j).1, (hx' j).2.1⟩
  have hboxes_eq : containingBoxes P x' = containingBoxes P x := by
    ext Q
    simp only [mem_containingBoxes_iff]
    constructor
    · rintro ⟨hQP, hx'Q⟩
      exact ⟨hQP, hRx_in Q hQP x' hx'Rx hx'Q⟩
    · rintro ⟨hQP, hxQ⟩
      refine ⟨hQP, mem_boxIcc_iff.mpr fun j ↦ ?_⟩
      by_cases hj : j ∈ boundaryVecs P x
      · rw [(hx' j).2.2.1 (Or.inl hj)]
        exact mem_boxIcc_iff.mp hxQ j
      · have hsp := hRx_span Q hQP hxQ j hj
        exact ⟨hsp.1.trans (hx' j).1.le, (hx' j).2.1.le.trans hsp.2⟩
  have hF_fin : (containingBoxes P x).Finite :=
    (finite_and_ncard_le_two_pow_containingBoxes hd hdisj x).1
  have hF_ne : (containingBoxes P x).Nonempty := by
    obtain ⟨Q, hQP, hxQ⟩ := hcov x
    exact ⟨Q, mem_containingBoxes_iff.mpr ⟨hQP, hxQ⟩⟩
  let F_fin : Finset (Box (Fin n)) := hF_fin.toFinset
  have hF_fin_ne : F_fin.Nonempty := by
    obtain ⟨Q, hQ⟩ := hF_ne
    exact ⟨Q, hF_fin.mem_toFinset.mpr hQ⟩
  obtain ⟨R₁, hR₁_fin, hR₁_min⟩ := Finset.exists_min_image F_fin (fun Q ↦ Q.upper i) hF_fin_ne
  have hR₁_mem : R₁ ∈ containingBoxes P x := hF_fin.mem_toFinset.mp hR₁_fin
  let b : ℝ := R₁.upper i
  let y : Fin n → ℝ := Function.update x' i b
  have hxi_lt : ∀ Q ∈ containingBoxes P x, Q.lower i < x i ∧ x i < Q.upper i := by
    intro Q hQ
    obtain ⟨hQP, hxQ⟩ := mem_containingBoxes_iff.mp hQ
    have h0 : boundaryIncidence Q x i = 0 := by
      by_contra hne
      exact hi (mem_boundaryVecs_iff.mpr (by rw [isBoundaryVec_def]; exact ⟨Q, hQP, hxQ, hne⟩))
    have hneq := boundaryIncidence_eq_zero_iff.mp h0
    have hle := mem_boxIcc_iff.mp hxQ i
    exact ⟨lt_of_le_of_ne hle.1 hneq.1.symm, lt_of_le_of_ne hle.2 hneq.2⟩
  have hF_sub_y : containingBoxes P x ⊆ containingBoxes P y := by
    intro Q hQ
    have hQ' : Q ∈ containingBoxes P x' := hboxes_eq.symm ▸ hQ
    obtain ⟨hQP, -⟩ := mem_containingBoxes_iff.mp hQ
    obtain ⟨-, hx'Q⟩ := mem_containingBoxes_iff.mp hQ'
    refine mem_containingBoxes_iff.mpr ⟨hQP, mem_boxIcc_iff.mpr fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki
      simp only [y, Function.update_self]
      have h1 : Q.lower k < x k := (hxi_lt Q hQ).1
      have h2 : x k < b := (hxi_lt R₁ hR₁_mem).2
      have h3 : b ≤ Q.upper k := hR₁_min Q (hF_fin.mem_toFinset.mpr hQ)
      exact ⟨(h1.trans h2).le, h3⟩
    · simp only [y, Function.update_of_ne hki]
      exact mem_boxIcc_iff.mp hx'Q k
  have hBV_y : boundaryVecs P y = insert i (boundaryVecs P x) := by
    ext j
    simp only [Finset.mem_insert, mem_boundaryVecs_iff, isBoundaryVec_def]
    constructor
    · rintro ⟨Q, hQP, hyQ, hne⟩
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        by_contra hjnot
        have hnotD : x' j ∉ D := (hx' j).2.2.2 ⟨by
          rwa [mem_boundaryVecs_iff, isBoundaryVec_def], hji⟩
        have hyj : y j = x' j := Function.update_of_ne hji b x'
        have hD := hmemD Q hQP j
        have h0 : boundaryIncidence Q y j = 0 := boundaryIncidence_eq_zero_iff.mpr
          ⟨fun h ↦ hnotD (hyj ▸ h ▸ hD.1), fun h ↦ hnotD (hyj ▸ h ▸ hD.2)⟩
        exact hne h0
    · rintro (rfl | ⟨Q, hQP, hxQ, hne⟩)
      · refine ⟨R₁, (mem_containingBoxes_iff.mp hR₁_mem).1,
          (mem_containingBoxes_iff.mp (hF_sub_y hR₁_mem)).2, ?_⟩
        have hyi : y j = R₁.upper j := Function.update_self j b x'
        rw [boundaryIncidence_eq_neg_one_iff.mpr hyi]
        norm_num
      · have hQ_y : y ∈ Box.Icc Q :=
          (mem_containingBoxes_iff.mp (hF_sub_y (mem_containingBoxes_iff.mpr ⟨hQP, hxQ⟩))).2
        have hjBV : j ∈ boundaryVecs P x :=
          mem_boundaryVecs_iff.mpr (by rw [isBoundaryVec_def]; exact ⟨Q, hQP, hxQ, hne⟩)
        have hji : j ≠ i := fun h ↦ hi (h ▸ hjBV)
        have hyj : y j = x j := by
          simp only [y, Function.update_of_ne hji]
          exact (hx' j).2.2.1 (Or.inl hjBV)
        refine ⟨Q, hQP, hQ_y, ?_⟩
        rw [boundaryIncidence_def] at hne ⊢
        simpa only [hyj] using hne
  obtain ⟨R_y, hyRy, hRy_in, -⟩ := exists_nhd_box_of_isRegulatedPartition hP y
  have hyR₁ : y ∈ Box.Icc R₁ := (mem_containingBoxes_iff.mp (hF_sub_y hR₁_mem)).2
  have hz_pick : ∀ k : Fin n, ∃ t : ℝ,
      R_y.lower k < t ∧ t < R_y.upper k ∧
      (k = i → b < t) ∧
      (k ≠ i → R₁.lower k < t ∧ t < R₁.upper k) := by
    intro k
    have hyk_Ry := mem_boxIoo_iff.mp hyRy k
    by_cases hki : k = i
    · subst hki
      have hyk : y k = b := Function.update_self k b x'
      have hlt : b < R_y.upper k := hyk ▸ hyk_Ry.2
      refine ⟨(b + R_y.upper k) / 2, ?_, ?_, fun _ ↦ ?_, fun h ↦ absurd rfl h⟩
      · linarith [hyk ▸ hyk_Ry.1]
      · linarith
      · linarith
    · have hyk_R₁ := mem_boxIcc_iff.mp hyR₁ k
      obtain ⟨t, ht1, ht2⟩ := exists_mem_Ioo_inter_of_mem_Icc_Ioo
        (R₁.lower_lt_upper k) hyk_R₁.1 hyk_R₁.2 hyk_Ry.1 hyk_Ry.2
      exact ⟨t, ht2.1, ht2.2, fun h ↦ absurd h hki, fun _ ↦ ht1⟩
  choose z hz using hz_pick
  have hzRy : z ∈ Box.Ioo R_y := mem_boxIoo_iff.mpr fun k ↦ ⟨(hz k).1, (hz k).2.1⟩
  obtain ⟨P_new, hP_new_mem, hzP_new⟩ := hcov z
  have hyP_new : y ∈ Box.Icc P_new := hRy_in P_new hP_new_mem z hzRy hzP_new
  have hP_new_not_mem : P_new ∉ containingBoxes P x := by
    intro hmem
    by_cases heq : P_new = R₁
    · subst heq
      have h1 : z i ≤ b := (mem_boxIcc_iff.mp hzP_new i).2
      have h2 : b < z i := (hz i).2.2.1 rfl
      linarith
    · have hw_pick : ∀ k : Fin n, ∃ w : ℝ,
          (R₁.lower k < w ∧ w < R₁.upper k) ∧ (P_new.lower k < w ∧ w < P_new.upper k) := by
        intro k
        by_cases hki : k = i
        · subst hki
          exact ⟨x k, hxi_lt R₁ hR₁_mem, hxi_lt P_new hmem⟩
        · have hzk_R₁ := (hz k).2.2.2 hki
          have hzk_Pn := mem_boxIcc_iff.mp hzP_new k
          obtain ⟨w, hw1, hw2⟩ := exists_mem_Ioo_inter_of_mem_Icc_Ioo
            (P_new.lower_lt_upper k) hzk_Pn.1 hzk_Pn.2 hzk_R₁.1 hzk_R₁.2
          exact ⟨w, hw2, hw1⟩
      choose w hw using hw_pick
      have hwR₁ : w ∈ Box.Ioo R₁ := mem_boxIoo_iff.mpr fun k ↦ (hw k).1
      have hwPn : w ∈ Box.Ioo P_new := mem_boxIoo_iff.mpr fun k ↦ (hw k).2
      exact Set.disjoint_left.mp
        (hdisj (mem_containingBoxes_iff.mp hR₁_mem).1 hP_new_mem (Ne.symm heq)) hwR₁ hwPn
  have hy_fin : (containingBoxes P y).Finite :=
    (finite_and_ncard_le_two_pow_containingBoxes hd hdisj y).1
  have hsub_ins : insert P_new (containingBoxes P x) ⊆ containingBoxes P y :=
    Set.insert_subset (mem_containingBoxes_iff.mpr ⟨hP_new_mem, hyP_new⟩) hF_sub_y
  have hcard_le : partitionNum P x + 1 ≤ partitionNum P y := by
    rw [partitionNum_def, partitionNum_def]
    calc
      (containingBoxes P x).ncard + 1
          = (insert P_new (containingBoxes P x)).ncard :=
            (Set.ncard_insert_of_notMem hP_new_not_mem hF_fin).symm
      _ ≤ (containingBoxes P y).ncard := Set.ncard_le_ncard hsub_ins hy_fin
  exact ⟨y, hBV_y, hcard_le⟩

/-- Every regulated partition of $\mathbb{R}^n$ has a point contained in at least $n + 1$ boxes. -/
theorem exists_partitionNum_ge_add_one {P : Set (Box (Fin n))} (hP : IsRegulatedPartition P) :
    ∃ x : Fin n → ℝ, n + 1 ≤ partitionNum P x := by
  have haux : ∀ m : ℕ, ∀ x : Fin n → ℝ, n - boundaryRank P x ≤ m →
      ∃ y : Fin n → ℝ, n + 1 ≤ partitionNum P y := by
    intro m
    induction m with
    | zero =>
      intro x hx
      have hle : boundaryRank P x ≤ n := boundaryRank_le P x
      have heq : boundaryRank P x = n := by omega
      refine ⟨x, ?_⟩
      have hlb := boundaryRank_add_one_le_partitionNum_of_isRegulatedPartition hP x
      omega
    | succ m ih =>
      intro x hx
      by_cases hfull : boundaryRank P x = n
      · refine ⟨x, ?_⟩
        have hlb := boundaryRank_add_one_le_partitionNum_of_isRegulatedPartition hP x
        omega
      · have hlt : (boundaryVecs P x).card < (Finset.univ : Finset (Fin n)).card := by
          have hle := boundaryRank_le P x
          rw [boundaryRank_def] at hle hfull
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨y, hBV, -⟩ := exists_step_up_of_not_mem_boundaryVecs hP x hi
        have hrank : boundaryRank P y = boundaryRank P x + 1 := by
          rw [boundaryRank_def, boundaryRank_def, hBV, Finset.card_insert_of_notMem hi]
        exact ih y (by omega)
  exact haux n 0 (by omega)

/-- Any $\gamma$-regulated partition of $\mathbb{R}^n$ satisfies $n + 1 \le \gamma$. -/
theorem minimalregulated_lower {γ : ℕ} {P : Set (Box (Fin n))} (hP : IsGammaRegulated γ P) :
    n + 1 ≤ γ := by
  rw [isGammaRegulated_def] at hP
  obtain ⟨x, hx⟩ := exists_partitionNum_ge_add_one hP.1
  exact hx.trans (hP.2 x)

/-- In any minimal regulated partition of $\mathbb{R}^n$, every point satisfies
$\nu_{\mathcal{P}}(x) = \beta_{\mathcal{P}}(x) + 1$. -/
theorem partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated {P : Set (Box (Fin n))}
    (hP : IsMinimalRegulated P) (x : Fin n → ℝ) :
    partitionNum P x = boundaryRank P x + 1 := by
  rw [isMinimalRegulated_def, isGammaRegulated_def] at hP
  have haux : ∀ m : ℕ, ∀ z : Fin n → ℝ, n - boundaryRank P z ≤ m →
      partitionNum P z = boundaryRank P z + 1 := by
    intro m
    induction m with
    | zero =>
      intro z hz
      have hle := boundaryRank_le P z
      have heq : boundaryRank P z = n := by omega
      have hlb := boundaryRank_add_one_le_partitionNum_of_isRegulatedPartition hP.1 z
      have hub := hP.2 z
      omega
    | succ m ih =>
      intro z hz
      by_cases hfull : boundaryRank P z = n
      · have hlb := boundaryRank_add_one_le_partitionNum_of_isRegulatedPartition hP.1 z
        have hub := hP.2 z
        omega
      · have hlt : (boundaryVecs P z).card < (Finset.univ : Finset (Fin n)).card := by
          have hle := boundaryRank_le P z
          rw [boundaryRank_def] at hle hfull
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨y, hBV, hstep⟩ := exists_step_up_of_not_mem_boundaryVecs hP.1 z hi
        have hrank : boundaryRank P y = boundaryRank P z + 1 := by
          rw [boundaryRank_def, boundaryRank_def, hBV, Finset.card_insert_of_notMem hi]
        have hy_eq := ih y (by omega)
        have hlb := boundaryRank_add_one_le_partitionNum_of_isRegulatedPartition hP.1 z
        omega
  exact haux n x (by omega)

/-- Characterization of minimal regulated partitions of $\mathbb{R}^n$: a regulated partition is
minimal if and only if $\nu_{\mathcal{P}}(x) = \beta_{\mathcal{P}}(x) + 1$ for all
$x \in \mathbb{R}^n$. -/
theorem isMinimalRegulated_iff_forall_partitionNum_eq {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) :
    IsMinimalRegulated P ↔ ∀ x : Fin n → ℝ, partitionNum P x = boundaryRank P x + 1 := by
  constructor
  · intro hmin x
    exact partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hmin x
  · intro heq
    rw [isMinimalRegulated_def, isGammaRegulated_def]
    refine ⟨hP, fun x ↦ ?_⟩
    rw [heq x]
    exact Nat.add_le_add_right (boundaryRank_le P x) 1

end LocalMinimalityAndBounds

/-! ### 3. Orthogonal Minimal Regulated Partitions of $\mathbb{R}^n$ -/

section OrthogonalMinimalRn

variable {n : ℕ}

/-- A collection of boxes in $\mathbb{R}^n$ has *even coordinates* if every lower and upper
endpoint of every box in every coordinate is an even integer. -/
def HasEvenCoords (P : Set (Box (Fin n))) : Prop :=
  ∀ R ∈ P, ∀ i : Fin n, ∃ a b : ℤ, R.lower i = 2 * (a : ℝ) ∧ R.upper i = 2 * (b : ℝ)

lemma hasEvenCoords_def (P : Set (Box (Fin n))) :
    HasEvenCoords P =
      (∀ R ∈ P, ∀ i : Fin n, ∃ a b : ℤ, R.lower i = 2 * (a : ℝ) ∧ R.upper i = 2 * (b : ℝ)) := by
  rfl

private lemma hasDiscretenessConst_one_of_hasEvenCoords {P : Set (Box (Fin n))}
    (heven : HasEvenCoords P) :
    HasDiscretenessConst P 1 := by
  rw [hasDiscretenessConst_def]
  refine ⟨by norm_num, {r : ℝ | ∃ k : ℤ, r = 2 * (k : ℝ)}, ?_, ?_⟩
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
    have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
    have habs : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |k₁ - k₂| := Int.one_le_abs (sub_ne_zero.mpr hk)
      exact_mod_cast h1
    have hdiff : 2 * (k₁ : ℝ) - 2 * (k₂ : ℝ) = 2 * ((k₁ : ℝ) - (k₂ : ℝ)) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · intro R hRP i
    obtain ⟨a, b, ha, hb⟩ := heven R hRP i
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- Translating an even-coordinate regulated partition by $(1, \dots, 1)$ yields an orthogonal
regulated partition. -/
theorem isOrthogonalRegulated_shift_one_of_hasEvenCoords {P : Set (Box (Fin n))}
    (hP : IsRegulatedPartition P) (heven : HasEvenCoords P) :
    IsOrthogonalRegulated P (shiftPartition (fun _ ↦ 1) P) := by
  rw [isOrthogonalRegulated_def]
  refine ⟨hP, isRegulatedPartition_shiftPartition_const 1 hP, fun x ↦ ?_⟩
  rw [Finset.disjoint_left]
  intro i hiP hiQ
  rw [mem_boundaryVecs_iff, isBoundaryVec_def] at hiP hiQ
  obtain ⟨R, hRP, -, hneP⟩ := hiP
  obtain ⟨_, ⟨R', hR'P, rfl⟩, -, hneQ⟩ := hiQ
  have hxi_even : ∃ k : ℤ, x i = 2 * (k : ℝ) := by
    obtain ⟨a, b, ha, hb⟩ := heven R hRP i
    rcases boundaryIncidence_mem_sign R x i with h0 | h1 | hm1
    · exact absurd h0 hneP
    · exact ⟨a, (boundaryIncidence_eq_one_iff.mp h1).trans ha⟩
    · exact ⟨b, (boundaryIncidence_eq_neg_one_iff.mp hm1).trans hb⟩
  have hxi_odd : ∃ m : ℤ, x i = 2 * (m : ℝ) + 1 := by
    obtain ⟨a, b, ha, hb⟩ := heven R' hR'P i
    rcases boundaryIncidence_mem_sign (shiftBox (fun _ ↦ 1) R') x i with h0 | h1 | hm1
    · exact absurd h0 hneQ
    · refine ⟨a, ?_⟩
      have heq := boundaryIncidence_eq_one_iff.mp h1
      simp only [shiftBox_lower] at heq
      linarith
    · refine ⟨b, ?_⟩
      have heq := boundaryIncidence_eq_neg_one_iff.mp hm1
      simp only [shiftBox_upper] at heq
      linarith
  obtain ⟨k, hk⟩ := hxi_even
  obtain ⟨m, hm⟩ := hxi_odd
  have hz : (2 * k : ℤ) = 2 * m + 1 := by
    exact_mod_cast (show (2 * (k : ℝ)) = 2 * (m : ℝ) + 1 by linarith)
  omega

/-- Explicit recursive construction of a minimal regulated partition of $\mathbb{R}^n$ with even
coordinates. For $n = 0$ it is the unique trivial box; for $n + 1$ it interleaves slabs
$2R \times [4m, 4m + 2]$ ($R \in \mathcal{P}_n$) and $2R \times [4m - 2, 4m]$
($R \in \mathcal{P}_n + \vec{1}$). -/
def evenCoordMinimalPartition : (n : ℕ) → Set (Box (Fin n))
  | 0 => {⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩}
  | n + 1 =>
    let P₀ := evenCoordMinimalPartition n
    let Q₀ := shiftPartition (fun _ ↦ 1) P₀
    {B : Box (Fin (n + 1)) |
      (∃ R ∈ P₀, ∃ m : ℤ,
        B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ)) (4 * (m : ℝ) + 2)
          (by linarith)) ∨
      (∃ R ∈ Q₀, ∃ m : ℤ,
        B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ) - 2) (4 * (m : ℝ))
          (by linarith))}

lemma evenCoordMinimalPartition_zero :
    evenCoordMinimalPartition 0 = {⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩} := by
  rfl

lemma evenCoordMinimalPartition_succ (n : ℕ) :
    evenCoordMinimalPartition (n + 1) =
      {B : Box (Fin (n + 1)) |
        (∃ R ∈ evenCoordMinimalPartition n, ∃ m : ℤ,
          B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ)) (4 * (m : ℝ) + 2)
            (by linarith)) ∨
        (∃ R ∈ shiftPartition (fun _ ↦ 1) (evenCoordMinimalPartition n), ∃ m : ℤ,
          B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ) - 2) (4 * (m : ℝ))
            (by linarith))} := by
  rfl

/-- Every box in `evenCoordMinimalPartition n` has even integer endpoints in every coordinate. -/
theorem hasEvenCoords_evenCoordMinimalPartition :
    ∀ n : ℕ, HasEvenCoords (evenCoordMinimalPartition n)
  | 0 => fun _ _ i ↦ i.elim0
  | n + 1 => by
    have ih := hasEvenCoords_evenCoordMinimalPartition n
    rw [hasEvenCoords_def]
    intro B hB i
    rw [evenCoordMinimalPartition_succ] at hB
    rcases hB with ⟨R, hRP, m, rfl⟩ | ⟨_, ⟨R, hRP, rfl⟩, m, rfl⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨2 * m, 2 * m + 1, ?_, ?_⟩
        · simp only [snocBox_lower_last]; push_cast; ring
        · simp only [snocBox_upper_last]; push_cast; ring
      · obtain ⟨a, b, ha, hb⟩ := ih R hRP j
        refine ⟨2 * a, 2 * b, ?_, ?_⟩
        · simp only [snocBox_lower_castSucc, scaleBox_lower, ha]; push_cast; ring
        · simp only [snocBox_upper_castSucc, scaleBox_upper, hb]; push_cast; ring
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · refine ⟨2 * m - 1, 2 * m, ?_, ?_⟩
        · simp only [snocBox_lower_last]; push_cast; ring
        · simp only [snocBox_upper_last]; push_cast; ring
      · obtain ⟨a, b, ha, hb⟩ := ih R hRP j
        refine ⟨2 * a + 1, 2 * b + 1, ?_, ?_⟩
        · simp only [snocBox_lower_castSucc, scaleBox_lower, shiftBox_lower, ha]; push_cast; ring
        · simp only [snocBox_upper_castSucc, scaleBox_upper, shiftBox_upper, hb]; push_cast; ring

private lemma isRegulatedPartition_of_isMinimalRegulated {P : Set (Box (Fin n))}
    (hP : IsMinimalRegulated P) : IsRegulatedPartition P := by
  rw [isMinimalRegulated_def, isGammaRegulated_def] at hP
  exact hP.1

/-- `evenCoordMinimalPartition n` is a minimal regulated partition of $\mathbb{R}^n$. -/
theorem isMinimalRegulated_evenCoordMinimalPartition :
    ∀ n : ℕ, IsMinimalRegulated (evenCoordMinimalPartition n)
  | 0 => by
    have hreg : IsRegulatedPartition (evenCoordMinimalPartition 0) := by
      rw [isRegulatedPartition_def, isRegulatedCover_def]
      refine ⟨⟨⟨1, hasDiscretenessConst_one_of_hasEvenCoords
        (hasEvenCoords_evenCoordMinimalPartition 0)⟩, fun _ ↦
        ⟨⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0⟩, Set.mem_singleton _,
          mem_boxIcc_iff.mpr fun i ↦ i.elim0⟩⟩, fun R₁ hR₁ R₂ hR₂ hne ↦ ?_⟩
      rw [evenCoordMinimalPartition_zero, Set.mem_singleton_iff] at hR₁ hR₂
      exact absurd (hR₁.trans hR₂.symm) hne
    rw [isMinimalRegulated_def, isGammaRegulated_def]
    refine ⟨hreg, fun x ↦ ?_⟩
    simpa using partitionNum_le_two_pow hreg x
  | n + 1 => by
    let P₀ := evenCoordMinimalPartition n
    let Q₀ := shiftPartition (fun _ ↦ 1) P₀
    let P := evenCoordMinimalPartition (n + 1)
    have hP₀_min : IsMinimalRegulated P₀ := isMinimalRegulated_evenCoordMinimalPartition n
    have hP₀_reg : IsRegulatedPartition P₀ := isRegulatedPartition_of_isMinimalRegulated hP₀_min
    have hP₀_even : HasEvenCoords P₀ := hasEvenCoords_evenCoordMinimalPartition n
    have hQ₀_min : IsMinimalRegulated Q₀ := isMinimalRegulated_shiftPartition_const 1 hP₀_min
    have hQ₀_reg : IsRegulatedPartition Q₀ := isRegulatedPartition_of_isMinimalRegulated hQ₀_min
    have hPQ_orth : IsOrthogonalRegulated P₀ Q₀ :=
      isOrthogonalRegulated_shift_one_of_hasEvenCoords hP₀_reg hP₀_even
    have hP₀_unp := hP₀_reg
    rw [isRegulatedPartition_def, isRegulatedCover_def] at hP₀_unp
    have hQ₀_unp := hQ₀_reg
    rw [isRegulatedPartition_def, isRegulatedCover_def] at hQ₀_unp
    have hPQ_disj : ∀ z : Fin n → ℝ, Disjoint (boundaryVecs P₀ z) (boundaryVecs Q₀ z) := by
      rw [isOrthogonalRegulated_def] at hPQ_orth
      exact hPQ_orth.2.2
    have hP_reg : IsRegulatedPartition P := by
      rw [isRegulatedPartition_def, isRegulatedCover_def]
      refine ⟨⟨⟨1, hasDiscretenessConst_one_of_hasEvenCoords
        (hasEvenCoords_evenCoordMinimalPartition (n + 1))⟩, ?_⟩, ?_⟩
      · intro x
        let y : Fin n → ℝ := fun j ↦ x j.castSucc / 2
        let t : ℝ := x (Fin.last n)
        let k : ℤ := ⌊t / 2⌋
        have hk1 : 2 * (k : ℝ) ≤ t := by
          have := Int.floor_le (t / 2)
          linarith
        have hk2 : t < 2 * (k : ℝ) + 2 := by
          have := Int.lt_floor_add_one (t / 2)
          linarith
        by_cases hmod : k % 2 = 0
        · let m : ℤ := k / 2
          have hkm : k = 2 * m := by omega
          obtain ⟨R, hRP₀, hyR⟩ := hP₀_unp.1.2 y
          refine ⟨snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ)) (4 * (m : ℝ) + 2)
            (by linarith), Or.inl ⟨R, hRP₀, m, rfl⟩, ?_⟩
          rw [mem_boxIcc_snocBox_iff]
          refine ⟨(mem_boxIcc_scaleBox_iff (by norm_num) R (Fin.init x)).mpr hyR, ?_, ?_⟩
          · have hcast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hkm
            dsimp [t] at hk1; linarith
          · have hcast : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hkm
            dsimp [t] at hk2; linarith
        · let m : ℤ := (k + 1) / 2
          have hkm : k = 2 * m - 1 := by omega
          obtain ⟨R, hRQ₀, hyR⟩ := hQ₀_unp.1.2 y
          refine ⟨snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ) - 2) (4 * (m : ℝ))
            (by linarith), Or.inr ⟨R, hRQ₀, m, rfl⟩, ?_⟩
          rw [mem_boxIcc_snocBox_iff]
          refine ⟨(mem_boxIcc_scaleBox_iff (by norm_num) R (Fin.init x)).mpr hyR, ?_, ?_⟩
          · have hcast : (k : ℝ) = 2 * (m : ℝ) - 1 := by exact_mod_cast hkm
            dsimp [t] at hk1; linarith
          · have hcast : (k : ℝ) = 2 * (m : ℝ) - 1 := by exact_mod_cast hkm
            dsimp [t] at hk2; linarith
      · intro B₁ hB₁ B₂ hB₂ hne
        change Disjoint (Box.Ioo B₁) (Box.Ioo B₂)
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        change B₁ ∈ evenCoordMinimalPartition (n + 1) at hB₁
        change B₂ ∈ evenCoordMinimalPartition (n + 1) at hB₂
        rw [evenCoordMinimalPartition_succ] at hB₁ hB₂
        rcases hB₁ with ⟨R₁, hR₁, m₁, rfl⟩ | ⟨R₁, hR₁, m₁, rfl⟩ <;>
        rcases hB₂ with ⟨R₂, hR₂, m₂, rfl⟩ | ⟨R₂, hR₂, m₂, rfl⟩
        · rw [mem_boxIoo_snocBox_iff] at hx₁ hx₂
          have hlt₁ : (4 * m₁ : ℤ) < 4 * m₂ + 2 := by
            exact_mod_cast (show 4 * (m₁ : ℝ) < 4 * (m₂ : ℝ) + 2 by linarith)
          have hlt₂ : (4 * m₂ : ℤ) < 4 * m₁ + 2 := by
            exact_mod_cast (show 4 * (m₂ : ℝ) < 4 * (m₁ : ℝ) + 2 by linarith)
          have hm : m₁ = m₂ := by omega
          subst hm
          have hRne : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
          exact Set.disjoint_left.mp (hP₀_unp.2 hR₁ hR₂ hRne)
            ((mem_boxIoo_scaleBox_iff (by norm_num) R₁ (Fin.init x)).mp hx₁.1)
            ((mem_boxIoo_scaleBox_iff (by norm_num) R₂ (Fin.init x)).mp hx₂.1)
        · rw [mem_boxIoo_snocBox_iff] at hx₁ hx₂
          have hlt₁ : (4 * m₁ : ℤ) < 4 * m₂ := by
            exact_mod_cast (show 4 * (m₁ : ℝ) < 4 * (m₂ : ℝ) by linarith)
          have hlt₂ : (4 * m₂ - 2 : ℤ) < 4 * m₁ + 2 := by
            exact_mod_cast (show 4 * (m₂ : ℝ) - 2 < 4 * (m₁ : ℝ) + 2 by linarith)
          omega
        · rw [mem_boxIoo_snocBox_iff] at hx₁ hx₂
          have hlt₁ : (4 * m₂ : ℤ) < 4 * m₁ := by
            exact_mod_cast (show 4 * (m₂ : ℝ) < 4 * (m₁ : ℝ) by linarith)
          have hlt₂ : (4 * m₁ - 2 : ℤ) < 4 * m₂ + 2 := by
            exact_mod_cast (show 4 * (m₁ : ℝ) - 2 < 4 * (m₂ : ℝ) + 2 by linarith)
          omega
        · rw [mem_boxIoo_snocBox_iff] at hx₁ hx₂
          have hlt₁ : (4 * m₁ - 2 : ℤ) < 4 * m₂ := by
            exact_mod_cast (show 4 * (m₁ : ℝ) - 2 < 4 * (m₂ : ℝ) by linarith)
          have hlt₂ : (4 * m₂ - 2 : ℤ) < 4 * m₁ := by
            exact_mod_cast (show 4 * (m₂ : ℝ) - 2 < 4 * (m₁ : ℝ) by linarith)
          have hm : m₁ = m₂ := by omega
          subst hm
          have hRne : R₁ ≠ R₂ := fun h ↦ hne (by rw [h])
          exact Set.disjoint_left.mp (hQ₀_unp.2 hR₁ hR₂ hRne)
            ((mem_boxIoo_scaleBox_iff (by norm_num) R₁ (Fin.init x)).mp hx₁.1)
            ((mem_boxIoo_scaleBox_iff (by norm_num) R₂ (Fin.init x)).mp hx₂.1)
    rw [isMinimalRegulated_def, isGammaRegulated_def]
    refine ⟨hP_reg, fun x ↦ ?_⟩
    let y : Fin n → ℝ := fun j ↦ x j.castSucc / 2
    let A₁ : Set (Box (Fin (n + 1))) :=
      {B ∈ containingBoxes P x |
        ∃ R ∈ P₀, ∃ m : ℤ,
          B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ)) (4 * (m : ℝ) + 2) (by linarith)}
    let A₂ : Set (Box (Fin (n + 1))) :=
      {B ∈ containingBoxes P x |
        ∃ R ∈ Q₀, ∃ m : ℤ,
          B = snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ) - 2) (4 * (m : ℝ)) (by linarith)}
    have hUnion : containingBoxes P x = A₁ ∪ A₂ := by
      ext B
      simp only [Set.mem_union, A₁, A₂, Set.mem_ofPred_eq, mem_containingBoxes_iff]
      constructor
      · intro ⟨hBP, hxB⟩
        have hBP' : B ∈ evenCoordMinimalPartition (n + 1) := hBP
        rw [evenCoordMinimalPartition_succ] at hBP'
        rcases hBP' with h1 | h2
        · exact Or.inl ⟨⟨hBP, hxB⟩, h1⟩
        · exact Or.inr ⟨⟨hBP, hxB⟩, h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    let f : Box (Fin (n + 1)) → Box (Fin n) :=
      fun B ↦ scaleBox (1 / 2) (by norm_num) (initBox B)
    have hP₀_fin : (containingBoxes P₀ y).Finite := by
      obtain ⟨d, hd⟩ := hP₀_unp.1.1
      exact (finite_and_ncard_le_two_pow_containingBoxes hd hP₀_unp.2 y).1
    have hQ₀_fin : (containingBoxes Q₀ y).Finite := by
      obtain ⟨d, hd⟩ := hQ₀_unp.1.1
      exact (finite_and_ncard_le_two_pow_containingBoxes hd hQ₀_unp.2 y).1
    have hA₁_card : A₁.ncard ≤ partitionNum P₀ y := by
      rw [partitionNum_def]
      refine Set.ncard_le_ncard_of_injOn f ?_ ?_ hP₀_fin
      · rintro B ⟨hBx, R, hRP₀, m, rfl⟩
        have hxB := (mem_containingBoxes_iff.mp hBx).2
        have hfB : f (snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ)) (4 * (m : ℝ) + 2)
            (by linarith)) = R := half_initBox_snoc_double R _ _ _
        rw [hfB, mem_containingBoxes_iff]
        refine ⟨hRP₀, ?_⟩
        rw [mem_boxIcc_snocBox_iff, mem_boxIcc_scaleBox_iff] at hxB
        exact hxB.1
      · rintro B₁ ⟨hBx₁, R₁, -, m₁, rfl⟩ B₂ ⟨hBx₂, R₂, -, m₂, rfl⟩ hfEq
        have hx₁ := (mem_containingBoxes_iff.mp hBx₁).2
        have hx₂ := (mem_containingBoxes_iff.mp hBx₂).2
        simp only [f, half_initBox_snoc_double] at hfEq
        subst hfEq
        rw [mem_boxIcc_snocBox_iff] at hx₁ hx₂
        have h1 : (4 * m₁ : ℤ) ≤ 4 * m₂ + 2 := by
          exact_mod_cast (show 4 * (m₁ : ℝ) ≤ 4 * (m₂ : ℝ) + 2 by linarith)
        have h2 : (4 * m₂ : ℤ) ≤ 4 * m₁ + 2 := by
          exact_mod_cast (show 4 * (m₂ : ℝ) ≤ 4 * (m₁ : ℝ) + 2 by linarith)
        have hm : m₁ = m₂ := by omega
        subst hm
        rfl
    have hA₂_card : A₂.ncard ≤ partitionNum Q₀ y := by
      rw [partitionNum_def]
      refine Set.ncard_le_ncard_of_injOn f ?_ ?_ hQ₀_fin
      · rintro B ⟨hBx, R, hRQ₀, m, rfl⟩
        have hxB := (mem_containingBoxes_iff.mp hBx).2
        have hfB : f (snocBox (scaleBox 2 (by norm_num) R) (4 * (m : ℝ) - 2) (4 * (m : ℝ))
            (by linarith)) = R := half_initBox_snoc_double R _ _ _
        rw [hfB, mem_containingBoxes_iff]
        refine ⟨hRQ₀, ?_⟩
        rw [mem_boxIcc_snocBox_iff, mem_boxIcc_scaleBox_iff] at hxB
        exact hxB.1
      · rintro B₁ ⟨hBx₁, R₁, -, m₁, rfl⟩ B₂ ⟨hBx₂, R₂, -, m₂, rfl⟩ hfEq
        have hx₁ := (mem_containingBoxes_iff.mp hBx₁).2
        have hx₂ := (mem_containingBoxes_iff.mp hBx₂).2
        simp only [f, half_initBox_snoc_double] at hfEq
        subst hfEq
        rw [mem_boxIcc_snocBox_iff] at hx₁ hx₂
        have h1 : (4 * m₁ - 2 : ℤ) ≤ 4 * m₂ := by
          exact_mod_cast (show 4 * (m₁ : ℝ) - 2 ≤ 4 * (m₂ : ℝ) by linarith)
        have h2 : (4 * m₂ - 2 : ℤ) ≤ 4 * m₁ := by
          exact_mod_cast (show 4 * (m₂ : ℝ) - 2 ≤ 4 * (m₁ : ℝ) by linarith)
        have hm : m₁ = m₂ := by omega
        subst hm
        rfl
    have hP₀_eq : partitionNum P₀ y = boundaryRank P₀ y + 1 :=
      partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hP₀_min y
    have hQ₀_eq : partitionNum Q₀ y = boundaryRank Q₀ y + 1 :=
      partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated hQ₀_min y
    have hsum_rank : boundaryRank P₀ y + boundaryRank Q₀ y ≤ n := by
      rw [boundaryRank_def, boundaryRank_def,
        ← Finset.card_union_of_disjoint (hPQ_disj y)]
      simpa using Finset.card_le_univ (boundaryVecs P₀ y ∪ boundaryVecs Q₀ y)
    rw [partitionNum_def, hUnion]
    have hle_union : (A₁ ∪ A₂).ncard ≤ A₁.ncard + A₂.ncard := Set.ncard_union_le A₁ A₂
    omega

/-- For every dimension `n`, there exist orthogonal minimal regulated partitions of
$\mathbb{R}^n$. -/
theorem exists_orthogonal_minimal_regulated (n : ℕ) :
    ∃ P Q : Set (Box (Fin n)),
      IsMinimalRegulated P ∧ IsMinimalRegulated Q ∧ IsOrthogonalRegulated P Q := by
  refine ⟨evenCoordMinimalPartition n, shiftPartition (fun _ ↦ 1) (evenCoordMinimalPartition n),
    isMinimalRegulated_evenCoordMinimalPartition n,
    isMinimalRegulated_shiftPartition_const 1 (isMinimalRegulated_evenCoordMinimalPartition n),
    isOrthogonalRegulated_shift_one_of_hasEvenCoords
      (isRegulatedPartition_of_isMinimalRegulated (isMinimalRegulated_evenCoordMinimalPartition n))
      (hasEvenCoords_evenCoordMinimalPartition n)⟩

/-- For every dimension `n`, there exists a minimal regulated partition of $\mathbb{R}^n$. -/
theorem exists_minimal_regulated (n : ℕ) :
    ∃ P : Set (Box (Fin n)), IsMinimalRegulated P := by
  obtain ⟨P, -, hP, -, -⟩ := exists_orthogonal_minimal_regulated n
  exact ⟨P, hP⟩

end OrthogonalMinimalRn

/-! ### 4. Orthogonal Minimal Regulated Partitions of $\mathbb{Z}^n$ -/

section OrthogonalMinimalZn

variable {n : ℕ}

/-- Translate an integer rectangle `R : GenIntRect n` by an integer vector `v : Fin n → ℤ`. -/
def shiftIntRect (v : Fin n → ℤ) (R : GenIntRect n) : GenIntRect n where
  lower := fun i ↦ R.lower i + v i
  upper := fun i ↦ R.upper i + v i
  le := fun i ↦ Int.add_le_add_right (R.le i) (v i)

lemma shiftIntRect_def (v : Fin n → ℤ) (R : GenIntRect n) :
    shiftIntRect v R =
      ⟨fun i ↦ R.lower i + v i, fun i ↦ R.upper i + v i,
        fun i ↦ Int.add_le_add_right (R.le i) (v i)⟩ := by
  rfl

@[simp] lemma shiftIntRect_lower (v : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (shiftIntRect v R).lower i = R.lower i + v i := by
  rfl

@[simp] lemma shiftIntRect_upper (v : Fin n → ℤ) (R : GenIntRect n) (i : Fin n) :
    (shiftIntRect v R).upper i = R.upper i + v i := by
  rfl

private noncomputable def intRectOfEvenBox (R : Box (Fin n)) : GenIntRect n where
  lower := fun i ↦ ⌊R.lower i⌋
  upper := fun i ↦ max ⌊R.lower i⌋ (⌊R.upper i⌋ - 1)
  le := fun _ ↦ le_max_left _ _

private lemma intRectCube_intRectOfEvenBox {R : Box (Fin n)}
    (hR : ∀ i : Fin n, ∃ a b : ℤ, R.lower i = 2 * (a : ℝ) ∧ R.upper i = 2 * (b : ℝ)) :
    intRectCube (intRectOfEvenBox R) = shiftBox (fun _ ↦ -(1 / 2 : ℝ)) R := by
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨a, -, ha, -⟩ := hR i
    have hfl : ⌊R.lower i⌋ = 2 * a := by
      have : R.lower i = ((2 * a : ℤ) : ℝ) := by push_cast; exact ha
      rw [this, Int.floor_intCast]
    simp only [intRectCube_lower, intRectOfEvenBox, shiftBox_lower]
    rw [hfl, ha]
    push_cast; ring
  · obtain ⟨a, b, ha, hb⟩ := hR i
    have hfla : ⌊R.lower i⌋ = 2 * a := by
      have : R.lower i = ((2 * a : ℤ) : ℝ) := by push_cast; exact ha
      rw [this, Int.floor_intCast]
    have hflb : ⌊R.upper i⌋ = 2 * b := by
      have : R.upper i = ((2 * b : ℤ) : ℝ) := by push_cast; exact hb
      rw [this, Int.floor_intCast]
    have hab : 2 * a ≤ 2 * b - 1 := by
      have hlt : (2 * a : ℤ) < 2 * b := by
        exact_mod_cast (show 2 * (a : ℝ) < 2 * (b : ℝ) by linarith [R.lower_lt_upper i])
      omega
    simp only [intRectCube_upper, intRectOfEvenBox, shiftBox_upper]
    rw [hfla, hflb, max_eq_right hab, hb]
    push_cast; ring

private lemma intRectCube_shiftIntRect_one (R : GenIntRect n) :
    intRectCube (shiftIntRect (fun _ ↦ 1) R) = shiftBox (fun _ ↦ 1) (intRectCube R) := by
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [intRectCube_lower, shiftIntRect_lower, shiftBox_lower]; push_cast; ring
  · simp only [intRectCube_upper, shiftIntRect_upper, shiftBox_upper]; push_cast; ring

private lemma isIntRectPartition_of_isRegulatedPartition_induced {P : Set (GenIntRect n)}
    (hP : IsRegulatedPartition (inducedRealPartition P)) :
    IsIntRectPartition P := by
  rw [isRegulatedPartition_def, isRegulatedCover_def, inducedRealPartition_def] at hP
  rw [isIntRectPartition_def]
  constructor
  · intro x
    let y : Fin n → ℝ := fun i ↦ (x i : ℝ)
    obtain ⟨_, ⟨R, hRP, rfl⟩, hyR⟩ := hP.1.2 y
    refine ⟨R, hRP, GenIntRect.mem_toSet.mpr fun i ↦ ?_⟩
    have hb := mem_boxIcc_iff.mp hyR i
    simp only [intRectCube_lower, intRectCube_upper, y] at hb
    have h1 : (R.lower i : ℤ) - 1 < x i := by
      exact_mod_cast (show (R.lower i : ℝ) - 1 < (x i : ℝ) by linarith)
    have h2 : x i < (R.upper i : ℤ) + 1 := by
      exact_mod_cast (show (x i : ℝ) < (R.upper i : ℝ) + 1 by linarith)
    omega
  · intro R₁ hR₁ R₂ hR₂ hne
    change Disjoint R₁.toSet R₂.toSet
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    let y : Fin n → ℝ := fun i ↦ (x i : ℝ)
    have hy₁ : y ∈ Box.Ioo (intRectCube R₁) := mem_boxIoo_iff.mpr fun i ↦ by
      have h := GenIntRect.mem_toSet.mp hx₁ i
      have hlo : (R₁.lower i : ℝ) ≤ (x i : ℝ) := Int.cast_le.mpr h.1
      have hup : (x i : ℝ) ≤ (R₁.upper i : ℝ) := Int.cast_le.mpr h.2
      simp only [intRectCube_lower, intRectCube_upper, y]
      constructor <;> linarith
    have hy₂ : y ∈ Box.Ioo (intRectCube R₂) := mem_boxIoo_iff.mpr fun i ↦ by
      have h := GenIntRect.mem_toSet.mp hx₂ i
      have hlo : (R₂.lower i : ℝ) ≤ (x i : ℝ) := Int.cast_le.mpr h.1
      have hup : (x i : ℝ) ≤ (R₂.upper i : ℝ) := Int.cast_le.mpr h.2
      simp only [intRectCube_lower, intRectCube_upper, y]
      constructor <;> linarith
    have hcne : intRectCube R₁ ≠ intRectCube R₂ := fun h ↦ hne (intRectCube_injective h)
    exact Set.disjoint_left.mp
      (hP.2 ⟨R₁, hR₁, rfl⟩ ⟨R₂, hR₂, rfl⟩ hcne) hy₁ hy₂

/-- For every dimension `n`, there exist orthogonal minimal regulated partitions of
$\mathbb{Z}^n$. -/
theorem exists_orthogonal_minimal_regulated_int (n : ℕ) :
    ∃ P Q : Set (GenIntRect n),
      IsMinimalRegulatedInt P ∧ IsMinimalRegulatedInt Q ∧ IsOrthogonalRegulatedInt P Q := by
  let E := evenCoordMinimalPartition n
  have hE_even : HasEvenCoords E := hasEvenCoords_evenCoordMinimalPartition n
  have hE_min : IsMinimalRegulated E := isMinimalRegulated_evenCoordMinimalPartition n
  let P : Set (GenIntRect n) := intRectOfEvenBox '' E
  let Q : Set (GenIntRect n) := shiftIntRect (fun _ ↦ 1) '' P
  have hindP : inducedRealPartition P = shiftPartition (fun _ ↦ -(1 / 2 : ℝ)) E := by
    rw [inducedRealPartition_def, shiftPartition_def]
    ext B
    simp only [Set.mem_image, P]
    constructor
    · rintro ⟨_, ⟨R, hRE, rfl⟩, rfl⟩
      exact ⟨R, hRE, (intRectCube_intRectOfEvenBox (hE_even R hRE)).symm⟩
    · rintro ⟨R, hRE, rfl⟩
      exact ⟨intRectOfEvenBox R, ⟨R, hRE, rfl⟩, intRectCube_intRectOfEvenBox (hE_even R hRE)⟩
  have hindQ : inducedRealPartition Q = shiftPartition (fun _ ↦ 1) (inducedRealPartition P) := by
    rw [inducedRealPartition_def, inducedRealPartition_def, shiftPartition_def]
    ext B
    simp only [Set.mem_image, Q]
    constructor
    · rintro ⟨_, ⟨R, hRP, rfl⟩, rfl⟩
      exact ⟨intRectCube R, ⟨R, hRP, rfl⟩, (intRectCube_shiftIntRect_one R).symm⟩
    · rintro ⟨_, ⟨R, hRP, rfl⟩, rfl⟩
      exact ⟨shiftIntRect (fun _ ↦ 1) R, ⟨R, hRP, rfl⟩, intRectCube_shiftIntRect_one R⟩
  have hshift_comm : shiftPartition (fun _ ↦ 1) (shiftPartition (fun _ ↦ -(1 / 2 : ℝ)) E) =
      shiftPartition (fun _ ↦ -(1 / 2 : ℝ)) (shiftPartition (fun _ ↦ 1) E) := by
    ext B
    simp only [mem_shiftPartition_iff]
    constructor
    · rintro ⟨_, ⟨R, hRE, rfl⟩, rfl⟩
      refine ⟨shiftBox (fun _ ↦ 1) R, ⟨R, hRE, rfl⟩, ?_⟩
      refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_) <;> simp <;> ring
    · rintro ⟨_, ⟨R, hRE, rfl⟩, rfl⟩
      refine ⟨shiftBox (fun _ ↦ -(1 / 2 : ℝ)) R, ⟨R, hRE, rfl⟩, ?_⟩
      refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_) <;> simp <;> ring
  have hindP_min : IsMinimalRegulated (inducedRealPartition P) := by
    rw [hindP]
    exact isMinimalRegulated_shiftPartition_const (-(1 / 2 : ℝ)) hE_min
  have hindQ_min : IsMinimalRegulated (inducedRealPartition Q) := by
    rw [hindQ]
    exact isMinimalRegulated_shiftPartition_const 1 hindP_min
  have hP_int : IsIntRectPartition P :=
    isIntRectPartition_of_isRegulatedPartition_induced
      (isRegulatedPartition_of_isMinimalRegulated hindP_min)
  have hQ_int : IsIntRectPartition Q :=
    isIntRectPartition_of_isRegulatedPartition_induced
      (isRegulatedPartition_of_isMinimalRegulated hindQ_min)
  have hPQ_orth : IsOrthogonalRegulated (inducedRealPartition P) (inducedRealPartition Q) := by
    rw [hindQ, hindP, hshift_comm]
    exact isOrthogonalRegulated_shiftPartition_const (-(1 / 2 : ℝ))
      (isOrthogonalRegulated_shift_one_of_hasEvenCoords
        (isRegulatedPartition_of_isMinimalRegulated hE_min) hE_even)
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [isMinimalRegulatedInt_def, isGammaRegulatedInt_def, ← isMinimalRegulated_def]
    exact ⟨hP_int, hindP_min⟩
  · rw [isMinimalRegulatedInt_def, isGammaRegulatedInt_def, ← isMinimalRegulated_def]
    exact ⟨hQ_int, hindQ_min⟩
  · rw [isOrthogonalRegulatedInt_def]
    exact ⟨hP_int, hQ_int, hPQ_orth⟩

/-- For every dimension `n`, there exists a minimal regulated partition of $\mathbb{Z}^n$. -/
theorem exists_minimal_regulated_int (n : ℕ) :
    ∃ P : Set (GenIntRect n), IsMinimalRegulatedInt P := by
  obtain ⟨P, -, hP, -, -⟩ := exists_orthogonal_minimal_regulated_int n
  exact ⟨P, hP⟩

end OrthogonalMinimalZn

end Papers.arxiv_2603_04693
