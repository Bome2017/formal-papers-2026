module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "On the directions occurring
   in lattice-line coverings of the integer plane", arXiv:2608.22550,
   https://arxiv.org/abs/2608.22550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Lattice-Line Coverings

This module defines the foundational objects for *On the directions occurring in lattice-line
coverings of the integer plane* (`arXiv:2608.22550`).

## Main declarations

- `PrimitiveDir`: coprime integer direction vectors `(p, q) ∈ ℤ × ℤ` (`def:direction`).
- `SameDirection`: equivalence of primitive directions up to sign (`def:direction`).
- `dirHom`: the direction homomorphism `φ_d(x, y) = q x - p y` (`eq:phi-def`).
- `dirAngle`: the direction angle map into `AddCircle Real.pi` (`eq:RP-metric`).
- `dist_coe_Ico_pi`: agreement of the `AddCircle Real.pi` metric on `[0, π)` with
  `min |θ₁ - θ₂| (π - |θ₁ - θ₂|)` (`eq:RP-metric`).
- `LatticeLine`, `LatticeLine.lineSet`, `LatticeLine.realLineSet`: lattice lines `ℓ_{d,c}`
  (`def:lline`, `eq:lline-def`).
- `IsCoveringFamily`, `IsValidCoveringFamily`, `realizedDirections`: covering and valid
  families (`def:family`).
- `detDir`: determinant `p₁ q₂ - p₂ q₁` (`eq:Delta-def`).
- `rank2Coset`, `subCoset`, `residueBox`: rank-2 cosets and sub-cosets (`def:Rcoset`,
  `eq:Rsub-def`).

## Source correspondence

- `def:direction`, `eq:phi-def`, `eq:RP-metric`: `PrimitiveDir`, `SameDirection`, `dirHom`,
  `dirAngle`, `dist_coe_Ico_pi`, `dense_coe_image_of_dense_Ico`.
- `def:lline`, `eq:lline-def`: `LatticeLine`, `LatticeLine.lineSet`, `LatticeLine.realLineSet`.
- `def:family`: `IsCoveringFamily`, `IsValidCoveringFamily`, `realizedDirections`.
- `eq:Delta-def`: `detDir`, `detDir_ne_zero_iff`.
- `def:Rcoset`, `eq:Rcoset-def`, `eq:Rsub-def`: `rank2Coset`, `subCoset`, `residueBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22550

/-- A primitive direction is a pair `(p, q) ∈ ℤ × ℤ` with `Int.gcd p q = 1`. -/
@[ext]
structure PrimitiveDir where
  /-- First coordinate of the direction vector. -/
  p : ℤ
  /-- Second coordinate of the direction vector. -/
  q : ℤ
  /-- Coprimality of the two coordinates. -/
  coprime : Int.gcd p q = 1

/-- Negation on primitive directions reverses `(p, q)` to `(-p, -q)`. -/
instance instNegPrimitiveDir : Neg PrimitiveDir where
  neg d := ⟨-d.p, -d.q, by simp [d.coprime]⟩

@[simp]
theorem PrimitiveDir.neg_p (d : PrimitiveDir) : (-d).p = -d.p := rfl

@[simp]
theorem PrimitiveDir.neg_q (d : PrimitiveDir) : (-d).q = -d.q := rfl

@[simp]
theorem PrimitiveDir.neg_neg (d : PrimitiveDir) : -(-d) = d := by
  ext <;> simp

theorem PrimitiveDir.ne_zero (d : PrimitiveDir) : d.p ≠ 0 ∨ d.q ≠ 0 := by
  by_contra! h
  have hc := d.coprime
  simp [h.1, h.2] at hc

theorem PrimitiveDir.isCoprime (d : PrimitiveDir) : IsCoprime d.p d.q :=
  Int.isCoprime_iff_gcd_eq_one.mpr d.coprime

/-- Two primitive directions represent the same unoriented line direction iff they agree up to
sign. -/
def SameDirection (d₁ d₂ : PrimitiveDir) : Prop :=
  d₂ = d₁ ∨ d₂ = -d₁

theorem sameDirection_def (d₁ d₂ : PrimitiveDir) :
    SameDirection d₁ d₂ = (d₂ = d₁ ∨ d₂ = -d₁) := by rfl

theorem sameDirection_iff (d₁ d₂ : PrimitiveDir) :
    SameDirection d₁ d₂ ↔ d₂ = d₁ ∨ d₂ = -d₁ := by rfl

theorem sameDirection_refl (d : PrimitiveDir) : SameDirection d d :=
  Or.inl rfl

theorem sameDirection_symm {d₁ d₂ : PrimitiveDir} (h : SameDirection d₁ d₂) :
    SameDirection d₂ d₁ := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simp)

theorem sameDirection_comm {d₁ d₂ : PrimitiveDir} :
    SameDirection d₁ d₂ ↔ SameDirection d₂ d₁ :=
  ⟨sameDirection_symm, sameDirection_symm⟩

theorem sameDirection_trans {d₁ d₂ d₃ : PrimitiveDir}
    (h₁₂ : SameDirection d₁ d₂) (h₂₃ : SameDirection d₂ d₃) :
    SameDirection d₁ d₃ := by
  rcases h₁₂ with rfl | rfl <;> rcases h₂₃ with rfl | rfl <;> simp [SameDirection]

@[simp]
theorem sameDirection_neg_left (d₁ d₂ : PrimitiveDir) :
    SameDirection (-d₁) d₂ ↔ SameDirection d₁ d₂ := by
  simp [SameDirection, or_comm]

@[simp]
theorem sameDirection_neg_right (d₁ d₂ : PrimitiveDir) :
    SameDirection d₁ (-d₂) ↔ SameDirection d₁ d₂ := by
  constructor
  · rintro (h | h)
    · right
      have := congrArg Neg.neg h
      simpa using this
    · left
      have := congrArg Neg.neg h
      simpa using this
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (by simp)

/-- The direction homomorphism `φ_d(x, y) = q x - p y` from `ℤ × ℤ` to `ℤ`. -/
def dirHom (d : PrimitiveDir) : ℤ × ℤ →+ ℤ where
  toFun z := d.q * z.1 - d.p * z.2
  map_zero' := by simp
  map_add' z₁ z₂ := by simp only [Prod.fst_add, Prod.snd_add]; ring

theorem dirHom_apply (d : PrimitiveDir) (z : ℤ × ℤ) :
    dirHom d z = d.q * z.1 - d.p * z.2 := by rfl

@[simp]
theorem dirHom_neg (d : PrimitiveDir) (z : ℤ × ℤ) :
    dirHom (-d) z = -dirHom d z := by
  simp only [dirHom_apply, PrimitiveDir.neg_p, PrimitiveDir.neg_q]
  ring

@[simp]
theorem dirHom_ker_neg (d : PrimitiveDir) :
    AddMonoidHom.ker (dirHom (-d)) = AddMonoidHom.ker (dirHom d) := by
  ext z
  simp

/-- The direction homomorphism `φ_d` is surjective onto `ℤ`. -/
theorem dirHom_surjective (d : PrimitiveDir) : Function.Surjective (dirHom d) := by
  intro c
  refine ⟨(c * Int.gcdB d.p d.q, -(c * Int.gcdA d.p d.q)), ?_⟩
  have hbez : d.p * Int.gcdA d.p d.q + d.q * Int.gcdB d.p d.q = 1 := by
    have h := Int.gcd_eq_gcd_ab d.p d.q
    rw [d.coprime] at h
    simpa using h.symm
  simp only [dirHom_apply]
  calc d.q * (c * Int.gcdB d.p d.q) - d.p * -(c * Int.gcdA d.p d.q)
      = c * (d.p * Int.gcdA d.p d.q + d.q * Int.gcdB d.p d.q) := by ring
    _ = c := by rw [hbez, mul_one]

/-- Raw angle in `AddCircle Real.pi` associated to an integer vector `(p, q)`. -/
noncomputable def rawDirAngle (p q : ℤ) : AddCircle Real.pi :=
  if p = 0 then ((Real.pi / 2 : ℝ) : AddCircle Real.pi)
  else ((Real.arctan ((q : ℝ) / (p : ℝ)) : ℝ) : AddCircle Real.pi)

theorem rawDirAngle_def (p q : ℤ) :
    rawDirAngle p q =
      if p = 0 then ((Real.pi / 2 : ℝ) : AddCircle Real.pi)
      else ((Real.arctan ((q : ℝ) / (p : ℝ)) : ℝ) : AddCircle Real.pi) := by rfl

theorem rawDirAngle_zero (q : ℤ) :
    rawDirAngle 0 q = ((Real.pi / 2 : ℝ) : AddCircle Real.pi) := by
  simp [rawDirAngle_def]

theorem rawDirAngle_of_ne_zero {p : ℤ} (hp : p ≠ 0) (q : ℤ) :
    rawDirAngle p q = ((Real.arctan ((q : ℝ) / (p : ℝ)) : ℝ) : AddCircle Real.pi) := by
  simp [rawDirAngle_def, hp]

@[simp]
theorem rawDirAngle_neg (p q : ℤ) : rawDirAngle (-p) (-q) = rawDirAngle p q := by
  simp only [rawDirAngle_def, neg_eq_zero, Int.cast_neg, neg_div_neg_eq]

/-- The line direction in `ℝ / πℤ` (`AddCircle Real.pi`) associated to a primitive direction. -/
noncomputable def dirAngle (d : PrimitiveDir) : AddCircle Real.pi :=
  rawDirAngle d.p d.q

theorem dirAngle_def (d : PrimitiveDir) : dirAngle d = rawDirAngle d.p d.q := by rfl

theorem dirAngle_of_p_eq_zero {d : PrimitiveDir} (hp : d.p = 0) :
    dirAngle d = ((Real.pi / 2 : ℝ) : AddCircle Real.pi) := by
  rw [dirAngle_def, hp, rawDirAngle_zero]

theorem dirAngle_of_p_ne_zero {d : PrimitiveDir} (hp : d.p ≠ 0) :
    dirAngle d = ((Real.arctan ((d.q : ℝ) / (d.p : ℝ)) : ℝ) : AddCircle Real.pi) := by
  rw [dirAngle_def, rawDirAngle_of_ne_zero hp]

@[simp]
theorem dirAngle_neg (d : PrimitiveDir) : dirAngle (-d) = dirAngle d := by
  simp [dirAngle_def]

private lemma coe_addCircle_pi_eq_iff {x y : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (x : AddCircle Real.pi) = (y : AddCircle Real.pi) ↔ x = y := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hlt : |-x + y| < Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, Real.pi_pos]
    have hk_abs : |(k : ℝ)| * Real.pi < Real.pi := by
      calc |(k : ℝ)| * Real.pi = |(k : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
        _ = |(k : ℝ) * Real.pi| := (abs_mul _ _).symm
        _ = |-x + y| := by rw [hk]
        _ < Real.pi := hlt
    have hk_lt_one : |(k : ℝ)| < 1 := by
      nlinarith [Real.pi_pos]
    have hk_abs_int : |k| < 1 := by exact_mod_cast hk_lt_one
    have hk_zero : k = 0 := by
      rcases lt_trichotomy k 0 with hk1 | rfl | hk2
      · rw [abs_of_neg hk1] at hk_abs_int; omega
      · rfl
      · rw [abs_of_pos hk2] at hk_abs_int; omega
    subst hk_zero
    simp at hk
    linarith
  · rintro rfl
    exact ⟨0, by simp⟩

private lemma coe_addCircle_pi_ne_half_pi {x : ℝ}
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (x : AddCircle Real.pi) ≠ ((Real.pi / 2 : ℝ) : AddCircle Real.pi) := by
  rw [ne_eq, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  rintro ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
    have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this Real.pi_pos.le
    linarith [hx.2, Real.pi_pos]
  · have : (1 : ℤ) ≤ k := by omega
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
    have : Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
    linarith [hx.1, Real.pi_pos]

private lemma primitiveDir_eq_or_neg_of_cross_eq {d₁ d₂ : PrimitiveDir}
    (h : d₁.p * d₂.q = d₂.p * d₁.q) : SameDirection d₁ d₂ := by
  have hdvd₁ : d₁.p ∣ d₂.p := by
    exact d₁.isCoprime.dvd_of_dvd_mul_right ⟨d₂.q, by linarith⟩
  have hdvd₂ : d₂.p ∣ d₁.p := by
    exact d₂.isCoprime.dvd_of_dvd_mul_right ⟨d₁.q, by linarith⟩
  rcases eq_or_ne d₁.p 0 with hp0 | hp0
  · have hq₁ : Int.natAbs d₁.q = 1 := by simpa [hp0] using d₁.coprime
    have hq₁_ne : d₁.q ≠ 0 := by omega
    have hp₂ : d₂.p = 0 := by
      have : d₂.p * d₁.q = 0 := by linear_combination -h + hp0 * d₂.q
      exact (mul_eq_zero.mp this).resolve_right hq₁_ne
    have hq₂ : Int.natAbs d₂.q = 1 := by simpa [hp₂] using d₂.coprime
    rcases Int.natAbs_eq_iff.mp hq₁ with h1 | h1 <;>
      rcases Int.natAbs_eq_iff.mp hq₂ with h2 | h2
    · left; ext <;> simp [hp0, hp₂, h1, h2]
    · right; ext <;> simp [hp0, hp₂, h1, h2]
    · right; ext <;> simp [hp0, hp₂, h1, h2]
    · left; ext <;> simp [hp0, hp₂, h1, h2]
  · rcases Int.associated_iff.mp (associated_of_dvd_dvd hdvd₁ hdvd₂) with hp | hp
    · left
      have hq : d₂.q = d₁.q :=
        mul_left_cancel₀ hp0 (by linear_combination h - hp * d₁.q)
      ext <;> simp [hp, hq]
    · right
      have hq : d₂.q = -d₁.q := by
        refine mul_left_cancel₀ hp0 ?_
        rw [hp] at h ⊢
        linarith
      ext <;> simp [hp, hq]

/-- Two primitive directions have equal angle in `AddCircle Real.pi` iff they agree up to sign. -/
theorem dirAngle_eq_iff (d₁ d₂ : PrimitiveDir) :
    dirAngle d₁ = dirAngle d₂ ↔ SameDirection d₁ d₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [dirAngle_def, rawDirAngle_def] at h
    split_ifs at h with hp₁ hp₂ hp₂
    · have hq₁ : Int.natAbs d₁.q = 1 := by simpa [hp₁] using d₁.coprime
      have hq₂ : Int.natAbs d₂.q = 1 := by simpa [hp₂] using d₂.coprime
      rcases Int.natAbs_eq_iff.mp hq₁ with h1 | h1 <;>
        rcases Int.natAbs_eq_iff.mp hq₂ with h2 | h2
      · left; ext <;> simp [hp₁, hp₂, h1, h2]
      · right; ext <;> simp [hp₁, hp₂, h1, h2]
      · right; ext <;> simp [hp₁, hp₂, h1, h2]
      · left; ext <;> simp [hp₁, hp₂, h1, h2]
    · exfalso
      exact coe_addCircle_pi_ne_half_pi (Real.arctan_mem_Ioo _) h.symm
    · exfalso
      exact coe_addCircle_pi_ne_half_pi (Real.arctan_mem_Ioo _) h
    · have harctan := (coe_addCircle_pi_eq_iff (Real.arctan_mem_Ioo _)
        (Real.arctan_mem_Ioo _)).mp h
      have hdiv := Real.arctan_injective harctan
      have hp₁r : (d₁.p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp₁
      have hp₂r : (d₂.p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp₂
      have hcross_r : (d₁.p : ℝ) * (d₂.q : ℝ) = (d₂.p : ℝ) * (d₁.q : ℝ) := by
        rw [div_eq_div_iff hp₁r hp₂r] at hdiv
        linarith
      have hcross : d₁.p * d₂.q = d₂.p * d₁.q := by exact_mod_cast hcross_r
      exact primitiveDir_eq_or_neg_of_cross_eq hcross
  · rcases h with rfl | rfl
    · rfl
    · exact (dirAngle_neg d₁).symm

/-- For `θ₁, θ₂ ∈ [0, π)`, the metric on `AddCircle Real.pi` agrees with
`min |θ₁ - θ₂| (π - |θ₁ - θ₂|)` (`eq:RP-metric`). -/
theorem dist_coe_Ico_pi {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 Real.pi)
    (h₂ : θ₂ ∈ Set.Ico 0 Real.pi) :
    dist (θ₁ : AddCircle Real.pi) (θ₂ : AddCircle Real.pi) =
      min |θ₁ - θ₂| (Real.pi - |θ₁ - θ₂|) := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  rcases le_or_gt |θ₁ - θ₂| (Real.pi / 2) with hle | hgt
  · have hle' : |θ₁ - θ₂| ≤ |Real.pi| / 2 := by rwa [abs_of_pos Real.pi_pos]
    have hnorm := (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_ne_zero).mpr hle'
    rw [hnorm, min_eq_left (by linarith)]
  · have hlt : |θ₁ - θ₂| < Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    rcases le_or_gt 0 (θ₁ - θ₂) with hpos | hneg
    · have habs : |θ₁ - θ₂| = θ₁ - θ₂ := abs_of_nonneg hpos
      have hsub : ((θ₁ - θ₂ : ℝ) : AddCircle Real.pi) =
          ((θ₁ - θ₂ - Real.pi : ℝ) : AddCircle Real.pi) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨-1, ?_⟩
        rw [zsmul_eq_mul]
        ring
      have habs2 : |θ₁ - θ₂ - Real.pi| ≤ |Real.pi| / 2 := by
        rw [abs_of_pos Real.pi_pos, abs_of_nonpos (by linarith)]
        linarith
      rw [hsub, (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_ne_zero).mpr habs2,
        abs_of_nonpos (by linarith), habs, min_eq_right (by linarith)]
      ring
    · have habs : |θ₁ - θ₂| = -(θ₁ - θ₂) := abs_of_neg hneg
      have hsub : ((θ₁ - θ₂ : ℝ) : AddCircle Real.pi) =
          ((θ₁ - θ₂ + Real.pi : ℝ) : AddCircle Real.pi) := by
        rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨1, ?_⟩
        rw [zsmul_eq_mul]
        ring
      have habs2 : |θ₁ - θ₂ + Real.pi| ≤ |Real.pi| / 2 := by
        rw [abs_of_pos Real.pi_pos, abs_of_nonneg (by linarith)]
        linarith
      rw [hsub, (AddCircle.norm_coe_eq_abs_iff Real.pi Real.pi_ne_zero).mpr habs2,
        abs_of_nonneg (by linarith), habs, min_eq_right (by linarith)]
      ring

private lemma coe_Ico_pi_surjective :
    ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi = Set.univ := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  simpa using AddCircle.coe_image_Ico_eq Real.pi (0 : ℝ)

/-- Since `[0, π) → ℝP¹` is a continuous surjection, the image of a subset dense in `[0, π)` is
dense in `AddCircle Real.pi` (`def:direction`). -/
theorem dense_coe_image_of_dense_Ico {S : Set ℝ}
    (hS : ∀ θ ∈ Set.Ico 0 Real.pi, ∀ ε > 0, ∃ α ∈ S, |α - θ| < ε) :
    Dense (((↑) : ℝ → AddCircle Real.pi) '' S) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hx : x ∈ Set.univ := Set.mem_univ x
  rw [← coe_Ico_pi_surjective] at hx
  rcases hx with ⟨θ, hθ, rfl⟩
  obtain ⟨α, hα, hdist⟩ := hS θ hθ ε hε
  refine ⟨(α : AddCircle Real.pi), ?_, ⟨α, hα, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  refine lt_of_le_of_lt ?_ hdist
  simpa [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples Real.pi) (m := α - θ)

/-- A lattice line `ℓ_{d,c}` specified by a primitive direction `d` and level `c ∈ ℤ`. -/
@[ext]
structure LatticeLine where
  /-- Primitive direction of the line. -/
  d : PrimitiveDir
  /-- Level value `c` in `φ_d(x, y) = c`. -/
  c : ℤ

/-- The integer lattice points on `ℓ_{d,c}` (`eq:lline-def`). -/
def LatticeLine.lineSet (L : LatticeLine) : Set (ℤ × ℤ) :=
  {z | dirHom L.d z = L.c}

/-- The ambient real line in `ℝ × ℝ` corresponding to `ℓ_{d,c}`. -/
def LatticeLine.realLineSet (L : LatticeLine) : Set (ℝ × ℝ) :=
  {z | (L.d.q : ℝ) * z.1 - (L.d.p : ℝ) * z.2 = (L.c : ℝ)}

theorem LatticeLine.mem_lineSet_iff (L : LatticeLine) (z : ℤ × ℤ) :
    z ∈ L.lineSet ↔ L.d.q * z.1 - L.d.p * z.2 = L.c := Iff.rfl

theorem LatticeLine.mem_realLineSet_iff (L : LatticeLine) (z : ℝ × ℝ) :
    z ∈ L.realLineSet ↔ (L.d.q : ℝ) * z.1 - (L.d.p : ℝ) * z.2 = (L.c : ℝ) := Iff.rfl

theorem LatticeLine.coe_mem_realLineSet_iff (L : LatticeLine) (z : ℤ × ℤ) :
    ((z.1 : ℝ), (z.2 : ℝ)) ∈ L.realLineSet ↔ z ∈ L.lineSet := by
  simp only [mem_realLineSet_iff, mem_lineSet_iff]
  exact_mod_cast Iff.rfl

theorem LatticeLine.lineSet_nonempty (L : LatticeLine) : L.lineSet.Nonempty :=
  dirHom_surjective L.d L.c

/-- Every lattice line contains infinitely many lattice points (`def:lline`). -/
theorem LatticeLine.lineSet_infinite (L : LatticeLine) : L.lineSet.Infinite := by
  obtain ⟨z₀, hz₀⟩ := L.lineSet_nonempty
  refine Set.infinite_range_of_injective
    (f := fun k : ℤ ↦ (z₀.1 + k * L.d.p, z₀.2 + k * L.d.q)) ?_ |>.mono ?_
  · intro k₁ k₂ h
    have h₁ : k₁ * L.d.p = k₂ * L.d.p := by
      have := congrArg Prod.fst h
      dsimp at this
      linarith
    have h₂ : k₁ * L.d.q = k₂ * L.d.q := by
      have := congrArg Prod.snd h
      dsimp at this
      linarith
    rcases L.d.ne_zero with hp | hq
    · exact mul_right_cancel₀ hp h₁
    · exact mul_right_cancel₀ hq h₂
  · rintro _ ⟨k, rfl⟩
    rw [mem_lineSet_iff] at hz₀ ⊢
    calc L.d.q * (z₀.1 + k * L.d.p) - L.d.p * (z₀.2 + k * L.d.q)
        = L.d.q * z₀.1 - L.d.p * z₀.2 := by ring
      _ = L.c := hz₀

@[simp]
theorem LatticeLine.lineSet_neg (d : PrimitiveDir) (c : ℤ) :
    (LatticeLine.mk (-d) (-c)).lineSet = (LatticeLine.mk d c).lineSet := by
  ext z
  simp only [mem_lineSet_iff, PrimitiveDir.neg_p, PrimitiveDir.neg_q]
  constructor <;> intro h <;> linarith

@[simp]
theorem LatticeLine.realLineSet_neg (d : PrimitiveDir) (c : ℤ) :
    (LatticeLine.mk (-d) (-c)).realLineSet = (LatticeLine.mk d c).realLineSet := by
  ext z
  simp only [mem_realLineSet_iff, PrimitiveDir.neg_p, PrimitiveDir.neg_q, Int.cast_neg]
  constructor <;> intro h <;> linarith

/-- A covering family is a set `ℱ` of lattice lines whose integer points cover `ℤ × ℤ`
(`def:family`). -/
def IsCoveringFamily (ℱ : Set LatticeLine) : Prop :=
  ∀ z : ℤ × ℤ, ∃ L ∈ ℱ, z ∈ L.lineSet

theorem isCoveringFamily_def (ℱ : Set LatticeLine) :
    IsCoveringFamily ℱ = (∀ z : ℤ × ℤ, ∃ L ∈ ℱ, z ∈ L.lineSet) := by rfl

theorem isCoveringFamily_iff (ℱ : Set LatticeLine) :
    IsCoveringFamily ℱ ↔ ∀ z : ℤ × ℤ, ∃ L ∈ ℱ, z ∈ L.lineSet := by rfl

/-- A covering family is valid if no two lines of distinct direction in `ℱ` share a point of
`ℤ × ℤ` (`def:family`). -/
def IsValidCoveringFamily (ℱ : Set LatticeLine) : Prop :=
  IsCoveringFamily ℱ ∧
    ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, ¬ SameDirection L₁.d L₂.d → Disjoint L₁.lineSet L₂.lineSet

theorem isValidCoveringFamily_def (ℱ : Set LatticeLine) :
    IsValidCoveringFamily ℱ =
      (IsCoveringFamily ℱ ∧
        ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, ¬ SameDirection L₁.d L₂.d → Disjoint L₁.lineSet L₂.lineSet) := by rfl

theorem isValidCoveringFamily_iff (ℱ : Set LatticeLine) :
    IsValidCoveringFamily ℱ ↔
      IsCoveringFamily ℱ ∧
        ∀ L₁ ∈ ℱ, ∀ L₂ ∈ ℱ, ¬ SameDirection L₁.d L₂.d → Disjoint L₁.lineSet L₂.lineSet := by
  rfl

/-- The set of directions in `AddCircle Real.pi` realized by lines in `ℱ`. -/
def realizedDirections (ℱ : Set LatticeLine) : Set (AddCircle Real.pi) :=
  {θ | ∃ L ∈ ℱ, dirAngle L.d = θ}

theorem realizedDirections_def (ℱ : Set LatticeLine) :
    realizedDirections ℱ = {θ | ∃ L ∈ ℱ, dirAngle L.d = θ} := by rfl

@[simp]
theorem mem_realizedDirections_iff (ℱ : Set LatticeLine) (θ : AddCircle Real.pi) :
    θ ∈ realizedDirections ℱ ↔ ∃ L ∈ ℱ, dirAngle L.d = θ := by rfl

/-- Determinant `Δ = p₁ q₂ - p₂ q₁` of two primitive directions (`eq:Delta-def`). -/
def detDir (d₁ d₂ : PrimitiveDir) : ℤ :=
  d₁.p * d₂.q - d₂.p * d₁.q

theorem detDir_def (d₁ d₂ : PrimitiveDir) :
    detDir d₁ d₂ = d₁.p * d₂.q - d₂.p * d₁.q := by rfl

theorem detDir_ne_zero_iff (d₁ d₂ : PrimitiveDir) :
    detDir d₁ d₂ ≠ 0 ↔ ¬ SameDirection d₁ d₂ := by
  rw [ne_eq, not_iff_not]
  refine ⟨fun h ↦ primitiveDir_eq_or_neg_of_cross_eq (by rw [detDir_def] at h; linarith),
    fun h ↦ ?_⟩
  rcases h with rfl | rfl
  · simp [detDir_def]
  · simp [detDir_def]

/-- The rank-2 coset `R(n₁, n₂, x₀, y₀) = {(x, y) ∈ ℤ² : x ≡ x₀ [ZMOD n₁], y ≡ y₀ [ZMOD n₂]}`
(`def:Rcoset`, `eq:Rcoset-def`). -/
def rank2Coset (n₁ n₂ x₀ y₀ : ℤ) : Set (ℤ × ℤ) :=
  {z | z.1 ≡ x₀ [ZMOD n₁] ∧ z.2 ≡ y₀ [ZMOD n₂]}

theorem rank2Coset_def (n₁ n₂ x₀ y₀ : ℤ) :
    rank2Coset n₁ n₂ x₀ y₀ = {z | z.1 ≡ x₀ [ZMOD n₁] ∧ z.2 ≡ y₀ [ZMOD n₂]} := by rfl

@[simp]
theorem mem_rank2Coset_iff (n₁ n₂ x₀ y₀ : ℤ) (z : ℤ × ℤ) :
    z ∈ rank2Coset n₁ n₂ x₀ y₀ ↔ z.1 ≡ x₀ [ZMOD n₁] ∧ z.2 ≡ y₀ [ZMOD n₂] := by rfl

@[simp]
theorem rank2Coset_one_one (x₀ y₀ : ℤ) :
    rank2Coset 1 1 x₀ y₀ = Set.univ := by
  ext ⟨x, y⟩
  simp [Int.modEq_one]

/-- The sub-coset `R_{u₀, w₀}` of `R(n₁, n₂, x₀, y₀)` picked out via internal coordinates
`u ≡ u₀ [ZMOD |s|]`, `w ≡ w₀ [ZMOD |t|]` (`eq:Rsub-def`). -/
def subCoset (n₁ n₂ x₀ y₀ s t u₀ w₀ : ℤ) : Set (ℤ × ℤ) :=
  {z | ∃ u w : ℤ, z.1 = x₀ + n₁ * u ∧ z.2 = y₀ + n₂ * w ∧
    u ≡ u₀ [ZMOD Int.natAbs s] ∧ w ≡ w₀ [ZMOD Int.natAbs t]}

theorem subCoset_def (n₁ n₂ x₀ y₀ s t u₀ w₀ : ℤ) :
    subCoset n₁ n₂ x₀ y₀ s t u₀ w₀ =
      {z | ∃ u w : ℤ, z.1 = x₀ + n₁ * u ∧ z.2 = y₀ + n₂ * w ∧
        u ≡ u₀ [ZMOD Int.natAbs s] ∧ w ≡ w₀ [ZMOD Int.natAbs t]} := by rfl

@[simp]
theorem mem_subCoset_iff (n₁ n₂ x₀ y₀ s t u₀ w₀ : ℤ) (z : ℤ × ℤ) :
    z ∈ subCoset n₁ n₂ x₀ y₀ s t u₀ w₀ ↔
      ∃ u w : ℤ, z.1 = x₀ + n₁ * u ∧ z.2 = y₀ + n₂ * w ∧
        u ≡ u₀ [ZMOD Int.natAbs s] ∧ w ≡ w₀ [ZMOD Int.natAbs t] := by rfl

/-- The finite fundamental box `[0, |s|) × [0, |t|)` indexing the residue classes of `subCoset`. -/
def residueBox (s t : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico 0 |s| ×ˢ Finset.Ico 0 |t|

theorem residueBox_def (s t : ℤ) :
    residueBox s t = Finset.Ico 0 |s| ×ˢ Finset.Ico 0 |t| := by rfl

@[simp]
theorem mem_residueBox_iff (s t : ℤ) (p : ℤ × ℤ) :
    p ∈ residueBox s t ↔ (0 ≤ p.1 ∧ p.1 < |s|) ∧ (0 ≤ p.2 ∧ p.2 < |t|) := by
  simp [residueBox_def, Finset.mem_product, Finset.mem_Ico]

end Papers.arxiv_2608_22550
