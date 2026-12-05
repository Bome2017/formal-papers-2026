module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.BlowUpAction
public import Papers.arxiv_2606_13838.Preliminaries

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Lifts and Factor Actions `widetildeRhoA`, `widetildeRhoB`, `widetildeRho`

This file formalizes the `1`-periodic lifting homomorphisms from `[0, 1]` to `ℝ` and the periodic
extensions `widetildeRhoA`, `widetildeRhoB`, and `widetildeRho` of `blowUpAction` from Alonso–Rivas
(`arXiv:2606.13838`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_13838.iccZeroOne_apply_zero`,
  `Papers.arxiv_2606_13838.iccZeroOne_apply_one`: boundary fixation for `[0, 1] ≃o [0, 1]`.
- `Papers.arxiv_2606_13838.periodicLift0`, `Papers.arxiv_2606_13838.periodicLiftHalf`:
  `1`-periodic lifting group homomorphisms `(Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) →* (ℝ ≃o ℝ)`
  with fundamental domains `[n, n + 1]` and `[n + 1/2, n + 3/2]`.
- `Papers.arxiv_2606_13838.widetildeRhoA`, `Papers.arxiv_2606_13838.widetildeRhoB`,
  `Papers.arxiv_2606_13838.widetildeRho`: periodic blow-up actions of `A`, `B`, and `A ∗ B` on
  `ℝ`, together with faithfulness, integer/half-integer fixation, empty fixed-point interior, and
  pointwise nonnegativity for bi-ordered factors (`le_widetildeRhoA_of_one_lt`,
  `le_widetildeRhoB_of_one_lt`).

## Source correspondence

Corresponds to `Biorders_V6.tex`,
Section 3, Step 2 (lines 497–500):
- Periodic lifts: `periodicLift0`, `periodicLiftHalf`.
- Factor and free-product periodic actions: `widetildeRhoA`, `widetildeRhoB`, `widetildeRho`.

## Formalization Notes

None.
-/

public section

open Function
open scoped Monoid.Coprod

namespace Papers.arxiv_2606_13838

/-! ### General `1`-periodic lifting homomorphisms on `[0, 1]` and `[1/2, 3/2]` -/

section PeriodicLifts

/-- Every order automorphism of `[0, 1]` fixes `0`. -/
theorem iccZeroOne_apply_zero (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    (h ⟨0, le_rfl, zero_le_one⟩ : ℝ) = 0 := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hle : h p₀ ≤ p₀ := by
    have h0 : p₀ ≤ h.symm p₀ := Subtype.mk_le_mk.mpr (h.symm p₀).2.1
    simpa using h.monotone h0
  exact le_antisymm (Subtype.mk_le_mk.mp hle) (h p₀).2.1

/-- Every order automorphism of `[0, 1]` fixes `1`. -/
theorem iccZeroOne_apply_one (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    (h ⟨1, zero_le_one, le_rfl⟩ : ℝ) = 1 := by
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hge : p₁ ≤ h p₁ := by
    have h1 : h.symm p₁ ≤ p₁ := Subtype.mk_le_mk.mpr (h.symm p₁).2.2
    simpa using h.monotone h1
  exact le_antisymm (h p₁).2.2 (Subtype.mk_le_mk.mp hge)

private noncomputable def periodicLift0Fun (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ)

private lemma periodicLift0Fun_fract_lt_one (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) :
    (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) < 1 := by
  have hlt : (⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : Set.Icc (0 : ℝ) 1) <
      ⟨1, zero_le_one, le_rfl⟩ := Subtype.mk_lt_mk.mpr (Int.fract_lt_one x)
  have himg : (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) <
      (h ⟨1, zero_le_one, le_rfl⟩ : ℝ) := Subtype.mk_lt_mk.mp (h.strictMono hlt)
  rwa [iccZeroOne_apply_one h] at himg

private lemma floor_periodicLift0Fun (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ⌊periodicLift0Fun h x⌋ = ⌊x⌋ := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · dsimp only [periodicLift0Fun]
    linarith [(h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).2.1]
  · dsimp only [periodicLift0Fun]
    linarith [periodicLift0Fun_fract_lt_one h x]

private lemma fract_periodicLift0Fun (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Int.fract (periodicLift0Fun h x) =
      (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) := by
  rw [Int.fract, floor_periodicLift0Fun]
  dsimp only [periodicLift0Fun]
  ring

private lemma periodicLift0Fun_one (x : ℝ) : periodicLift0Fun 1 x = x :=
  Int.floor_add_fract x

private lemma periodicLift0Fun_mul (h₁ h₂ : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    periodicLift0Fun (h₁ * h₂) x = periodicLift0Fun h₁ (periodicLift0Fun h₂ x) := by
  have hfl : ⌊periodicLift0Fun h₂ x⌋ = ⌊x⌋ := floor_periodicLift0Fun h₂ x
  have hfr : Int.fract (periodicLift0Fun h₂ x) =
      (h₂ ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) :=
    fract_periodicLift0Fun h₂ x
  have hsub : (⟨Int.fract (periodicLift0Fun h₂ x), Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩ : Set.Icc (0 : ℝ) 1) =
      h₂ ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ := Subtype.ext hfr
  calc
    periodicLift0Fun (h₁ * h₂) x
      = (⌊x⌋ : ℝ) + ((h₁ * h₂) ⟨Int.fract x, Int.fract_nonneg x,
          (Int.fract_lt_one x).le⟩ : ℝ) := rfl
    _ = (⌊periodicLift0Fun h₂ x⌋ : ℝ) +
          (h₁ ⟨Int.fract (periodicLift0Fun h₂ x), Int.fract_nonneg _,
            (Int.fract_lt_one _).le⟩ : ℝ) := by
        rw [hfl, hsub]; rfl
    _ = periodicLift0Fun h₁ (periodicLift0Fun h₂ x) := rfl

private lemma periodicLift0Fun_strictMono (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    StrictMono (periodicLift0Fun h) := by
  intro x y hxy
  have hfl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy.le
  rcases eq_or_lt_of_le hfl with heq | hlt
  · have hfr : Int.fract x < Int.fract y := by
      have hx := Int.floor_add_fract x
      have hy := Int.floor_add_fract y
      rw [heq] at hx
      linarith
    have himg : (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) <
        (h ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩ : ℝ) :=
      Subtype.mk_lt_mk.mp (h.strictMono (Subtype.mk_lt_mk.mpr hfr))
    dsimp only [periodicLift0Fun]
    rw [heq]
    linarith
  · have hle1 : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hx_lt : periodicLift0Fun h x < (⌊x⌋ : ℝ) + 1 := by
      dsimp only [periodicLift0Fun]
      linarith [periodicLift0Fun_fract_lt_one h x]
    have hy_ge : (⌊y⌋ : ℝ) ≤ periodicLift0Fun h y := by
      dsimp only [periodicLift0Fun]
      linarith [(h ⟨Int.fract y, Int.fract_nonneg y, (Int.fract_lt_one y).le⟩).2.1]
    linarith

/-- The `1`-periodic lifting homomorphism `(Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) →* (ℝ ≃o ℝ)`
repeating an order automorphism of `[0, 1]` on `[n, n + 1]` for every `n : ℤ`. -/
noncomputable def periodicLift0 : (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) →* (ℝ ≃o ℝ) where
  toFun h :=
    { toFun := periodicLift0Fun h
      invFun := periodicLift0Fun h.symm
      left_inv x := by
        have h1 : h.symm * h = 1 := DFunLike.ext _ _ fun p ↦ h.symm_apply_apply p
        rw [← periodicLift0Fun_mul, h1, periodicLift0Fun_one]
      right_inv x := by
        have h1 : h * h.symm = 1 := DFunLike.ext _ _ fun p ↦ h.apply_symm_apply p
        rw [← periodicLift0Fun_mul, h1, periodicLift0Fun_one]
      map_rel_iff' := (periodicLift0Fun_strictMono h).le_iff_le }
  map_one' := by ext x; exact periodicLift0Fun_one x
  map_mul' h₁ h₂ := by ext x; exact periodicLift0Fun_mul h₁ h₂ x

/-- Explicit floor-and-fractional-part formula for `periodicLift0 h x`. -/
theorem periodicLift0_apply (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    periodicLift0 h x =
      (⌊x⌋ : ℝ) + (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) := by
  rfl

/-- Symmetry of `periodicLift0` commutes with `.symm`. -/
@[simp]
theorem periodicLift0_symm (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    (periodicLift0 h).symm = periodicLift0 h.symm := by
  rfl

/-- Floor preservation under `periodicLift0`. -/
@[simp]
theorem floor_periodicLift0 (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ⌊periodicLift0 h x⌋ = ⌊x⌋ :=
  floor_periodicLift0Fun h x

/-- Fractional-part formula for `periodicLift0 h x`. -/
@[simp]
theorem fract_periodicLift0 (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    Int.fract (periodicLift0 h x) =
      (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) :=
  fract_periodicLift0Fun h x

/-- Every `periodicLift0 h` displaces points by strictly less than `1`. -/
theorem abs_periodicLift0_sub_lt_one (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |periodicLift0 h x - x| < 1 := by
  rw [periodicLift0_apply, abs_lt]
  have hx := Int.floor_add_fract x
  have h1 : 0 ≤ (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) :=
    (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩).2.1
  have h2 : (h ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ : ℝ) < 1 :=
    periodicLift0Fun_fract_lt_one h x
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

/-- `periodicLift0 h` commutes with right integer translations `x ↦ x + n`. -/
theorem periodicLift0_apply_add_int (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) (n : ℤ) : periodicLift0 h (x + n) = periodicLift0 h x + n := by
  simp only [periodicLift0_apply, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- `periodicLift0 h` commutes with left integer translations `x ↦ n + x`. -/
theorem periodicLift0_apply_int_add (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) : periodicLift0 h (n + x) = n + periodicLift0 h x := by
  rw [add_comm (n : ℝ) x, periodicLift0_apply_add_int, add_comm]

/-- `periodicLift0 h` commutes with integer subtractions `x ↦ x - n`. -/
theorem periodicLift0_apply_sub_int (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) (n : ℤ) : periodicLift0 h (x - n) = periodicLift0 h x - n := by
  simpa [sub_eq_add_neg] using periodicLift0_apply_add_int h x (-n)

/-- `periodicLift0 h` fixes every integer `n : ℤ`. -/
@[simp]
theorem periodicLift0_apply_int (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLift0 h n = n := by
  have hsub : (⟨Int.fract (n : ℝ), Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ :=
    Subtype.ext (Int.fract_intCast n)
  rw [periodicLift0_apply, Int.floor_intCast, hsub, iccZeroOne_apply_zero h, add_zero]

/-- `periodicLift0 h` fixes `0`. -/
@[simp]
theorem periodicLift0_apply_zero (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLift0 h 0 = 0 := by
  simpa using periodicLift0_apply_int h 0

/-- `periodicLift0 h` fixes `1`. -/
@[simp]
theorem periodicLift0_apply_one (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLift0 h 1 = 1 := by
  simpa using periodicLift0_apply_int h 1

/-- Formula for `periodicLift0 h` on `[0, 1]`. -/
theorem periodicLift0_apply_of_mem_unitIcc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    periodicLift0 h x = (h ⟨x, hx⟩ : ℝ) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [periodicLift0_apply_one, iccZeroOne_apply_one h]
  · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hlt⟩
    have hfr : Int.fract x = x := by rw [Int.fract, hfl, Int.cast_zero, sub_zero]
    have hsub : (⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨x, hx⟩ := Subtype.ext hfr
    rw [periodicLift0_apply, hfl, Int.cast_zero, zero_add, hsub]

/-- Formula for `periodicLift0 h` on each closed period `[n, n + 1]`. -/
theorem periodicLift0_apply_of_mem_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    periodicLift0 h x =
      (n : ℝ) + (h ⟨x - n, sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) := by
  have hx01 : x - n ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  calc
    periodicLift0 h x = periodicLift0 h ((n : ℝ) + (x - n)) := by ring_nf
    _ = (n : ℝ) + periodicLift0 h (x - n) := periodicLift0_apply_int_add h n (x - n)
    _ = (n : ℝ) + (h ⟨x - n, hx01.1, hx01.2⟩ : ℝ) := by
      rw [periodicLift0_apply_of_mem_unitIcc h hx01]

/-- If `h` fixes a subset `S ⊆ [0, 1]`, then `periodicLift0 h` fixes its integer translates. -/
theorem periodicLift0_eq_self_of_fixed_on_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    {n : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1))
    (hfix : (h ⟨x - n, sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) = x - n) :
    periodicLift0 h x = x := by
  rw [periodicLift0_apply_of_mem_Icc h n hx, hfix]; ring

/-- `periodicLift0` is an injective group homomorphism. -/
theorem periodicLift0_injective : Injective periodicLift0 := by
  intro h₁ h₂ heq
  ext p
  have hp := DFunLike.congr_fun heq p.1
  rwa [periodicLift0_apply_of_mem_unitIcc h₁ p.2,
    periodicLift0_apply_of_mem_unitIcc h₂ p.2] at hp

/-- `periodicLift0 h` preserves membership in `[n, n + 1]`. -/
theorem periodicLift0_mem_Icc_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) :
    periodicLift0 h x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) ↔ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : periodicLift0 h ((n : ℝ) + 1) = (n : ℝ) + 1 := by
    simpa [Int.cast_add] using periodicLift0_apply_int h (n + 1)
  have hL : (n : ℝ) ≤ periodicLift0 h x ↔ (n : ℝ) ≤ x := by
    simpa [periodicLift0_apply_int] using (periodicLift0 h).le_iff_le (x := (n : ℝ)) (y := x)
  have hR : periodicLift0 h x ≤ (n : ℝ) + 1 ↔ x ≤ (n : ℝ) + 1 := by
    simpa [hn1] using (periodicLift0 h).le_iff_le (x := x) (y := (n : ℝ) + 1)
  simp only [Set.mem_Icc, hL, hR]

/-- `periodicLift0 h` maps `[n, n + 1]` onto `[n, n + 1]`. -/
theorem periodicLift0_image_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLift0 h '' Set.Icc (n : ℝ) ((n : ℝ) + 1) = Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLift0_mem_Icc_iff h n x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLift0 h).symm y, ?_, (periodicLift0 h).apply_symm_apply y⟩
  exact (periodicLift0_mem_Icc_iff h.symm n y).mpr hy

/-- `periodicLift0 h` preserves membership in `(n, n + 1)`. -/
theorem periodicLift0_mem_Ioo_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) :
    periodicLift0 h x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) ↔ x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
  have hn1 : periodicLift0 h ((n : ℝ) + 1) = (n : ℝ) + 1 := by
    simpa [Int.cast_add] using periodicLift0_apply_int h (n + 1)
  have hL : (n : ℝ) < periodicLift0 h x ↔ (n : ℝ) < x := by
    simpa [periodicLift0_apply_int] using (periodicLift0 h).lt_iff_lt (x := (n : ℝ)) (y := x)
  have hR : periodicLift0 h x < (n : ℝ) + 1 ↔ x < (n : ℝ) + 1 := by
    simpa [hn1] using (periodicLift0 h).lt_iff_lt (x := x) (y := (n : ℝ) + 1)
  simp only [Set.mem_Ioo, hL, hR]

/-- `periodicLift0 h` maps `(n, n + 1)` onto `(n, n + 1)`. -/
theorem periodicLift0_image_Ioo (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLift0 h '' Set.Ioo (n : ℝ) ((n : ℝ) + 1) = Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLift0_mem_Ioo_iff h n x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLift0 h).symm y, ?_, (periodicLift0 h).apply_symm_apply y⟩
  exact (periodicLift0_mem_Ioo_iff h.symm n y).mpr hy

/-- `periodicLift0 h` preserves `[0, ∞)`. -/
@[simp]
theorem periodicLift0_nonneg_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 ≤ periodicLift0 h x ↔ 0 ≤ x := by
  simpa [periodicLift0_apply_zero] using (periodicLift0 h).le_iff_le (x := (0 : ℝ)) (y := x)

/-- `periodicLift0 h` preserves `(0, ∞)`. -/
@[simp]
theorem periodicLift0_pos_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 < periodicLift0 h x ↔ 0 < x := by
  simpa [periodicLift0_apply_zero] using (periodicLift0 h).lt_iff_lt (x := (0 : ℝ)) (y := x)

/-- `periodicLift0 h` maps `[0, ∞)` onto `[0, ∞)`. -/
theorem periodicLift0_image_Ici_zero (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLift0 h '' Set.Ici (0 : ℝ) = Set.Ici (0 : ℝ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLift0_nonneg_iff h x).mpr hx, fun hy ↦ ?_⟩
  exact ⟨(periodicLift0 h).symm y, (periodicLift0_nonneg_iff h.symm y).mpr hy,
    (periodicLift0 h).apply_symm_apply y⟩

/-- `periodicLift0 h` preserves `(-∞, 0]`. -/
@[simp]
theorem periodicLift0_nonpos_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    periodicLift0 h x ≤ 0 ↔ x ≤ 0 := by
  simpa [periodicLift0_apply_zero] using (periodicLift0 h).le_iff_le (x := x) (y := (0 : ℝ))

/-- `periodicLift0 h` maps `(-∞, 0]` onto `(-∞, 0]`. -/
theorem periodicLift0_image_Iic_zero (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLift0 h '' Set.Iic (0 : ℝ) = Set.Iic (0 : ℝ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLift0_nonpos_iff h x).mpr hx, fun hy ↦ ?_⟩
  exact ⟨(periodicLift0 h).symm y, (periodicLift0_nonpos_iff h.symm y).mpr hy,
    (periodicLift0 h).apply_symm_apply y⟩

private noncomputable def addHalfOrderIso : ℝ ≃o ℝ where
  toFun x := x + 1 / 2
  invFun x := x - 1 / 2
  left_inv x := by ring
  right_inv x := by ring
  map_rel_iff' := by intro x y; exact add_le_add_iff_right (1 / 2 : ℝ)

/-- The `1`-periodic lifting homomorphism `(Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) →* (ℝ ≃o ℝ)`
repeating an order automorphism of `[0, 1]` on `[n + 1/2, n + 3/2]` for every `n : ℤ`. -/
noncomputable def periodicLiftHalf : (Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) →* (ℝ ≃o ℝ) :=
  (MulAut.conj addHalfOrderIso).toMonoidHom.comp periodicLift0

/-- Conjugation formula for `periodicLiftHalf` in terms of `periodicLift0`. -/
theorem periodicLiftHalf_apply (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    periodicLiftHalf h x = periodicLift0 h (x - 1 / 2) + 1 / 2 := by
  rfl

/-- Definitional unfolding of `periodicLiftHalf` at the function level. -/
theorem periodicLiftHalf_def (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    (periodicLiftHalf h : ℝ → ℝ) = fun x ↦ periodicLift0 h (x - 1 / 2) + 1 / 2 := by
  rfl

/-- Symmetry of `periodicLiftHalf` commutes with `.symm`. -/
@[simp]
theorem periodicLiftHalf_symm (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    (periodicLiftHalf h).symm = periodicLiftHalf h.symm := by
  ext x
  change (periodicLiftHalf h).symm x = periodicLift0 h.symm (x - 1 / 2) + 1 / 2
  apply (periodicLiftHalf h).injective
  rw [OrderIso.apply_symm_apply, periodicLiftHalf_apply]
  have hcancel : periodicLift0 h.symm (x - 1 / 2) + 1 / 2 - 1 / 2 =
      (periodicLift0 h).symm (x - 1 / 2) := by rw [periodicLift0_symm]; ring
  rw [hcancel, OrderIso.apply_symm_apply]
  ring

/-- Every `periodicLiftHalf h` displaces points by strictly less than `1`. -/
theorem abs_periodicLiftHalf_sub_lt_one (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    |periodicLiftHalf h x - x| < 1 := by
  rw [periodicLiftHalf_apply, show periodicLift0 h (x - 1 / 2) + 1 / 2 - x =
    periodicLift0 h (x - 1 / 2) - (x - 1 / 2) by ring]
  exact abs_periodicLift0_sub_lt_one h (x - 1 / 2)

/-- `periodicLiftHalf h` commutes with right integer translations `x ↦ x + n`. -/
theorem periodicLiftHalf_apply_add_int (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) (n : ℤ) : periodicLiftHalf h (x + n) = periodicLiftHalf h x + n := by
  rw [periodicLiftHalf_apply, periodicLiftHalf_apply,
    show x + (n : ℝ) - 1 / 2 = (x - 1 / 2) + n by ring, periodicLift0_apply_add_int]
  ring

/-- `periodicLiftHalf h` commutes with left integer translations `x ↦ n + x`. -/
theorem periodicLiftHalf_apply_int_add (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) : periodicLiftHalf h (n + x) = n + periodicLiftHalf h x := by
  rw [add_comm (n : ℝ) x, periodicLiftHalf_apply_add_int, add_comm]

/-- `periodicLiftHalf h` commutes with integer subtractions `x ↦ x - n`. -/
theorem periodicLiftHalf_apply_sub_int (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (x : ℝ) (n : ℤ) : periodicLiftHalf h (x - n) = periodicLiftHalf h x - n := by
  simpa [sub_eq_add_neg] using periodicLiftHalf_apply_add_int h x (-n)

/-- `periodicLiftHalf h` fixes every half-integer `n + 1/2`. -/
theorem periodicLiftHalf_apply_int_add_half (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) : periodicLiftHalf h ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 / 2 := by
  rw [periodicLiftHalf_apply, add_sub_cancel_right, periodicLift0_apply_int]

/-- `periodicLiftHalf h` fixes `1/2`. -/
theorem periodicLiftHalf_apply_one_half (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLiftHalf h (1 / 2) = 1 / 2 := by
  simpa using periodicLiftHalf_apply_int_add_half h 0

/-- Formula for `periodicLiftHalf h` on each closed period `[n + 1/2, n + 3/2]`. -/
theorem periodicLiftHalf_apply_of_mem_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) {x : ℝ} (hx : x ∈ Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2)) :
    periodicLiftHalf h x = (n : ℝ) + 1 / 2 +
      (h ⟨x - ((n : ℝ) + 1 / 2), sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) := by
  have hx' : x - 1 / 2 ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [periodicLiftHalf_apply, periodicLift0_apply_of_mem_Icc h n hx']
  have hsub : (⟨x - 1 / 2 - n, sub_nonneg.mpr hx'.1, by linarith [hx'.2]⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨x - ((n : ℝ) + 1 / 2), sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ :=
    Subtype.ext (by ring)
  rw [hsub]
  ring

/-- If `h` fixes a shifted point in `[0, 1]`, then `periodicLiftHalf h` fixes its half-integer
translate. -/
theorem periodicLiftHalf_eq_self_of_fixed_on_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    {n : ℤ} {x : ℝ} (hx : x ∈ Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2))
    (hfix : (h ⟨x - ((n : ℝ) + 1 / 2), sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) =
      x - ((n : ℝ) + 1 / 2)) :
    periodicLiftHalf h x = x := by
  rw [periodicLiftHalf_apply_of_mem_Icc h n hx, hfix]; ring

/-- `periodicLiftHalf` is an injective group homomorphism. -/
theorem periodicLiftHalf_injective : Injective periodicLiftHalf :=
  (MulAut.conj addHalfOrderIso).injective.comp periodicLift0_injective

private lemma periodicLiftHalf_apply_add_three_halves
    (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLiftHalf h ((n : ℝ) + 3 / 2) = (n : ℝ) + 3 / 2 := by
  have h1 := periodicLiftHalf_apply_int_add_half h (n + 1)
  have harg : ((n + 1 : ℤ) : ℝ) + 1 / 2 = (n : ℝ) + 3 / 2 := by push_cast; ring
  rwa [harg] at h1

/-- `periodicLiftHalf h` preserves membership in `[n + 1/2, n + 3/2]`. -/
theorem periodicLiftHalf_mem_Icc_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) :
    periodicLiftHalf h x ∈ Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) ↔
      x ∈ Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) := by
  have hL : (n : ℝ) + 1 / 2 ≤ periodicLiftHalf h x ↔ (n : ℝ) + 1 / 2 ≤ x := by
    have hiff := (periodicLiftHalf h).le_iff_le (x := (n : ℝ) + 1 / 2) (y := x)
    rwa [periodicLiftHalf_apply_int_add_half h n] at hiff
  have hR : periodicLiftHalf h x ≤ (n : ℝ) + 3 / 2 ↔ x ≤ (n : ℝ) + 3 / 2 := by
    have hiff := (periodicLiftHalf h).le_iff_le (x := x) (y := (n : ℝ) + 3 / 2)
    rwa [periodicLiftHalf_apply_add_three_halves h n] at hiff
  simp only [Set.mem_Icc, hL, hR]

/-- `periodicLiftHalf h` maps `[n + 1/2, n + 3/2]` onto `[n + 1/2, n + 3/2]`. -/
theorem periodicLiftHalf_image_Icc (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLiftHalf h '' Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) =
      Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLiftHalf_mem_Icc_iff h n x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLiftHalf h).symm y, ?_, (periodicLiftHalf h).apply_symm_apply y⟩
  rw [periodicLiftHalf_symm]
  exact (periodicLiftHalf_mem_Icc_iff h.symm n y).mpr hy

/-- `periodicLiftHalf h` preserves membership in `(n + 1/2, n + 3/2)`. -/
theorem periodicLiftHalf_mem_Ioo_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1)
    (n : ℤ) (x : ℝ) :
    periodicLiftHalf h x ∈ Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) ↔
      x ∈ Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) := by
  have hL : (n : ℝ) + 1 / 2 < periodicLiftHalf h x ↔ (n : ℝ) + 1 / 2 < x := by
    have hiff := (periodicLiftHalf h).lt_iff_lt (x := (n : ℝ) + 1 / 2) (y := x)
    rwa [periodicLiftHalf_apply_int_add_half h n] at hiff
  have hR : periodicLiftHalf h x < (n : ℝ) + 3 / 2 ↔ x < (n : ℝ) + 3 / 2 := by
    have hiff := (periodicLiftHalf h).lt_iff_lt (x := x) (y := (n : ℝ) + 3 / 2)
    rwa [periodicLiftHalf_apply_add_three_halves h n] at hiff
  simp only [Set.mem_Ioo, hL, hR]

/-- `periodicLiftHalf h` maps `(n + 1/2, n + 3/2)` onto `(n + 1/2, n + 3/2)`. -/
theorem periodicLiftHalf_image_Ioo (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (n : ℤ) :
    periodicLiftHalf h '' Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) =
      Set.Ioo ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLiftHalf_mem_Ioo_iff h n x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLiftHalf h).symm y, ?_, (periodicLiftHalf h).apply_symm_apply y⟩
  rw [periodicLiftHalf_symm]
  exact (periodicLiftHalf_mem_Ioo_iff h.symm n y).mpr hy

/-- `periodicLiftHalf h` preserves `[1/2, ∞)`. -/
theorem periodicLiftHalf_ge_half_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    1 / 2 ≤ periodicLiftHalf h x ↔ 1 / 2 ≤ x := by
  have hiff := (periodicLiftHalf h).le_iff_le (x := (1 / 2 : ℝ)) (y := x)
  rwa [periodicLiftHalf_apply_one_half] at hiff

/-- `periodicLiftHalf h` preserves `(1/2, ∞)`. -/
theorem periodicLiftHalf_gt_half_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    1 / 2 < periodicLiftHalf h x ↔ 1 / 2 < x := by
  have hiff := (periodicLiftHalf h).lt_iff_lt (x := (1 / 2 : ℝ)) (y := x)
  rwa [periodicLiftHalf_apply_one_half] at hiff

/-- `periodicLiftHalf h` maps `[1/2, ∞)` onto `[1/2, ∞)`. -/
theorem periodicLiftHalf_image_Ici_half (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLiftHalf h '' Set.Ici (1 / 2 : ℝ) = Set.Ici (1 / 2 : ℝ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLiftHalf_ge_half_iff h x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLiftHalf h).symm y, ?_, (periodicLiftHalf h).apply_symm_apply y⟩
  rw [periodicLiftHalf_symm]
  exact (periodicLiftHalf_ge_half_iff h.symm y).mpr hy

/-- `periodicLiftHalf h` preserves `(-∞, 1/2]`. -/
theorem periodicLiftHalf_le_half_iff (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) (x : ℝ) :
    periodicLiftHalf h x ≤ 1 / 2 ↔ x ≤ 1 / 2 := by
  have hiff := (periodicLiftHalf h).le_iff_le (x := x) (y := (1 / 2 : ℝ))
  rwa [periodicLiftHalf_apply_one_half] at hiff

/-- `periodicLiftHalf h` maps `(-∞, 1/2]` onto `(-∞, 1/2]`. -/
theorem periodicLiftHalf_image_Iic_half (h : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 1) :
    periodicLiftHalf h '' Set.Iic (1 / 2 : ℝ) = Set.Iic (1 / 2 : ℝ) := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (periodicLiftHalf_le_half_iff h x).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(periodicLiftHalf h).symm y, ?_, (periodicLiftHalf h).apply_symm_apply y⟩
  rw [periodicLiftHalf_symm]
  exact (periodicLiftHalf_le_half_iff h.symm y).mpr hy

end PeriodicLifts

/-! ### Periodic blow-up actions `widetildeRhoA`, `widetildeRhoB`, and `widetildeRho` -/

section PeriodicActions

/-- The `1`-periodic repetition `A →* (ℝ ≃o ℝ)` of `blowUpAction A` with periods `[n, n + 1]`. -/
noncomputable def widetildeRhoA (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : A →* (ℝ ≃o ℝ) :=
  periodicLift0.comp (blowUpAction A)

/-- The `1`-periodic repetition `B →* (ℝ ≃o ℝ)` of `blowUpAction B` with shifted periods
`[n + 1/2, n + 3/2]`. -/
noncomputable def widetildeRhoB (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] : B →* (ℝ ≃o ℝ) :=
  periodicLiftHalf.comp (blowUpAction B)

/-- The combined periodic ping-pong action `A ∗ B →* (ℝ ≃o ℝ)` induced by `widetildeRhoA A` and
`widetildeRhoB B`. -/
noncomputable def widetildeRho (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    A ∗ B →* (ℝ ≃o ℝ) :=
  Monoid.Coprod.lift (widetildeRhoA A) (widetildeRhoB B)

/-- Definitional unfolding of `widetildeRhoA`. -/
theorem widetildeRhoA_def (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] : widetildeRhoA A = periodicLift0.comp (blowUpAction A) := by
  rfl

/-- Pointwise unfolding of `widetildeRhoA`. -/
theorem widetildeRhoA_apply (A : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] (a : A) (x : ℝ) :
    widetildeRhoA A a x = periodicLift0 (blowUpAction A a) x := by
  rfl

/-- Definitional unfolding of `widetildeRhoB`. -/
theorem widetildeRhoB_def (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] : widetildeRhoB B = periodicLiftHalf.comp (blowUpAction B) := by
  rfl

/-- Pointwise unfolding of `widetildeRhoB`. -/
theorem widetildeRhoB_apply (B : Type*) [Group B] [Countable B] [LinearOrder B]
    [MulLeftStrictMono B] (b : B) (x : ℝ) :
    widetildeRhoB B b x = periodicLiftHalf (blowUpAction B b) x := by
  rfl

/-- Definitional unfolding of `widetildeRho`. -/
theorem widetildeRho_def (A B : Type*) [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] :
    widetildeRho A B = Monoid.Coprod.lift (widetildeRhoA A) (widetildeRhoB B) := by
  rfl

/-- Evaluation of `widetildeRho` on the left factor `Monoid.Coprod.inl a`. -/
@[simp, grind =]
theorem widetildeRho_inl {A B : Type*} [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] (a : A) :
    widetildeRho A B (Monoid.Coprod.inl a) = widetildeRhoA A a := by
  rw [widetildeRho_def]
  exact Monoid.Coprod.lift_apply_inl _ _ a

/-- Evaluation of `widetildeRho` on the right factor `Monoid.Coprod.inr b`. -/
@[simp, grind =]
theorem widetildeRho_inr {A B : Type*} [Group A] [Countable A] [LinearOrder A]
    [MulLeftStrictMono A] [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B] (b : B) :
    widetildeRho A B (Monoid.Coprod.inr b) = widetildeRhoB B b := by
  rw [widetildeRho_def]
  exact Monoid.Coprod.lift_apply_inr _ _ b

section FactorProperties

variable {A B : Type*} [Group A] [Countable A] [LinearOrder A] [MulLeftStrictMono A]
  [Group B] [Countable B] [LinearOrder B] [MulLeftStrictMono B]

/-- `widetildeRhoA A a` fixes every integer `n : ℤ`. -/
@[simp]
theorem widetildeRhoA_apply_int (a : A) (n : ℤ) : widetildeRhoA A a n = n := by
  rw [widetildeRhoA_apply, periodicLift0_apply_int]

/-- `widetildeRhoA A a` fixes `0`. -/
@[simp]
theorem widetildeRhoA_apply_zero (a : A) : widetildeRhoA A a 0 = 0 := by
  rw [widetildeRhoA_apply, periodicLift0_apply_zero]

/-- `widetildeRhoA A a` preserves `[0, ∞)`. -/
@[simp]
theorem widetildeRhoA_nonneg_iff (a : A) (x : ℝ) : 0 ≤ widetildeRhoA A a x ↔ 0 ≤ x := by
  rw [widetildeRhoA_apply, periodicLift0_nonneg_iff]

/-- `widetildeRhoA A a` preserves `(0, ∞)`. -/
@[simp]
theorem widetildeRhoA_pos_iff (a : A) (x : ℝ) : 0 < widetildeRhoA A a x ↔ 0 < x := by
  rw [widetildeRhoA_apply, periodicLift0_pos_iff]

/-- `widetildeRhoA A a` commutes with right integer translations `x ↦ x + n`. -/
theorem widetildeRhoA_apply_add_int (a : A) (x : ℝ) (n : ℤ) :
    widetildeRhoA A a (x + n) = widetildeRhoA A a x + n := by
  rw [widetildeRhoA_apply, widetildeRhoA_apply, periodicLift0_apply_add_int]

/-- Formula for `widetildeRhoA A a` on `[n, n + 1]`. -/
theorem widetildeRhoA_apply_of_mem_Icc (a : A) (n : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    widetildeRhoA A a x =
      (n : ℝ) + (blowUpAction A a ⟨x - n, sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) := by
  rw [widetildeRhoA_apply, periodicLift0_apply_of_mem_Icc _ n hx]

/-- `widetildeRhoA A a` displaces every point by strictly less than `1`. -/
theorem abs_widetildeRhoA_sub_lt_one (a : A) (x : ℝ) : |widetildeRhoA A a x - x| < 1 := by
  rw [widetildeRhoA_apply]; exact abs_periodicLift0_sub_lt_one _ x

/-- `widetildeRhoB B b` fixes every half-integer `n + 1/2`. -/
theorem widetildeRhoB_apply_int_add_half (b : B) (n : ℤ) :
    widetildeRhoB B b ((n : ℝ) + 1 / 2) = (n : ℝ) + 1 / 2 := by
  rw [widetildeRhoB_apply, periodicLiftHalf_apply_int_add_half]

/-- `widetildeRhoB B b` fixes `1/2`. -/
theorem widetildeRhoB_apply_one_half (b : B) : widetildeRhoB B b (1 / 2) = 1 / 2 := by
  rw [widetildeRhoB_apply, periodicLiftHalf_apply_one_half]

/-- `widetildeRhoB B b` preserves `[1/2, ∞)`. -/
theorem widetildeRhoB_ge_half_iff (b : B) (x : ℝ) : 1 / 2 ≤ widetildeRhoB B b x ↔ 1 / 2 ≤ x := by
  rw [widetildeRhoB_apply, periodicLiftHalf_ge_half_iff]

/-- `widetildeRhoB B b` preserves `(1/2, ∞)`. -/
theorem widetildeRhoB_gt_half_iff (b : B) (x : ℝ) : 1 / 2 < widetildeRhoB B b x ↔ 1 / 2 < x := by
  rw [widetildeRhoB_apply, periodicLiftHalf_gt_half_iff]

/-- `widetildeRhoB B b` commutes with right integer translations `x ↦ x + n`. -/
theorem widetildeRhoB_apply_add_int (b : B) (x : ℝ) (n : ℤ) :
    widetildeRhoB B b (x + n) = widetildeRhoB B b x + n := by
  rw [widetildeRhoB_apply, widetildeRhoB_apply, periodicLiftHalf_apply_add_int]

/-- Shifting relation `widetildeRhoB B b x = widetildeRhoA B b (x - 1/2) + 1/2`. -/
theorem widetildeRhoB_eq_widetildeRhoA_shift (b : B) (x : ℝ) :
    widetildeRhoB B b x = widetildeRhoA B b (x - 1 / 2) + 1 / 2 := by
  rw [widetildeRhoB_apply, periodicLiftHalf_apply, widetildeRhoA_apply]

/-- Formula for `widetildeRhoB B b` on `[n + 1/2, n + 3/2]`. -/
theorem widetildeRhoB_apply_of_mem_Icc (b : B) (n : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2)) :
    widetildeRhoB B b x = (n : ℝ) + 1 / 2 +
      (blowUpAction B b ⟨x - ((n : ℝ) + 1 / 2), sub_nonneg.mpr hx.1, by linarith [hx.2]⟩ : ℝ) := by
  rw [widetildeRhoB_apply, periodicLiftHalf_apply_of_mem_Icc _ n hx]

/-- `widetildeRhoB B b` displaces every point by strictly less than `1`. -/
theorem abs_widetildeRhoB_sub_lt_one (b : B) (x : ℝ) : |widetildeRhoB B b x - x| < 1 := by
  rw [widetildeRhoB_apply]; exact abs_periodicLiftHalf_sub_lt_one _ x

/-- Faithfulness of `widetildeRhoA A`. -/
theorem widetildeRhoA_injective : Injective (widetildeRhoA A) := by
  rw [widetildeRhoA_def]
  exact periodicLift0_injective.comp (blowUpAction_injective A)

/-- Faithfulness of `widetildeRhoB B`. -/
theorem widetildeRhoB_injective : Injective (widetildeRhoB B) := by
  rw [widetildeRhoB_def]
  exact periodicLiftHalf_injective.comp (blowUpAction_injective B)

/-- Empty interior of fixed points for `widetildeRhoA`: every nonempty `(u, v)` contains a point
moved by `widetildeRhoA A a` whenever `a ≠ 1`. -/
theorem exists_widetildeRhoA_ne_on_Ioo {a : A} (ha : a ≠ 1) {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Set.Ioo u v, widetildeRhoA A a x ≠ x := by
  let n : ℤ := ⌊u⌋
  let v' : ℝ := min v ((n : ℝ) + 1)
  have hu_ge : (n : ℝ) ≤ u := Int.floor_le u
  have huv' : u < v' := lt_min huv (Int.lt_floor_add_one u)
  have hv'_le : v' ≤ (n : ℝ) + 1 := min_le_right v ((n : ℝ) + 1)
  obtain ⟨y, hy_uv, hy_Icc, hy_ne⟩ := exists_blowUpAction_ne_on_Ioo ha
    (sub_nonneg.mpr hu_ge) (sub_lt_sub_right huv' (n : ℝ)) (by linarith)
  refine ⟨(n : ℝ) + y, ⟨by linarith [hy_uv.1], by linarith [hy_uv.2, min_le_left v ((n : ℝ) + 1)]⟩,
    ?_⟩
  have hx_mem : (n : ℝ) + y ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    ⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩
  rw [widetildeRhoA_apply_of_mem_Icc a n hx_mem]
  have hsub : (⟨(n : ℝ) + y - n, sub_nonneg.mpr hx_mem.1, by linarith [hx_mem.2]⟩ :
      Set.Icc (0 : ℝ) 1) = ⟨y, hy_Icc⟩ := Subtype.ext (by ring)
  rw [hsub]
  intro heq
  exact hy_ne (by linarith)

/-- Empty interior of fixed points for `widetildeRhoB`: every nonempty `(u, v)` contains a point
moved by `widetildeRhoB B b` whenever `b ≠ 1`. -/
theorem exists_widetildeRhoB_ne_on_Ioo {b : B} (hb : b ≠ 1) {u v : ℝ} (huv : u < v) :
    ∃ x ∈ Set.Ioo u v, widetildeRhoB B b x ≠ x := by
  obtain ⟨y, hy_uv, hy_ne⟩ :=
    exists_widetildeRhoA_ne_on_Ioo hb (sub_lt_sub_right huv (1 / 2 : ℝ))
  refine ⟨y + 1 / 2, ⟨by linarith [hy_uv.1], by linarith [hy_uv.2]⟩, ?_⟩
  rw [widetildeRhoB_eq_widetildeRhoA_shift, add_sub_cancel_right]
  intro heq
  exact hy_ne (by linarith)

/-- Bi-order pointwise nonnegativity for `widetildeRhoA`: if `A` is bi-ordered and `1 < a`, then
`x ≤ widetildeRhoA A a x` for all `x : ℝ`. -/
theorem le_widetildeRhoA_of_one_lt [MulRightStrictMono A] {a : A} (ha : 1 < a) (x : ℝ) :
    x ≤ widetildeRhoA A a x := by
  have hfr := le_blowUpAction_of_one_lt ha
    ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hx := Int.floor_add_fract x
  rw [widetildeRhoA_apply, periodicLift0_apply]
  linarith

/-- Bi-order pointwise nonnegativity for `widetildeRhoB`: if `B` is bi-ordered and `1 < b`, then
`x ≤ widetildeRhoB B b x` for all `x : ℝ`. -/
theorem le_widetildeRhoB_of_one_lt [MulRightStrictMono B] {b : B} (hb : 1 < b) (x : ℝ) :
    x ≤ widetildeRhoB B b x := by
  rw [widetildeRhoB_eq_widetildeRhoA_shift]
  linarith [le_widetildeRhoA_of_one_lt hb (x - 1 / 2)]

end FactorProperties

end PeriodicActions

end Papers.arxiv_2606_13838
