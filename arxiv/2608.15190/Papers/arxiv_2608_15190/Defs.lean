module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarik Anowar, Ripan Saha, Sayan Thokdar,
   "Nilpotency and Engel-Type Theorems for Lie Affgebras", arXiv:2608.15190v2,
   https://arxiv.org/abs/2608.15190v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LieAffgebra.Model
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Tactic.Abel

/-!
# Core Definitions for Ideafs, Centers, and Affine Nilpotency

Core definitions, predicates, and basic API lemmas for Sections 3, 4, 6, and 7 of
T. Anowar, R. Saha, and S. Thokdar, *Nilpotency and Engel-Type Theorems for Lie Affgebras*
(`arXiv:2608.15190v2`):
- Left ideafs, right ideafs, and two-sided ideafs of a Lie affgebra `Affgebra K P` on a canonical
  Mathlib `AffineSpace V P`, with the Section 3 equivalences (Lemma 3.1).
- Center `centerSubspace K P` and abelian Lie affgebras `IsAbelian K P`.
- Absorbing set `absorbingSet K P`, lower affine central series `lowerAffineSeries K P`, affine
  nilpotency `IsAffinelyNilpotent`, affine map nilpotency `IsAffinelyMapNilpotent`, affine adjoint
  map `affAd K P`, affine ad-nilpotency `isAffinelyAdNilpotent`, and affine dimension `affDim K P`.

## Main declarations

- `IsLeftIdeaf`, `IsRightIdeaf`, `IsIdeaf`, `isIdeaf_tfae`: ideafs and Section 3 equivalences.
- `centerSet`, `centerSubspace`, `IsAbelian`: center affine subspace and abelian Lie affgebras.
- `absorbingSet`, `tangentAbsorbingSet`, `lowerAffineSeries`, `IsAffinelyNilpotentAt`,
  `IsAffinelyNilpotent`, `IsAffinelyMapNilpotentAt`, `IsAffinelyMapNilpotent`, `affAd`,
  `isAffinelyAdNilpotent`, `affDim`.

## Source correspondence

`Affine_version_of_Engel_theorem_14-08-26.tex`:
- Section 3 (Defs. 3.1–3.3, Lemma 3.1): `IsLeftIdeaf`, `IsRightIdeaf`, `IsIdeaf`, `isIdeaf_tfae`.
- Section 4 (Defs. 4.1–4.2): `centerSet`, `centerSubspace`, `IsAbelian`.
- Section 6 (`E`, `E_o`, Defs. 6.1–6.3, Prop. 6.4): `absorbingSet`, `tangentAbsorbingSet`,
  `lowerAffineSeries`, `IsAffinelyNilpotent`, `IsAffinelyMapNilpotent`, `affAd`.
- Section 7 (Defs. 7.1–7.2, Remark 7.1): `isAffinelyAdNilpotent`, `affDim`,
  `finrank_tangentFibre_eq`.
-/

public section

namespace Papers.arxiv_2608_15190

open LieAlgebra
open scoped Affine

/-! ### Section 1: Left Ideafs, Right Ideafs, and Ideafs -/

section Ideafs

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- An affine subspace `B` of a Lie affgebra `P` is a *left ideaf* if `{a, b} ∈ B` for all
`a : P` and `b ∈ B`. -/
def IsLeftIdeaf (B : AffineSubspace K P) : Prop :=
  ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B

/-- Unfolding characterization of `IsLeftIdeaf`. -/
theorem isLeftIdeaf_def (B : AffineSubspace K P) :
    IsLeftIdeaf K B ↔ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B := Iff.rfl

@[simp, grind =] theorem isLeftIdeaf_iff {B : AffineSubspace K P} :
    IsLeftIdeaf K B ↔ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B := Iff.rfl

/-- An affine subspace `B` of a Lie affgebra `P` is a *right ideaf* if `{b, a} ∈ B` for all
`a : P` and `b ∈ B`. -/
def IsRightIdeaf (B : AffineSubspace K P) : Prop :=
  ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) b a ∈ B

/-- Unfolding characterization of `IsRightIdeaf`. -/
theorem isRightIdeaf_def (B : AffineSubspace K P) :
    IsRightIdeaf K B ↔ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) b a ∈ B := Iff.rfl

@[simp, grind =] theorem isRightIdeaf_iff {B : AffineSubspace K P} :
    IsRightIdeaf K B ↔ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) b a ∈ B := Iff.rfl

/-- An affine subspace `B` of a Lie affgebra `P` is an *ideaf* if it is both a left ideaf and a
right ideaf. -/
def IsIdeaf (B : AffineSubspace K P) : Prop :=
  IsLeftIdeaf K B ∧ IsRightIdeaf K B

/-- Unfolding characterization of `IsIdeaf`. -/
theorem isIdeaf_def (B : AffineSubspace K P) :
    IsIdeaf K B ↔ IsLeftIdeaf K B ∧ IsRightIdeaf K B := Iff.rfl

@[simp, grind =] theorem isIdeaf_iff_left_right {B : AffineSubspace K P} :
    IsIdeaf K B ↔ IsLeftIdeaf K B ∧ IsRightIdeaf K B := Iff.rfl

variable {K}

/-- A left ideaf is a Lie subaffgebra. -/
theorem IsLeftIdeaf.isSubaffgebra {B : AffineSubspace K P} (hB : IsLeftIdeaf K B) :
    Affgebra.IsSubaffgebra K B :=
  Affgebra.isSubaffgebra_iff.mpr fun a _ b hb ↦ hB a b hb

/-- A right ideaf is a Lie subaffgebra. -/
theorem IsRightIdeaf.isSubaffgebra {B : AffineSubspace K P} (hB : IsRightIdeaf K B) :
    Affgebra.IsSubaffgebra K B :=
  Affgebra.isSubaffgebra_iff.mpr fun a ha b _ ↦ hB b a ha

/-- A two-sided ideaf is a Lie subaffgebra. -/
theorem IsIdeaf.isSubaffgebra {B : AffineSubspace K P} (hB : IsIdeaf K B) :
    Affgebra.IsSubaffgebra K B :=
  hB.1.isSubaffgebra

/-- Equivalence of left-absorption with diagonal absorption, two-sided absorption, and
right-absorption with diagonal absorption for an affine subspace `B` of a Lie affgebra `P`. -/
theorem isIdeaf_tfae (B : AffineSubspace K P) :
    [ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B ∧
        Affgebra.ibracket (K := K) a a ∈ B,
      ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B ∧
        Affgebra.ibracket (K := K) b a ∈ B,
      ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) b a ∈ B ∧
        Affgebra.ibracket (K := K) a a ∈ B ].TFAE := by
  tfae_have 1 → 2 := fun h a b hb ↦ by
    refine ⟨(h a b hb).1, ?_⟩
    have hbb : Affgebra.ibracket (K := K) b b ∈ B := (h b b hb).1
    have hab : Affgebra.ibracket (K := K) a b ∈ B := (h a b hb).1
    have haa : Affgebra.ibracket (K := K) a a ∈ B := (h a b hb).2
    rw [Affgebra.ibracket_eq_alt (K := K) b a]
    simpa only [one_smul] using B.smul_vsub_vadd_mem (1 : K) hbb hab haa
  tfae_have 2 → 1 := fun h a b hb ↦ by
    refine ⟨(h a b hb).1, ?_⟩
    have hba : Affgebra.ibracket (K := K) b a ∈ B := (h a b hb).2
    have hbb : Affgebra.ibracket (K := K) b b ∈ B := (h b b hb).1
    have hab : Affgebra.ibracket (K := K) a b ∈ B := (h a b hb).1
    rw [← Affgebra.ibracket_antisymm (K := K) b a]
    simpa only [one_smul] using B.smul_vsub_vadd_mem (1 : K) hba hbb hab
  tfae_have 2 → 3 := fun h a b hb ↦ by
    refine ⟨(h a b hb).2, ?_⟩
    have hba : Affgebra.ibracket (K := K) b a ∈ B := (h a b hb).2
    have hbb : Affgebra.ibracket (K := K) b b ∈ B := (h b b hb).1
    have hab : Affgebra.ibracket (K := K) a b ∈ B := (h a b hb).1
    rw [← Affgebra.ibracket_antisymm (K := K) b a]
    simpa only [one_smul] using B.smul_vsub_vadd_mem (1 : K) hba hbb hab
  tfae_have 3 → 2 := fun h a b hb ↦ by
    refine ⟨?_, (h a b hb).1⟩
    have haa : Affgebra.ibracket (K := K) a a ∈ B := (h a b hb).2
    have hba : Affgebra.ibracket (K := K) b a ∈ B := (h a b hb).1
    have hbb : Affgebra.ibracket (K := K) b b ∈ B := (h b b hb).1
    rw [Affgebra.ibracket_eq_alt (K := K) a b]
    simpa only [one_smul] using B.smul_vsub_vadd_mem (1 : K) haa hba hbb
  tfae_finish

variable (K)

/-- Characterization of `IsIdeaf` as left ideaf plus diagonal containment. -/
theorem isIdeaf_iff_left_diag (B : AffineSubspace K P) :
    IsIdeaf K B ↔ IsLeftIdeaf K B ∧ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a a ∈ B := by
  have h12 := (isIdeaf_tfae B).out 1 2
  constructor
  · intro h
    have h2 : ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B ∧
        Affgebra.ibracket (K := K) b a ∈ B := fun a b hb ↦ ⟨h.1 a b hb, h.2 a b hb⟩
    have h1 := h12.mpr h2
    exact ⟨fun a b hb ↦ (h1 a b hb).1, fun a b hb ↦ (h1 a b hb).2⟩
  · rintro ⟨hL, hD⟩
    have h2 := h12.mp fun a b hb ↦ ⟨hL a b hb, hD a b hb⟩
    exact ⟨fun a b hb ↦ (h2 a b hb).1, fun a b hb ↦ (h2 a b hb).2⟩

/-- Characterization of `IsIdeaf` as right ideaf plus diagonal containment. -/
theorem isIdeaf_iff_right_diag (B : AffineSubspace K P) :
    IsIdeaf K B ↔ IsRightIdeaf K B ∧ ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a a ∈ B := by
  have h32 := (isIdeaf_tfae B).out 3 2
  constructor
  · intro h
    have h2 : ∀ a : P, ∀ b ∈ B, Affgebra.ibracket (K := K) a b ∈ B ∧
        Affgebra.ibracket (K := K) b a ∈ B := fun a b hb ↦ ⟨h.1 a b hb, h.2 a b hb⟩
    have h3 := h32.mpr h2
    exact ⟨fun a b hb ↦ (h3 a b hb).1, fun a b hb ↦ (h3 a b hb).2⟩
  · rintro ⟨hR, hD⟩
    have h2 := h32.mp fun a b hb ↦ ⟨hR a b hb, hD a b hb⟩
    exact ⟨fun a b hb ↦ (h2 a b hb).1, fun a b hb ↦ (h2 a b hb).2⟩

/-- Nonempty characterization of `IsIdeaf` via left absorption and diagonal containment. -/
theorem isIdeaf_iff_left_diag_of_nonempty (B : AffineSubspace K P) [Nonempty B] :
    IsIdeaf K B ↔ IsLeftIdeaf K B ∧ ∀ a : P, Affgebra.ibracket (K := K) a a ∈ B := by
  rw [isIdeaf_iff_left_diag]
  obtain ⟨b, hb⟩ := ‹Nonempty B›
  exact ⟨fun ⟨hL, hD⟩ ↦ ⟨hL, fun a ↦ hD a b hb⟩, fun ⟨hL, hD⟩ ↦ ⟨hL, fun a _ _ ↦ hD a⟩⟩

/-- Nonempty characterization of `IsIdeaf` via right absorption and diagonal containment. -/
theorem isIdeaf_iff_right_diag_of_nonempty (B : AffineSubspace K P) [Nonempty B] :
    IsIdeaf K B ↔ IsRightIdeaf K B ∧ ∀ a : P, Affgebra.ibracket (K := K) a a ∈ B := by
  rw [isIdeaf_iff_right_diag]
  obtain ⟨b, hb⟩ := ‹Nonempty B›
  exact ⟨fun ⟨hR, hD⟩ ↦ ⟨hR, fun a ↦ hD a b hb⟩, fun ⟨hR, hD⟩ ↦ ⟨hR, fun a _ _ ↦ hD a⟩⟩

/-- In a nonempty ideaf `B`, every diagonal bracket `{a, a}` lies in `B`. -/
theorem IsIdeaf.ibracket_diag_mem {B : AffineSubspace K P} [Nonempty B] (hB : IsIdeaf K B)
    (a : P) : Affgebra.ibracket (K := K) a a ∈ B :=
  ((isIdeaf_iff_left_diag_of_nonempty K B).mp hB).2 a

/-- The full space `⊤` is an ideaf. -/
theorem isIdeaf_top : IsIdeaf K (⊤ : AffineSubspace K P) :=
  ⟨fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The empty subspace `⊥` is vacuously an ideaf. -/
theorem isIdeaf_bot : IsIdeaf K (⊥ : AffineSubspace K P) :=
  ⟨fun _ _ hb ↦ hb.elim, fun _ _ hb ↦ hb.elim⟩

end Ideafs

/-! ### Section 2: Center and Abelian Lie Affgebras -/

section Center

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- Underlying set of the center `Z(P) = {b ∈ P | ∀ a ∈ P, {a, b} = {b, a}}` of a Lie affgebra. -/
def centerSet : Set P :=
  {b : P | ∀ a : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a}

@[simp, grind =] theorem mem_centerSet_iff {b : P} :
    b ∈ centerSet K (P := P) ↔
      ∀ a : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a := Iff.rfl

/-- The center `Z(P)` bundled as an `AffineSubspace K P`. -/
def centerSubspace : AffineSubspace K P where
  carrier := centerSet K (P := P)
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ a := by
    let R := Affgebra.ibracketRight (K := K) a
    let L := Affgebra.ibracketLeft (K := K) a
    have hR : R (c • (p₁ -ᵥ p₂) +ᵥ p₃) = c • (R p₁ -ᵥ R p₂) +ᵥ R p₃ := by
      rw [R.map_vadd, map_smul, R.linear_apply_vsub]
    have hL : L (c • (p₁ -ᵥ p₂) +ᵥ p₃) = c • (L p₁ -ᵥ L p₂) +ᵥ L p₃ := by
      rw [L.map_vadd, map_smul, L.linear_apply_vsub]
    calc Affgebra.ibracket (K := K) a (c • (p₁ -ᵥ p₂) +ᵥ p₃)
      _ = R (c • (p₁ -ᵥ p₂) +ᵥ p₃) := (Affgebra.ibracketRight_apply a _).symm
      _ = c • (R p₁ -ᵥ R p₂) +ᵥ R p₃ := hR
      _ = c • (L p₁ -ᵥ L p₂) +ᵥ L p₃ := by
          simp only [R, L, Affgebra.ibracketRight_apply, Affgebra.ibracketLeft_apply,
            hp₁ a, hp₂ a, hp₃ a]
      _ = L (c • (p₁ -ᵥ p₂) +ᵥ p₃) := hL.symm
      _ = Affgebra.ibracket (K := K) (c • (p₁ -ᵥ p₂) +ᵥ p₃) a := Affgebra.ibracketLeft_apply a _

@[simp, grind =] theorem mem_centerSubspace_iff {b : P} :
    b ∈ centerSubspace K (P := P) ↔
      ∀ a : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a := Iff.rfl

/-- Carrier equality for `centerSubspace`. -/
theorem coe_centerSubspace : (centerSubspace K (P := P) : Set P) = centerSet K (P := P) := by
  ext b
  rw [SetLike.mem_coe, mem_centerSubspace_iff, mem_centerSet_iff]

variable (P) in
/-- A Lie affgebra `P` is *abelian* if `{a, b} = {b, a}` for all `a, b : P`. -/
def IsAbelian : Prop :=
  ∀ a b : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a

/-- Unfolding characterization of `IsAbelian`. -/
theorem isAbelian_def :
    IsAbelian K P ↔ ∀ a b : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a :=
  Iff.rfl

@[simp, grind =] theorem isAbelian_iff :
    IsAbelian K P ↔ ∀ a b : P, Affgebra.ibracket (K := K) a b = Affgebra.ibracket (K := K) b a :=
  Iff.rfl

/-- `P` is an abelian Lie affgebra iff its center equals `⊤`. -/
theorem isAbelian_iff_centerSubspace_eq_top :
    IsAbelian K P ↔ centerSubspace K (P := P) = ⊤ := by
  constructor
  · intro h
    exact AffineSubspace.ext fun b ↦ ⟨fun _ ↦ trivial, fun _ a ↦ h a b⟩
  · intro h a b
    have hb : b ∈ centerSubspace K (P := P) := by rw [h]; trivial
    exact hb a

end Center

/-! ### Section 3: Absorbing Set, Lower Affine Series, Nilpotency, and Affine Adjoint Map -/

section NilpotencyDefs

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]
  [Affgebra K P]

/-- The absorbing set `E = {x ∈ P | ∀ a ∈ P, {x, a} = x ∧ {a, x} = x}` of a Lie affgebra. -/
def absorbingSet : Set P :=
  {x : P | ∀ a : P, Affgebra.ibracket (K := K) x a = x ∧ Affgebra.ibracket (K := K) a x = x}

@[simp, grind =] theorem mem_absorbingSet_iff {x : P} :
    x ∈ absorbingSet K (P := P) ↔
      ∀ a : P, Affgebra.ibracket (K := K) x a = x ∧ Affgebra.ibracket (K := K) a x = x := Iff.rfl

/-- `absorbingSet K (P := P)` has at most one element (`E` is empty or a singleton). -/
theorem absorbingSet_subsingleton : (absorbingSet K (P := P)).Subsingleton := by
  intro x hx y hy
  exact (hx y).1.symm.trans (hy x).2

/-- The tangent absorbing set `E_o = {x ∈ T_o P | ∀ a ∈ T_o P, ⁅x, a⁆ = x ∧ ⁅a, x⁆ = x}` inside
`Affgebra.TangentFibre K P o`. -/
def tangentAbsorbingSet (o : P) : Set (Affgebra.TangentFibre K P o) :=
  {x : Affgebra.TangentFibre K P o |
    ∀ a : Affgebra.TangentFibre K P o, ⁅x, a⁆ = x ∧ ⁅a, x⁆ = x}

@[simp, grind =] theorem mem_tangentAbsorbingSet_iff (o : P) {x : Affgebra.TangentFibre K P o} :
    x ∈ tangentAbsorbingSet K o ↔
      ∀ a : Affgebra.TangentFibre K P o, ⁅x, a⁆ = x ∧ ⁅a, x⁆ = x := Iff.rfl

/-- `tangentAbsorbingSet K o = {0}` in `TangentFibre K P o`. -/
theorem tangentAbsorbingSet_eq_singleton_zero (o : P) :
    tangentAbsorbingSet K o = {0} := by
  ext x
  constructor
  · intro hx
    have hxx := (hx x).1
    rw [lie_self] at hxx
    exact hxx.symm
  · rintro rfl a
    simp only [zero_lie, lie_zero, and_self]

variable (P) in
/-- Lower affine central series `(P^(m))_{m ∈ ℕ}` of a Lie affgebra `P`:
`P^(0) = ⊤` and `P^(m + 1) = affineSpan K { {a, b} | a : P, b ∈ P^(m) }`. -/
noncomputable def lowerAffineSeries : ℕ → AffineSubspace K P
  | 0 => ⊤
  | m + 1 => affineSpan K
      {y : P | ∃ a : P, ∃ b ∈ lowerAffineSeries m, y = Affgebra.ibracket (K := K) a b}

@[simp, grind =] theorem lowerAffineSeries_zero :
    lowerAffineSeries K P 0 = ⊤ := by rfl

theorem lowerAffineSeries_succ (m : ℕ) :
    lowerAffineSeries K P (m + 1) =
      affineSpan K {y : P | ∃ a : P, ∃ b ∈ lowerAffineSeries K P m,
        y = Affgebra.ibracket (K := K) a b} := by rfl

/-- Any bracket `{a, b}` with `b ∈ lowerAffineSeries K P m` belongs to
`lowerAffineSeries K P (m + 1)`. -/
theorem ibracket_mem_lowerAffineSeries_succ {m : ℕ} (a : P) {b : P}
    (hb : b ∈ lowerAffineSeries K P m) :
    Affgebra.ibracket (K := K) a b ∈ lowerAffineSeries K P (m + 1) :=
  subset_affineSpan K _ ⟨a, b, hb, rfl⟩

/-- Every term of `lowerAffineSeries K P` is nonempty. -/
theorem lowerAffineSeries_nonempty (m : ℕ) : (lowerAffineSeries K P m : Set P).Nonempty := by
  induction m with
  | zero => exact ⟨Classical.arbitrary P, trivial⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨Affgebra.ibracket (K := K) b b, ibracket_mem_lowerAffineSeries_succ K b hb⟩

/-- Every `P^(m + 1)` is contained in `P^(m)`. -/
theorem lowerAffineSeries_succ_le (m : ℕ) :
    lowerAffineSeries K P (m + 1) ≤ lowerAffineSeries K P m := by
  induction m with
  | zero => exact le_top
  | succ m ih =>
    rw [lowerAffineSeries_succ]
    refine affineSpan_le.mpr ?_
    rintro y ⟨a, b, hb, rfl⟩
    exact ibracket_mem_lowerAffineSeries_succ K a (ih hb)

/-- `lowerAffineSeries K P` is antitone. -/
theorem lowerAffineSeries_antitone : Antitone (lowerAffineSeries K P) :=
  antitone_nat_of_succ_le (lowerAffineSeries_succ_le K)

variable (P) in
/-- A Lie affgebra `P` is *affinely nilpotent of index `n`* if `(P^(n + k) : Set P) = E` for all
`k : ℕ`. -/
def IsAffinelyNilpotentAt (n : ℕ) : Prop :=
  ∀ k : ℕ, (lowerAffineSeries K P (n + k) : Set P) = absorbingSet K (P := P)

theorem isAffinelyNilpotentAt_def (n : ℕ) :
    IsAffinelyNilpotentAt K P n ↔
      ∀ k : ℕ, (lowerAffineSeries K P (n + k) : Set P) = absorbingSet K (P := P) := Iff.rfl

/-- `IsAffinelyNilpotentAt K P n` holds iff `(lowerAffineSeries K P n : Set P) = absorbingSet K`. -/
theorem isAffinelyNilpotentAt_iff_coe_eq_absorbingSet {n : ℕ} :
    IsAffinelyNilpotentAt K P n ↔
      (lowerAffineSeries K P n : Set P) = absorbingSet K (P := P) := by
  constructor
  · intro h
    have h0 := h 0
    simp only [add_zero] at h0
    exact h0
  · intro h k
    induction k with
    | zero => simpa only [add_zero] using h
    | succ k ih =>
      rw [← add_assoc]
      have hne : (lowerAffineSeries K P (n + k) : Set P).Nonempty :=
        lowerAffineSeries_nonempty K (n + k)
      obtain ⟨e, he⟩ := hne
      have heE : e ∈ absorbingSet K (P := P) := ih ▸ he
      have hset : {y : P | ∃ a : P, ∃ b ∈ lowerAffineSeries K P (n + k),
          y = Affgebra.ibracket (K := K) a b} = {e} := by
        ext y
        constructor
        · rintro ⟨a, b, hb, rfl⟩
          have hbE : b ∈ absorbingSet K (P := P) := ih ▸ hb
          have hbe : b = e := absorbingSet_subsingleton K hbE heE
          subst hbe
          exact (heE a).2
        · intro hy
          rw [hy]
          exact ⟨e, e, he, (heE e).2.symm⟩
      have heq : lowerAffineSeries K P (n + k + 1) = ({e} : AffineSubspace K P) := by
        rw [lowerAffineSeries_succ, hset, AffineSubspace.affineSpan_singleton]
      have hE : absorbingSet K (P := P) = {e} := by
        ext x
        exact ⟨fun hx ↦ absorbingSet_subsingleton K hx heE, fun hx ↦ hx ▸ heE⟩
      rw [heq, AffineSubspace.coe_singleton, hE]

variable (P) in
/-- A Lie affgebra `P` is *affinely nilpotent* if `IsAffinelyNilpotentAt K P n` for some `n : ℕ`. -/
def IsAffinelyNilpotent : Prop :=
  ∃ n : ℕ, IsAffinelyNilpotentAt K P n

theorem isAffinelyNilpotent_def :
    IsAffinelyNilpotent K P ↔ ∃ n : ℕ, IsAffinelyNilpotentAt K P n := Iff.rfl

/-- `IsAffinelyNilpotent K P` is equivalent to `∃ n > 0, IsAffinelyNilpotentAt K P n`. -/
theorem isAffinelyNilpotent_iff_pos :
    IsAffinelyNilpotent K P ↔ ∃ n : ℕ, 0 < n ∧ IsAffinelyNilpotentAt K P n := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => exact ⟨1, Nat.one_pos, fun k ↦ by simpa [Nat.add_comm] using hn (k + 1)⟩
    | succ m => exact ⟨m + 1, Nat.succ_pos m, hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- If `e : P ≃ₗₐ[K] P'` is an isomorphism of Lie affgebras (`Affgebra.Equiv`), it maps the lower
affine series of `P` onto that of `P'`. -/
theorem map_lowerAffineSeries_equiv {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] [Affgebra K P'] (e : Affgebra.Equiv K P P') (m : ℕ) :
    (lowerAffineSeries K P m).map e.toAffineMap = lowerAffineSeries K P' m := by
  induction m with
  | zero =>
    rw [lowerAffineSeries_zero, lowerAffineSeries_zero]
    exact AffineSubspace.ext fun y ↦ ⟨fun _ ↦ trivial, fun _ ↦
      ⟨e.symm y, trivial, e.apply_symm_apply y⟩⟩
  | succ m ih =>
    rw [lowerAffineSeries_succ, lowerAffineSeries_succ, AffineSubspace.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨a, b, hb, rfl⟩, rfl⟩
      refine ⟨e a, e b, ?_, ?_⟩
      · rw [← ih]
        exact AffineSubspace.mem_map.mpr ⟨b, hb, rfl⟩
      · exact (e.map_ibracket a b).symm ▸ rfl
    · rintro ⟨a', b', hb', rfl⟩
      rw [← ih] at hb'
      obtain ⟨b, hb, rfl⟩ := AffineSubspace.mem_map.mp hb'
      refine ⟨Affgebra.ibracket (K := K) (e.symm a') b, ⟨e.symm a', b, hb, rfl⟩, ?_⟩
      change e (Affgebra.ibracket (K := K) (e.symm a') b) =
        Affgebra.ibracket (K := K) a' (e b)
      rw [e.map_ibracket, e.apply_symm_apply]

/-- Affine nilpotency is invariant under `Affgebra.Equiv`. -/
theorem equiv_isAffinelyNilpotent_iff {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AffineSpace V' P'] [Affgebra K P'] (e : Affgebra.Equiv K P P') :
    IsAffinelyNilpotent K P ↔ IsAffinelyNilpotent K P' := by
  have himg : e '' absorbingSet K (P := P) = absorbingSet K (P := P') := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ a'
      have h := hx (e.symm a')
      exact ⟨by calc Affgebra.ibracket (K := K) (e x) a'
        _ = Affgebra.ibracket (K := K) (e x) (e (e.symm a')) := by rw [e.apply_symm_apply]
        _ = e (Affgebra.ibracket (K := K) x (e.symm a')) := (e.map_ibracket _ _).symm
        _ = e x := congrArg e h.1,
        by calc Affgebra.ibracket (K := K) a' (e x)
        _ = Affgebra.ibracket (K := K) (e (e.symm a')) (e x) := by rw [e.apply_symm_apply]
        _ = e (Affgebra.ibracket (K := K) (e.symm a') x) := (e.map_ibracket _ _).symm
        _ = e x := congrArg e h.2⟩
    · intro hy
      refine ⟨e.symm y, fun a ↦ ?_, e.apply_symm_apply y⟩
      have h := hy (e a)
      exact ⟨EquivLike.injective e (by rw [e.map_ibracket, e.apply_symm_apply, h.1]),
        EquivLike.injective e (by rw [e.map_ibracket, e.apply_symm_apply, h.2])⟩
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mpr ?_⟩
    have hn0 : (lowerAffineSeries K P n : Set P) = absorbingSet K (P := P) :=
      (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp hn
    have hm := congrArg (fun S : AffineSubspace K P' ↦ (S : Set P'))
      (map_lowerAffineSeries_equiv K e n)
    change ⇑e '' (lowerAffineSeries K P n : Set P) = (lowerAffineSeries K P' n : Set P') at hm
    rw [hn0, himg] at hm
    exact hm.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mpr ?_⟩
    have hn0 : (lowerAffineSeries K P' n : Set P') = absorbingSet K (P := P') :=
      (isAffinelyNilpotentAt_iff_coe_eq_absorbingSet K).mp hn
    have hm := congrArg (fun S : AffineSubspace K P' ↦ (S : Set P'))
      (map_lowerAffineSeries_equiv K e n)
    change ⇑e '' (lowerAffineSeries K P n : Set P) = (lowerAffineSeries K P' n : Set P') at hm
    rw [hn0, ← himg] at hm
    exact (EquivLike.injective e).image_injective hm

variable {K}

/-- An affine map `f : P →ᵃ[K] P` is *affinely nilpotent of index `n`* if `f^[n + k]` is equal to a
single constant for all `k : ℕ` and `x : P`. -/
def IsAffinelyMapNilpotentAt (f : P →ᵃ[K] P) (n : ℕ) : Prop :=
  ∃ c : P, ∀ k : ℕ, ∀ x : P, f^[n + k] x = c

omit [Affgebra K P] in
theorem isAffinelyMapNilpotentAt_def (f : P →ᵃ[K] P) (n : ℕ) :
    IsAffinelyMapNilpotentAt f n ↔ ∃ c : P, ∀ k : ℕ, ∀ x : P, f^[n + k] x = c := Iff.rfl

/-- An affine map `f : P →ᵃ[K] P` is *affinely nilpotent* if `IsAffinelyMapNilpotentAt f n` for
some `n : ℕ`. -/
def IsAffinelyMapNilpotent (f : P →ᵃ[K] P) : Prop :=
  ∃ n : ℕ, IsAffinelyMapNilpotentAt f n

omit [Affgebra K P] in
theorem isAffinelyMapNilpotent_def (f : P →ᵃ[K] P) :
    IsAffinelyMapNilpotent f ↔ ∃ n : ℕ, IsAffinelyMapNilpotentAt f n := Iff.rfl

variable (K P) in
/-- Left affine adjoint map `affAd : P →ᵃ[K] (P →ᵃ[K] P)` sending `a ↦ ibracketRight a`. -/
noncomputable def affAd : P →ᵃ[K] (P →ᵃ[K] P) where
  toFun a := Affgebra.ibracketRight (K := K) a
  linear :=
    { toFun := fun v ↦
        { toFun := fun x ↦
            ((Affgebra.ibracket (K := K) (v +ᵥ Classical.arbitrary P) x -ᵥ
              Affgebra.ibracket (K := K) (Classical.arbitrary P) x))
          linear :=
            { toFun := fun w ↦
                ((Affgebra.ibracketRight (K := K) (v +ᵥ Classical.arbitrary P)).linear w -
                  (Affgebra.ibracketRight (K := K) (Classical.arbitrary P)).linear w)
              map_add' := fun w₁ w₂ ↦ by simp only [map_add]; abel
              map_smul' := fun α w ↦ by simp only [map_smul, RingHom.id_apply, smul_sub] }
          map_vadd' := fun x w ↦ by
            have h1 := (Affgebra.ibracketRight (K := K) (v +ᵥ Classical.arbitrary P)).map_vadd x w
            have h2 := (Affgebra.ibracketRight (K := K) (Classical.arbitrary P)).map_vadd x w
            simp only [Affgebra.ibracketRight_apply] at h1 h2
            rw [h1, h2, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
            simp only [LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add]
            abel }
      map_add' := fun v₁ v₂ ↦ by
        ext x
        have hL := (Affgebra.ibracketLeft (K := K) x).map_vadd
          (Classical.arbitrary P) (v₁ + v₂)
        have hL1 := (Affgebra.ibracketLeft (K := K) x).map_vadd (Classical.arbitrary P) v₁
        have hL2 := (Affgebra.ibracketLeft (K := K) x).map_vadd (Classical.arbitrary P) v₂
        simp only [Affgebra.ibracketLeft_apply, map_add] at hL hL1 hL2
        simp only [AffineMap.coe_mk, FunLike.coe_add, Pi.add_apply]
        rw [hL, hL1, hL2]
        simp only [vadd_vsub]
      map_smul' := fun α v ↦ by
        ext x
        have hL := (Affgebra.ibracketLeft (K := K) x).map_vadd (Classical.arbitrary P) (α • v)
        have hL1 := (Affgebra.ibracketLeft (K := K) x).map_vadd (Classical.arbitrary P) v
        simp only [Affgebra.ibracketLeft_apply, map_smul] at hL hL1
        simp only [AffineMap.coe_mk, FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply]
        rw [hL, hL1]
        simp only [vadd_vsub] }
  map_vadd' a v := by
    ext x
    have hL1 := (Affgebra.ibracketLeft (K := K) x).map_vadd a v
    have hL2 := (Affgebra.ibracketLeft (K := K) x).map_vadd (Classical.arbitrary P) v
    simp only [Affgebra.ibracketLeft_apply] at hL1 hL2
    simp only [AffineMap.vadd_apply, Affgebra.ibracketRight_apply, LinearMap.coe_mk,
      AddHom.coe_mk, AffineMap.coe_mk]
    rw [hL1, hL2, vadd_vsub]

@[simp, grind =] theorem affAd_apply (a : P) :
    affAd K P a = Affgebra.ibracketRight (K := K) a := by rfl

theorem affAd_apply_apply (a x : P) :
    affAd K P a x = Affgebra.ibracket (K := K) a x := by
  rw [affAd_apply, Affgebra.ibracketRight_apply]

/-- An element `a : P` is *affinely ad-nilpotent* if `affAd K P a` is an affinely nilpotent affine
endomorphism of `P`. -/
def isAffinelyAdNilpotent (a : P) : Prop :=
  IsAffinelyMapNilpotent (affAd K P a)

theorem isAffinelyAdNilpotent_def (a : P) :
    isAffinelyAdNilpotent (K := K) a ↔ IsAffinelyMapNilpotent (affAd K P a) := Iff.rfl

end NilpotencyDefs

section Dim

/-- Dimension of a Lie affgebra `P`, defined via the `K`-rank of its tangent vector space `V`
(matching `TangentFibre K P o` for any `o : P`). -/
noncomputable def affDim (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] : ℕ :=
  Module.finrank K V

theorem affDim_def (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    affDim K V = Module.finrank K V := by rfl

section TangentDim

variable (K : Type*) {V P : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AffineSpace V P]

/-- `Module.finrank K (Affgebra.TangentFibre K P o)` is independent of `o : P` and equals
`affDim K V`. -/
theorem finrank_tangentFibre_eq (o : P) :
    Module.finrank K (Affgebra.TangentFibre K P o) = affDim K V :=
  (Affgebra.TangentFibre.toVectorLinearEquiv (K := K) o).finrank_eq

/-- Tangent spaces at any two basepoints have equal `finrank`. -/
theorem finrank_tangentFibre_eq_tangentFibre (o₁ o₂ : P) :
    Module.finrank K (Affgebra.TangentFibre K P o₁) =
      Module.finrank K (Affgebra.TangentFibre K P o₂) :=
  (finrank_tangentFibre_eq K o₁).trans (finrank_tangentFibre_eq K o₂).symm

end TangentDim

end Dim

end Papers.arxiv_2608_15190
