module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihe Huang, Sizhe Cui, Jiaqi Wang, Jujian
   Zhang, "Formalizing $A_1^{(1)}$ Curve Neighborhoods in Lean 4", arXiv:2604.23211 (v1),
   https://arxiv.org/abs/2604.23211. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Infinite Dihedral Coxeter System, Explicit Length, and Descents (arXiv:2604.23211)

Computable Coxeter system for the infinite dihedral group `DihedralGroup 0`, closed-form
explicit length and canonical reduced words, parity classification of rotations and reflections,
reduced-word uniqueness, and left/right descent characterizations.

## Main declarations

* `Papers.arxiv_2604_23211.s0`, `Papers.arxiv_2604_23211.s1`,
  `Papers.arxiv_2604_23211.toInfiniteCoxeterGroup`,
  `Papers.arxiv_2604_23211.ofInfiniteCoxeterGroup`,
  `Papers.arxiv_2604_23211.infiniteCoxeterMulEquiv`,
  `Papers.arxiv_2604_23211.infiniteCoxeterSystem`,
  `Papers.arxiv_2604_23211.instIsCoxeterGroupZero`:
  computable Coxeter system structure on `DihedralGroup 0` for `CoxeterMatrix.infiniteDihedral`.
* `Papers.arxiv_2604_23211.wordProd_alternatingWord_zero_one`,
  `Papers.arxiv_2604_23211.wordProd_alternatingWord_one_zero`: closed-form products of alternating
  words.
* `Papers.arxiv_2604_23211.explicitLength`, `Papers.arxiv_2604_23211.reducedWord`,
  `Papers.arxiv_2604_23211.isReduced_reducedWord`,
  `Papers.arxiv_2604_23211.length_infiniteCoxeterSystem_eq_length_reducedWord`,
  `Papers.arxiv_2604_23211.length_infiniteCoxeterSystem_eq_explicitLength`,
  `Papers.arxiv_2604_23211.even_length_infiniteCoxeterSystem_iff`,
  `Papers.arxiv_2604_23211.odd_length_infiniteCoxeterSystem_iff`,
  `Papers.arxiv_2604_23211.eq_reducedWord_of_isReduced`,
  `Papers.arxiv_2604_23211.isLeftDescent_iff_head_reducedWord`,
  `Papers.arxiv_2604_23211.isRightDescent_iff_getLast_reducedWord`,
  `Papers.arxiv_2604_23211.isLeftDescent_unique`,
  `Papers.arxiv_2604_23211.isRightDescent_unique`,
  `Papers.arxiv_2604_23211.length_mul_eq_add_iff_disjoint_descents`,
  `Papers.arxiv_2604_23211.reducedWord_simple_mul_of_isLeftDescent`:
  explicit length, canonical reduced words, parity classification, uniqueness, and descent
  characterizations.

## Source correspondence

Formalizes the Coxeter-group and reduced-word foundations of
`main.tex` (`arXiv:2604.23211v1`):
* Section 2.1: simple generators `s0`, `s1` and even/odd length classification of rotations `r(k)`
  and reflections `sr(k)`.
* Section 3.1: multiplicative equivalence `infiniteCoxeterMulEquiv` and Coxeter system
  `infiniteCoxeterSystem` on `DihedralGroup 0`.
* Section 3.2: `explicitLength`, `reducedWord`, and
  `length_infiniteCoxeterSystem_eq_length_reducedWord` (`length_eq`).
* Section 4.1: reduced-word uniqueness and `head?`/`getLast?` descent characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2604_23211

open DihedralGroup

/-! ### Helpers for `ZMod 0` integer casting -/

private lemma zmodCast_zero : (ZMod.cast (0 : ZMod 0) : ℤ) = 0 := rfl

private lemma zmodCast_one : (ZMod.cast (1 : ZMod 0) : ℤ) = 1 := rfl

private lemma zmodCast_add (i j : ZMod 0) :
    (ZMod.cast (i + j) : ℤ) = (ZMod.cast i : ℤ) + (ZMod.cast j : ℤ) :=
  ZMod.cast_add (dvd_refl 0) i j

private lemma zmodCast_sub (i j : ZMod 0) :
    (ZMod.cast (i - j) : ℤ) = (ZMod.cast i : ℤ) - (ZMod.cast j : ℤ) :=
  ZMod.cast_sub (dvd_refl 0) i j

private lemma zmodCast_neg (i : ZMod 0) :
    (ZMod.cast (-i) : ℤ) = -(ZMod.cast i : ℤ) :=
  ZMod.cast_neg (dvd_refl 0) i

private lemma intCast_zmodCast (k : ZMod 0) : ((ZMod.cast k : ℤ) : ZMod 0) = k :=
  ZMod.intCast_zmod_cast k

private lemma zmodCast_injective : Function.Injective (ZMod.cast : ZMod 0 → ℤ) := by
  intro a b h
  rw [← intCast_zmodCast a, ← intCast_zmodCast b, h]

/-! ### Simple generators and computable Coxeter system on `DihedralGroup 0` -/

/-- The first simple reflection `s₀ = sr 0` of `DihedralGroup 0`. -/
def s0 : DihedralGroup 0 := .sr 0

/-- The second simple reflection `s₁ = sr 1` of `DihedralGroup 0`. -/
def s1 : DihedralGroup 0 := .sr 1

/-- Unfolding identity for `s0`. -/
theorem s0_def : s0 = .sr 0 := rfl

/-- Unfolding identity for `s1`. -/
theorem s1_def : s1 = .sr 1 := rfl

@[simp, grind =]
theorem s0_mul_s0 : s0 * s0 = 1 := by
  simp [s0]

@[simp, grind =]
theorem s1_mul_s1 : s1 * s1 = 1 := by
  simp [s1]

@[simp, grind =]
theorem s0_sq : s0 ^ 2 = 1 := by
  rw [sq, s0_mul_s0]

@[simp, grind =]
theorem s1_sq : s1 ^ 2 = 1 := by
  rw [sq, s1_mul_s1]

@[simp, grind =]
theorem inv_s0 : s0⁻¹ = s0 := by
  simp [s0]

@[simp, grind =]
theorem inv_s1 : s1⁻¹ = s1 := by
  simp [s1]

/-- The two simple reflections `s₀` and `s₁` of `DihedralGroup 0` are distinct. -/
@[simp]
theorem s0_ne_s1 : s0 ≠ s1 := by
  intro h
  have h01 : (0 : ZMod 0) = 1 := sr.inj (by simp [s0_def, s1_def] at h)
  have h01' : (0 : ℤ) = 1 := congrArg (ZMod.cast : ZMod 0 → ℤ) h01
  omega

@[simp, grind =]
theorem s0_mul_s1 : s0 * s1 = .r 1 := by
  simp [s0, s1]

@[simp, grind =]
theorem s1_mul_s0 : s1 * s0 = .r (-1) := by
  simp [s0, s1]

/-- The product `s₀ * s₁` has infinite order (`orderOf = 0`) in `DihedralGroup 0`. -/
theorem orderOf_s0_mul_s1 : orderOf (s0 * s1) = 0 := by
  rw [s0_mul_s1]
  exact DihedralGroup.orderOf_r_one

/-- Computable group homomorphism from `DihedralGroup 0` to `CoxeterMatrix.infiniteDihedral.Group`
sending `.sr 0` to simple reflection `0` and `.sr 1` to simple reflection `1`. -/
def toInfiniteCoxeterGroup : DihedralGroup 0 →* CoxeterMatrix.infiniteDihedral.Group :=
  TauCeti.dihedralHom
    (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_mul_simple_self 0)
    (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_mul_simple_self 1)
    (pow_zero _)

/-- Computable group homomorphism from `CoxeterMatrix.infiniteDihedral.Group` to `DihedralGroup 0`
sending simple reflection `0` to `.sr 0` and simple reflection `1` to `.sr 1`. -/
def ofInfiniteCoxeterGroup : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 0 :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift
    ⟨fun i ↦ if i = 0 then .sr 0 else .sr 1, by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.infiniteDihedral_apply]⟩

/-- Evaluation of `toInfiniteCoxeterGroup` on a rotation `.r k`. -/
theorem toInfiniteCoxeterGroup_r (k : ZMod 0) :
    toInfiniteCoxeterGroup (.r k) =
      (CoxeterMatrix.infiniteDihedral.simple 0 * CoxeterMatrix.infiniteDihedral.simple 1) ^
        (ZMod.cast k : ℤ) := by
  rw [toInfiniteCoxeterGroup, TauCeti.dihedralHom_r, CoxeterMatrix.toCoxeterSystem_simple]

/-- Evaluation of `toInfiniteCoxeterGroup` on a reflection `.sr k`. -/
theorem toInfiniteCoxeterGroup_sr (k : ZMod 0) :
    toInfiniteCoxeterGroup (.sr k) =
      CoxeterMatrix.infiniteDihedral.simple 0 *
        (CoxeterMatrix.infiniteDihedral.simple 0 * CoxeterMatrix.infiniteDihedral.simple 1) ^
          (ZMod.cast k : ℤ) := by
  rw [toInfiniteCoxeterGroup, TauCeti.dihedralHom_sr, CoxeterMatrix.toCoxeterSystem_simple]

@[simp]
theorem toInfiniteCoxeterGroup_s0 :
    toInfiniteCoxeterGroup s0 = CoxeterMatrix.infiniteDihedral.simple 0 := by
  rw [s0_def, toInfiniteCoxeterGroup_sr, zmodCast_zero, zpow_zero, mul_one]

@[simp]
theorem toInfiniteCoxeterGroup_s1 :
    toInfiniteCoxeterGroup s1 = CoxeterMatrix.infiniteDihedral.simple 1 := by
  rw [s1_def, toInfiniteCoxeterGroup_sr, zmodCast_one, zpow_one, ← mul_assoc,
    ← CoxeterMatrix.toCoxeterSystem_simple,
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_mul_simple_self, one_mul]

@[simp]
theorem ofInfiniteCoxeterGroup_simple_zero :
    ofInfiniteCoxeterGroup (CoxeterMatrix.infiniteDihedral.simple 0) = .sr 0 := by
  rw [ofInfiniteCoxeterGroup, ← CoxeterMatrix.toCoxeterSystem_simple,
    CoxeterSystem.lift_apply_simple]
  rfl

@[simp]
theorem ofInfiniteCoxeterGroup_simple_one :
    ofInfiniteCoxeterGroup (CoxeterMatrix.infiniteDihedral.simple 1) = .sr 1 := by
  rw [ofInfiniteCoxeterGroup, ← CoxeterMatrix.toCoxeterSystem_simple,
    CoxeterSystem.lift_apply_simple]
  rfl

/-- Computable group isomorphism `DihedralGroup 0 ≃* CoxeterMatrix.infiniteDihedral.Group`. -/
def infiniteCoxeterMulEquiv : DihedralGroup 0 ≃* CoxeterMatrix.infiniteDihedral.Group :=
  MonoidHom.toMulEquiv toInfiniteCoxeterGroup ofInfiniteCoxeterGroup
    (MonoidHom.ext fun g ↦ by
      cases g with
      | r k =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, toInfiniteCoxeterGroup_r, map_zpow, map_mul,
          ofInfiniteCoxeterGroup_simple_zero, ofInfiniteCoxeterGroup_simple_one, sr_mul_sr,
          sub_zero, r_one_zpow, ZMod.intCast_zmod_cast]
      | sr k =>
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, toInfiniteCoxeterGroup_sr, map_mul,
          map_zpow, map_mul, ofInfiniteCoxeterGroup_simple_zero, ofInfiniteCoxeterGroup_simple_one,
          sr_mul_sr, sub_zero, r_one_zpow, ZMod.intCast_zmod_cast, sr_mul_r, zero_add])
    (MonoidHom.ext fun x ↦ by
      have hid : toInfiniteCoxeterGroup.comp ofInfiniteCoxeterGroup =
          MonoidHom.id CoxeterMatrix.infiniteDihedral.Group := by
        apply CoxeterMatrix.infiniteDihedral.toCoxeterSystem.ext_simple
        intro i
        fin_cases i
        · change toInfiniteCoxeterGroup
            (ofInfiniteCoxeterGroup (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 0)) =
              CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 0
          rw [CoxeterMatrix.toCoxeterSystem_simple, ofInfiniteCoxeterGroup_simple_zero, ← s0_def,
            toInfiniteCoxeterGroup_s0]
        · change toInfiniteCoxeterGroup
            (ofInfiniteCoxeterGroup (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1)) =
              CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1
          rw [CoxeterMatrix.toCoxeterSystem_simple, ofInfiniteCoxeterGroup_simple_one, ← s1_def,
            toInfiniteCoxeterGroup_s1]
      exact DFunLike.congr_fun hid x)

@[simp]
theorem infiniteCoxeterMulEquiv_apply (g : DihedralGroup 0) :
    infiniteCoxeterMulEquiv g = toInfiniteCoxeterGroup g := rfl

@[simp]
theorem infiniteCoxeterMulEquiv_symm_apply (x : CoxeterMatrix.infiniteDihedral.Group) :
    infiniteCoxeterMulEquiv.symm x = ofInfiniteCoxeterGroup x := rfl

/-- Evaluation of `infiniteCoxeterMulEquiv` on `s0`. -/
theorem infiniteCoxeterMulEquiv_s0 :
    infiniteCoxeterMulEquiv s0 = CoxeterMatrix.infiniteDihedral.simple 0 :=
  toInfiniteCoxeterGroup_s0

/-- Evaluation of `infiniteCoxeterMulEquiv` on `s1`. -/
theorem infiniteCoxeterMulEquiv_s1 :
    infiniteCoxeterMulEquiv s1 = CoxeterMatrix.infiniteDihedral.simple 1 :=
  toInfiniteCoxeterGroup_s1

/-- Evaluation of `infiniteCoxeterMulEquiv.symm` on simple reflection `0`. -/
theorem infiniteCoxeterMulEquiv_symm_simple_zero :
    infiniteCoxeterMulEquiv.symm (CoxeterMatrix.infiniteDihedral.simple 0) = .sr 0 :=
  ofInfiniteCoxeterGroup_simple_zero

/-- Evaluation of `infiniteCoxeterMulEquiv.symm` on simple reflection `1`. -/
theorem infiniteCoxeterMulEquiv_symm_simple_one :
    infiniteCoxeterMulEquiv.symm (CoxeterMatrix.infiniteDihedral.simple 1) = .sr 1 :=
  ofInfiniteCoxeterGroup_simple_one

/-- Computable Coxeter system on `DihedralGroup 0` for `CoxeterMatrix.infiniteDihedral`. -/
def infiniteCoxeterSystem : CoxeterSystem CoxeterMatrix.infiniteDihedral (DihedralGroup 0) :=
  ⟨infiniteCoxeterMulEquiv⟩

/-- Unfolding identity for `infiniteCoxeterSystem`. -/
theorem infiniteCoxeterSystem_def :
    infiniteCoxeterSystem = ⟨infiniteCoxeterMulEquiv⟩ := rfl

@[simp, grind =]
theorem infiniteCoxeterSystem_simple_zero : infiniteCoxeterSystem.simple 0 = .sr 0 := by
  exact infiniteCoxeterMulEquiv_symm_simple_zero

@[simp, grind =]
theorem infiniteCoxeterSystem_simple_one : infiniteCoxeterSystem.simple 1 = .sr 1 := by
  exact infiniteCoxeterMulEquiv_symm_simple_one

/-- `DihedralGroup 0` is a Coxeter group via `infiniteCoxeterSystem` (scoped to this namespace). -/
scoped instance instIsCoxeterGroupZero : IsCoxeterGroup (DihedralGroup 0) :=
  ⟨Fin 2, CoxeterMatrix.infiniteDihedral, ⟨infiniteCoxeterSystem⟩⟩

/-- Closed-form product of the alternating word `alternatingWord 0 1 m` in `DihedralGroup 0`. -/
theorem wordProd_alternatingWord_zero_one (m : ℕ) :
    infiniteCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (0 : Fin 2) 1 m) =
      if Even m then .r ((m / 2 : ℕ) : ZMod 0) else .sr ((m / 2 + 1 : ℕ) : ZMod 0) := by
  rw [infiniteCoxeterSystem.prod_alternatingWord_eq_mul_pow,
    infiniteCoxeterSystem_simple_zero, infiniteCoxeterSystem_simple_one]
  split_ifs with hm
  · simp [r_pow]
  · simp [r_pow, Nat.cast_add, add_comm]

/-- Closed-form product of the alternating word `alternatingWord 1 0 m` in `DihedralGroup 0`. -/
theorem wordProd_alternatingWord_one_zero (m : ℕ) :
    infiniteCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (1 : Fin 2) 0 m) =
      if Even m then .r (-((m / 2 : ℕ) : ZMod 0)) else .sr (-((m / 2 : ℕ) : ZMod 0)) := by
  rw [infiniteCoxeterSystem.prod_alternatingWord_eq_mul_pow,
    infiniteCoxeterSystem_simple_zero, infiniteCoxeterSystem_simple_one]
  have hpow : (sr (1 : ZMod 0) * sr 0) ^ (m / 2) = r (-((m / 2 : ℕ) : ZMod 0)) := by
    rw [sr_mul_sr, zero_sub, r_pow, neg_one_mul]
  split_ifs with hm
  · rw [one_mul, hpow]
  · rw [hpow, sr_mul_r, zero_add]

/-! ### Explicit length, reduced words, uniqueness, and descents -/

/-- Closed-form computable length of an element of `DihedralGroup 0`. -/
def explicitLength : DihedralGroup 0 → ℕ
  | .r k => 2 * (ZMod.cast k : ℤ).natAbs
  | .sr k =>
    if (0 : ℤ) < (ZMod.cast k : ℤ) then 2 * (ZMod.cast k : ℤ).natAbs - 1
    else 2 * (ZMod.cast k : ℤ).natAbs + 1

/-- Unfolding identity for `explicitLength`. -/
theorem explicitLength_def (g : DihedralGroup 0) :
    explicitLength g =
      match g with
      | .r k => 2 * (ZMod.cast k : ℤ).natAbs
      | .sr k =>
        if (0 : ℤ) < (ZMod.cast k : ℤ) then 2 * (ZMod.cast k : ℤ).natAbs - 1
        else 2 * (ZMod.cast k : ℤ).natAbs + 1 := by
  cases g <;> rfl

@[simp, grind =]
theorem explicitLength_r (k : ZMod 0) :
    explicitLength (.r k) = 2 * (ZMod.cast k : ℤ).natAbs := rfl

/-- Evaluation of `explicitLength` on a reflection `.sr k`. -/
theorem explicitLength_sr (k : ZMod 0) :
    explicitLength (.sr k) =
      if (0 : ℤ) < (ZMod.cast k : ℤ) then 2 * (ZMod.cast k : ℤ).natAbs - 1
      else 2 * (ZMod.cast k : ℤ).natAbs + 1 := rfl

/-- Evaluation of `explicitLength` on a reflection `.sr k` with positive integer parameter. -/
theorem explicitLength_sr_of_pos {k : ZMod 0} (hk : (0 : ℤ) < (ZMod.cast k : ℤ)) :
    explicitLength (.sr k) = 2 * (ZMod.cast k : ℤ).natAbs - 1 := by
  rw [explicitLength_sr, ite_eq_left hk]

/-- Evaluation of `explicitLength` on a reflection `.sr k` with nonpositive integer parameter. -/
theorem explicitLength_sr_of_nonpos {k : ZMod 0} (hk : (ZMod.cast k : ℤ) ≤ 0) :
    explicitLength (.sr k) = 2 * (ZMod.cast k : ℤ).natAbs + 1 := by
  rw [explicitLength_sr, ite_eq_right (not_lt.mpr hk)]

@[simp, grind =]
theorem explicitLength_one : explicitLength 1 = 0 := by
  rw [one_def, explicitLength_r, zmodCast_zero, Int.natAbs_zero, mul_zero]

@[simp, grind =]
theorem explicitLength_s0 : explicitLength s0 = 1 := by
  rw [s0_def, explicitLength_sr_of_nonpos (by rw [zmodCast_zero])]
  rw [zmodCast_zero, Int.natAbs_zero, mul_zero, zero_add]

@[simp, grind =]
theorem explicitLength_s1 : explicitLength s1 = 1 := by
  rw [s1_def, explicitLength_sr_of_pos (by rw [zmodCast_one]; omega)]
  rw [zmodCast_one]
  rfl

@[simp, grind =]
theorem explicitLength_inv (g : DihedralGroup 0) : explicitLength g⁻¹ = explicitLength g := by
  cases g with
  | r k => rw [inv_r, explicitLength_r, explicitLength_r, zmodCast_neg, Int.natAbs_neg]
  | sr k => rw [inv_sr]

/-- An element of `DihedralGroup 0` has `explicitLength` zero if and only if it is `1`. -/
theorem explicitLength_eq_zero_iff {g : DihedralGroup 0} : explicitLength g = 0 ↔ g = 1 := by
  cases g with
  | r k =>
    rw [explicitLength_r, one_def, r.injEq]
    constructor
    · intro h
      have h0 : (ZMod.cast k : ℤ) = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact zmodCast_injective (h0.trans zmodCast_zero.symm)
    · rintro rfl
      rw [zmodCast_zero, Int.natAbs_zero, mul_zero]
  | sr k =>
    rw [explicitLength_sr]
    constructor
    · intro h
      split_ifs at h with hk
      · omega
    · intro h
      cases h

/-- An element of `DihedralGroup 0` has even `explicitLength` if and only if it is a rotation. -/
theorem even_explicitLength_iff {g : DihedralGroup 0} :
    Even (explicitLength g) ↔ ∃ k : ZMod 0, g = .r k := by
  cases g with
  | r k =>
    rw [explicitLength_r]
    exact iff_of_true (even_two_mul _) ⟨k, rfl⟩
  | sr k =>
    refine iff_of_false ?_ ?_
    · rw [explicitLength_sr]
      split_ifs with hk
      · rw [Nat.even_iff]
        omega
      · rw [Nat.even_iff]
        omega
    · rintro ⟨_, h⟩
      cases h

/-- An element of `DihedralGroup 0` has odd `explicitLength` if and only if it is a reflection. -/
theorem odd_explicitLength_iff {g : DihedralGroup 0} :
    Odd (explicitLength g) ↔ ∃ k : ZMod 0, g = .sr k := by
  cases g with
  | r k =>
    refine iff_of_false ?_ ?_
    · rw [explicitLength_r, Nat.odd_iff]
      omega
    · rintro ⟨_, h⟩
      cases h
  | sr k =>
    refine iff_of_true ?_ ⟨k, rfl⟩
    rw [explicitLength_sr]
    split_ifs with hk <;> rw [Nat.odd_iff] <;> omega

/-- Canonical reduced word in `Fin 2` spelling an element of `DihedralGroup 0`. -/
def reducedWord : DihedralGroup 0 → List (Fin 2)
  | .r k =>
    if (0 : ℤ) ≤ (ZMod.cast k : ℤ) then
      CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs)
    else
      CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs)
  | .sr k =>
    if (0 : ℤ) < (ZMod.cast k : ℤ) then
      CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs - 1)
    else
      CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs + 1)

/-- Unfolding identity for `reducedWord`. -/
theorem reducedWord_def (g : DihedralGroup 0) :
    reducedWord g =
      match g with
      | .r k =>
        if (0 : ℤ) ≤ (ZMod.cast k : ℤ) then
          CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs)
        else
          CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs)
      | .sr k =>
        if (0 : ℤ) < (ZMod.cast k : ℤ) then
          CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs - 1)
        else
          CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs + 1) := by
  cases g <;> rfl

/-- Evaluation of `reducedWord` on a rotation `.r k`. -/
theorem reducedWord_r (k : ZMod 0) :
    reducedWord (.r k) =
      if (0 : ℤ) ≤ (ZMod.cast k : ℤ) then
        CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs)
      else
        CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs) := rfl

/-- Evaluation of `reducedWord` on a reflection `.sr k`. -/
theorem reducedWord_sr (k : ZMod 0) :
    reducedWord (.sr k) =
      if (0 : ℤ) < (ZMod.cast k : ℤ) then
        CoxeterSystem.alternatingWord (0 : Fin 2) 1 (2 * (ZMod.cast k : ℤ).natAbs - 1)
      else
        CoxeterSystem.alternatingWord (1 : Fin 2) 0 (2 * (ZMod.cast k : ℤ).natAbs + 1) := rfl

@[simp]
theorem reducedWord_one : reducedWord 1 = [] := by
  rw [one_def, reducedWord_r, zmodCast_zero, Int.natAbs_zero, mul_zero, ite_eq_left le_rfl]
  rfl

@[simp]
theorem reducedWord_s0 : reducedWord s0 = [0] := by
  rw [s0_def, reducedWord_sr, zmodCast_zero, ite_eq_right (lt_irrefl _), Int.natAbs_zero,
    mul_zero, zero_add]
  rfl

@[simp]
theorem reducedWord_s1 : reducedWord s1 = [1] := by
  rw [s1_def, reducedWord_sr, zmodCast_one, ite_eq_left zero_lt_one]
  rfl

@[simp, grind =]
theorem length_reducedWord (g : DihedralGroup 0) :
    (reducedWord g).length = explicitLength g := by
  cases g with
  | r k =>
    rw [reducedWord_r, explicitLength_r]
    split_ifs <;> exact CoxeterSystem.length_alternatingWord _ _ _
  | sr k =>
    rw [reducedWord_sr, explicitLength_sr]
    split_ifs <;> exact CoxeterSystem.length_alternatingWord _ _ _

private lemma natAbs_natCast_eq_of_nonneg (k : ZMod 0) (hk : 0 ≤ (ZMod.cast k : ℤ)) :
    (((ZMod.cast k : ℤ).natAbs : ℕ) : ZMod 0) = k := by
  conv_rhs => rw [← intCast_zmodCast k]
  exact congrArg (Int.cast : ℤ → ZMod 0) (Int.natAbs_of_nonneg hk)

private lemma neg_natAbs_natCast_eq_of_nonpos (k : ZMod 0) (hk : (ZMod.cast k : ℤ) ≤ 0) :
    -(((ZMod.cast k : ℤ).natAbs : ℕ) : ZMod 0) = k := by
  have h : -((ZMod.cast k : ℤ).natAbs : ℤ) = (ZMod.cast k : ℤ) := by
    rw [Int.ofNat_natAbs_of_nonpos hk, neg_neg]
  conv_rhs => rw [← intCast_zmodCast k]
  rw [← Int.cast_natCast, ← Int.cast_neg]
  exact congrArg (Int.cast : ℤ → ZMod 0) h

@[simp, grind =]
theorem wordProd_reducedWord (g : DihedralGroup 0) :
    infiniteCoxeterSystem.wordProd (reducedWord g) = g := by
  cases g with
  | r k =>
    rw [reducedWord_r]
    split_ifs with hk
    · rw [wordProd_alternatingWord_zero_one, ite_eq_left (even_two_mul _),
        Nat.mul_div_right _ zero_lt_two, natAbs_natCast_eq_of_nonneg k hk]
    · rw [wordProd_alternatingWord_one_zero, ite_eq_left (even_two_mul _),
        Nat.mul_div_right _ zero_lt_two, neg_natAbs_natCast_eq_of_nonpos k (by omega)]
  | sr k =>
    rw [reducedWord_sr]
    split_ifs with hk
    · have hodd : ¬ Even (2 * (ZMod.cast k : ℤ).natAbs - 1) := by
        rw [Nat.even_iff]
        omega
      have hdiv : (2 * (ZMod.cast k : ℤ).natAbs - 1) / 2 + 1 = (ZMod.cast k : ℤ).natAbs := by
        omega
      rw [wordProd_alternatingWord_zero_one, ite_eq_right hodd, hdiv,
        natAbs_natCast_eq_of_nonneg k hk.le]
    · have hodd : ¬ Even (2 * (ZMod.cast k : ℤ).natAbs + 1) := by
        rw [Nat.even_iff]
        omega
      have hdiv : (2 * (ZMod.cast k : ℤ).natAbs + 1) / 2 = (ZMod.cast k : ℤ).natAbs := by
        omega
      rw [wordProd_alternatingWord_one_zero, ite_eq_right hodd, hdiv,
        neg_natAbs_natCast_eq_of_nonpos k (not_lt.mp hk)]

private lemma isReduced_alternatingWord_zero_one (m : ℕ) :
    infiniteCoxeterSystem.IsReduced (CoxeterSystem.alternatingWord (0 : Fin 2) 1 m) := by
  rw [← CoxeterSystem.dihedralAltWord_one]
  exact infiniteCoxeterSystem.isReduced_infiniteDihedral_dihedralAltWord 1 m

private lemma isReduced_alternatingWord_one_zero (m : ℕ) :
    infiniteCoxeterSystem.IsReduced (CoxeterSystem.alternatingWord (1 : Fin 2) 0 m) := by
  rw [← CoxeterSystem.dihedralAltWord_zero]
  exact infiniteCoxeterSystem.isReduced_infiniteDihedral_dihedralAltWord 0 m

/-- Every canonical word `reducedWord g` is reduced in `infiniteCoxeterSystem`. -/
theorem isReduced_reducedWord (g : DihedralGroup 0) :
    infiniteCoxeterSystem.IsReduced (reducedWord g) := by
  cases g with
  | r k =>
    rw [reducedWord_r]
    split_ifs
    · exact isReduced_alternatingWord_zero_one _
    · exact isReduced_alternatingWord_one_zero _
  | sr k =>
    rw [reducedWord_sr]
    split_ifs
    · exact isReduced_alternatingWord_zero_one _
    · exact isReduced_alternatingWord_one_zero _

/-- The Coxeter length of `g` equals the length of `reducedWord g`. -/
theorem length_infiniteCoxeterSystem_eq_length_reducedWord (g : DihedralGroup 0) :
    infiniteCoxeterSystem.length g = (reducedWord g).length := by
  conv_lhs => rw [← wordProd_reducedWord g]
  exact (isReduced_reducedWord g).eq

@[simp, grind =]
theorem length_infiniteCoxeterSystem_eq_explicitLength (g : DihedralGroup 0) :
    infiniteCoxeterSystem.length g = explicitLength g := by
  rw [length_infiniteCoxeterSystem_eq_length_reducedWord, length_reducedWord]

/-- Any reduced word spelling `g : DihedralGroup 0` equals `reducedWord g`. -/
theorem eq_reducedWord_of_isReduced {ω : List (Fin 2)} {g : DihedralGroup 0}
    (hred : infiniteCoxeterSystem.IsReduced ω)
    (hprod : infiniteCoxeterSystem.wordProd ω = g) : ω = reducedWord g := by
  have hmem : ∀ j : Fin 2, j ∈ ω → j = 0 ∨ j = 1 := fun j _ ↦ by
    fin_cases j <;> simp
  have hmem_red : ∀ j : Fin 2, j ∈ reducedWord g → j = 0 ∨ j = 1 := fun j _ ↦ by
    fin_cases j <;> simp
  have hlen : ω.length = (reducedWord g).length := by
    rw [← hred.eq, hprod, length_infiniteCoxeterSystem_eq_length_reducedWord]
  rcases Nat.eq_zero_or_pos ω.length with h0 | hpos
  · have h0' : (reducedWord g).length = 0 := hlen.symm.trans h0
    rw [List.length_eq_zero_iff.mp h0, List.length_eq_zero_iff.mp h0']
  · have hω := infiniteCoxeterSystem.eq_alternatingWord_or_of_isReduced hred (fun j hj ↦ hmem j hj)
    have hrw := infiniteCoxeterSystem.eq_alternatingWord_or_of_isReduced (isReduced_reducedWord g)
      (fun j hj ↦ hmem_red j hj)
    rw [← hlen] at hrw
    have hneq :
        infiniteCoxeterSystem.wordProd (CoxeterSystem.alternatingWord (0 : Fin 2) 1 ω.length) ≠
          infiniteCoxeterSystem.wordProd
            (CoxeterSystem.alternatingWord (1 : Fin 2) 0 ω.length) := by
      intro heq
      rw [← CoxeterSystem.dihedralAltWord_one, ← CoxeterSystem.dihedralAltWord_zero, eq_comm,
        infiniteCoxeterSystem.wordProd_infiniteDihedral_dihedralAltWord_eq_iff] at heq
      omega
    rcases hω with hω | hω <;> rcases hrw with hrw | hrw
    · exact hω.trans hrw.symm
    · exfalso
      apply hneq
      rw [← hω, ← hrw, hprod, wordProd_reducedWord]
    · exfalso
      apply hneq
      rw [← hrw, ← hω, hprod, wordProd_reducedWord]
    · exact hω.trans hrw.symm

/-- The canonical reduced word of `g⁻¹` is the reverse of `reducedWord g`. -/
theorem reducedWord_inv (g : DihedralGroup 0) : reducedWord g⁻¹ = (reducedWord g).reverse := by
  symm
  refine eq_reducedWord_of_isReduced (isReduced_reducedWord g).reverse ?_
  rw [infiniteCoxeterSystem.wordProd_reverse, wordProd_reducedWord]

/-- If `i` is a left descent of `g`, then `reducedWord g = i :: reducedWord (sᵢ * g)`. -/
theorem reducedWord_simple_mul_of_isLeftDescent {g : DihedralGroup 0} {i : Fin 2}
    (hd : infiniteCoxeterSystem.IsLeftDescent g i) :
    reducedWord g = i :: reducedWord (infiniteCoxeterSystem.simple i * g) := by
  symm
  refine eq_reducedWord_of_isReduced
    (infiniteCoxeterSystem.isReduced_cons_of_isLeftDescent hd (isReduced_reducedWord _)
      (wordProd_reducedWord _)) ?_
  rw [infiniteCoxeterSystem.wordProd_cons, wordProd_reducedWord,
    infiniteCoxeterSystem.simple_mul_simple_cancel_left]

/-- An index `i : Fin 2` is a left descent of `g` if and only if `reducedWord g` begins with `i`. -/
theorem isLeftDescent_iff_head_reducedWord (g : DihedralGroup 0) (i : Fin 2) :
    infiniteCoxeterSystem.IsLeftDescent g i ↔ (reducedWord g).head? = some i := by
  constructor
  · intro hd
    rw [reducedWord_simple_mul_of_isLeftDescent hd, List.head?_cons]
  · intro hhead
    cases hrw : reducedWord g with
    | nil =>
      rw [hrw] at hhead
      cases hhead
    | cons a σ =>
      rw [hrw, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hred : infiniteCoxeterSystem.IsReduced (a :: σ) := hrw ▸ isReduced_reducedWord g
      have hprod : infiniteCoxeterSystem.wordProd (a :: σ) = g := by
        rw [← hrw, wordProd_reducedWord]
      simpa only [hprod] using hred.isLeftDescent_wordProd_cons

/-- An index `i : Fin 2` is a right descent of `g` if and only if `reducedWord g` ends with `i`. -/
theorem isRightDescent_iff_getLast_reducedWord (g : DihedralGroup 0) (i : Fin 2) :
    infiniteCoxeterSystem.IsRightDescent g i ↔ (reducedWord g).getLast? = some i := by
  rw [← infiniteCoxeterSystem.isLeftDescent_inv_iff, isLeftDescent_iff_head_reducedWord,
    reducedWord_inv, List.head?_reverse]

/-- Lengths add for a product `u * v` in `DihedralGroup 0` if and only if `u` has no right descent
matching a left descent of `v`. -/
theorem length_mul_eq_add_iff_disjoint_descents (u v : DihedralGroup 0) :
    infiniteCoxeterSystem.length (u * v) =
      infiniteCoxeterSystem.length u + infiniteCoxeterSystem.length v ↔
      ∀ i : Fin 2, ¬ (infiniteCoxeterSystem.IsRightDescent u i ∧
        infiniteCoxeterSystem.IsLeftDescent v i) := by
  constructor
  · intro hlen i ⟨hu, hv⟩
    have hu' := infiniteCoxeterSystem.isRightDescent_iff.mp hu
    have hv' := infiniteCoxeterSystem.isLeftDescent_iff.mp hv
    have hle := infiniteCoxeterSystem.length_mul_le
      (u * infiniteCoxeterSystem.simple i) (infiniteCoxeterSystem.simple i * v)
    rw [mul_assoc, ← mul_assoc (infiniteCoxeterSystem.simple i),
      infiniteCoxeterSystem.simple_mul_simple_self, one_mul] at hle
    omega
  · intro hdisj
    have hchain_u : (reducedWord u).IsChain (· ≠ ·) := (isReduced_reducedWord u).isChain_ne
    have hchain_v : (reducedWord v).IsChain (· ≠ ·) := (isReduced_reducedWord v).isChain_ne
    have hchain : (reducedWord u ++ reducedWord v).IsChain (· ≠ ·) := by
      refine List.isChain_append.mpr ⟨hchain_u, hchain_v, fun a ha b hb heq ↦ ?_⟩
      subst heq
      exact hdisj a
        ⟨(isRightDescent_iff_getLast_reducedWord u a).mpr (Option.mem_def.mp ha),
          (isLeftDescent_iff_head_reducedWord v a).mpr (Option.mem_def.mp hb)⟩
    have hmem : ∀ j ∈ reducedWord u ++ reducedWord v, j = (0 : Fin 2) ∨ j = 1 := fun j _ ↦ by
      fin_cases j <;> simp
    have hred : infiniteCoxeterSystem.IsReduced (reducedWord u ++ reducedWord v) := by
      rcases CoxeterSystem.eq_alternatingWord_or_of_forall_mem_pair hmem hchain with h | h <;>
        rw [h]
      · exact isReduced_alternatingWord_zero_one _
      · exact isReduced_alternatingWord_one_zero _
    have hprod : infiniteCoxeterSystem.wordProd (reducedWord u ++ reducedWord v) = u * v := by
      rw [infiniteCoxeterSystem.wordProd_append, wordProd_reducedWord, wordProd_reducedWord]
    rw [← hprod, hred.eq, List.length_append,
      length_infiniteCoxeterSystem_eq_length_reducedWord,
      length_infiniteCoxeterSystem_eq_length_reducedWord]

/-- An element of `DihedralGroup 0` has even Coxeter length if and only if it is a rotation. -/
theorem even_length_infiniteCoxeterSystem_iff {g : DihedralGroup 0} :
    Even (infiniteCoxeterSystem.length g) ↔ ∃ k : ZMod 0, g = .r k := by
  rw [length_infiniteCoxeterSystem_eq_explicitLength, even_explicitLength_iff]

/-- An element of `DihedralGroup 0` has odd Coxeter length if and only if it is a reflection. -/
theorem odd_length_infiniteCoxeterSystem_iff {g : DihedralGroup 0} :
    Odd (infiniteCoxeterSystem.length g) ↔ ∃ k : ZMod 0, g = .sr k := by
  rw [length_infiniteCoxeterSystem_eq_explicitLength, odd_explicitLength_iff]

/-- Any element of `DihedralGroup 0` has at most one left descent. -/
theorem isLeftDescent_unique {g : DihedralGroup 0} {i j : Fin 2}
    (hi : infiniteCoxeterSystem.IsLeftDescent g i)
    (hj : infiniteCoxeterSystem.IsLeftDescent g j) : i = j := by
  have hi' := (isLeftDescent_iff_head_reducedWord g i).mp hi
  have hj' := (isLeftDescent_iff_head_reducedWord g j).mp hj
  exact Option.some.inj (hi'.symm.trans hj')

/-- Any element of `DihedralGroup 0` has at most one right descent. -/
theorem isRightDescent_unique {g : DihedralGroup 0} {i j : Fin 2}
    (hi : infiniteCoxeterSystem.IsRightDescent g i)
    (hj : infiniteCoxeterSystem.IsRightDescent g j) : i = j := by
  have hi' := (isRightDescent_iff_getLast_reducedWord g i).mp hi
  have hj' := (isRightDescent_iff_getLast_reducedWord g j).mp hj
  exact Option.some.inj (hi'.symm.trans hj')

end Papers.arxiv_2604_23211
