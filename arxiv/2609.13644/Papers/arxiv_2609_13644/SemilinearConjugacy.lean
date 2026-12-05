module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Na Zhang, "Basis Rigidity of
   the AES S-box and Generic Rigidity of Inversion under Affine Transformations",
   arXiv:2609.13644 (v1), https://arxiv.org/abs/2609.13644. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13644.Defs
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import PaperLib.FieldTheory.Finite.FrobeniusOrbitPairing
import TauCeti.FieldTheory.Finite.MinpolyOrbit

/-!
# Conjugacy of Semilinear Candidates and Conjugator Cosets

This module formalizes Sections 3.1 and 3.2 of `arXiv:2609.13644v1` under standard Lean axioms:

1. **Conjugator cosets (`stabilizer_as_conjugacy`, `\label{lem:conjugator-cosets}`)**: for elements
   `T, U` of a group `G`, the conjugator set `\mathcal{C}(T, U) = \{A \in G : A^{-1} T A = U\}`
   is empty when `T` and `U` are not conjugate, and otherwise equals both the left coset
   `A_0 C_G(U)` and the right coset `C_G(T) A_0` for any `A_0 \in \mathcal{C}(T, U)`, giving
   `|\mathcal{C}(T, U)| = |C_G(T)| = |C_G(U)|`.
2. **Powers and conjugacy of semilinear candidates (`subsec:semilinear-conjugacy`)**: for
   `a \in F^\times` and `0 \le r < n = [F : \mathbb{F}_2]` with `d_r = \gcd(n, r)`,
   `K_r = \mathbb{F}_{2^{d_r}}`, and relative norm `z_{a,r} = N_{F/K_r}(a)`:
   * `\label{lem:semilinear-power}`: `T_{a,r}^{n/d_r} = M_{z_{a,r}}` and
     `U_{a,r}^{n/d_r} = M_{z_{a,r}^{-1}}`.
   * `\label{lem:multiplication-conjugacy}`: for `z, w \in K_r^\times`, `M_z` and `M_w` are
     conjugate in `\mathrm{GL}_{\mathbb{F}_2}(F)` if and only if `w = z^{2^k}` for some
     `0 \le k < d_r`.
   * `\label{thm:semilinear-conjugacy}`: `T_{a,r}` and `U_{a,r}` are conjugate if and only if
     `z_{a,r}^{-1} = z_{a,r}^{2^k}` (equivalently `z_{a,r}^{2^k + 1} = 1`) for some `0 \le k < d_r`.
   * `\label{cor:conjugacy-indicator}`: whenever `T_{a,r}` and `U_{a,r}` are conjugate,
     `\mathrm{ord}(z_{a,r}) \mid 2^k + 1` for some `0 \le k < d_r`.

## Main declarations

* `Papers.arxiv_2609_13644.conjugatorSet`, `Papers.arxiv_2609_13644.groupCentralizer`:
  conjugator set `\mathcal{C}(T, U)` and centralizer subgroup `C_G(T)`.
* `Papers.arxiv_2609_13644.conjugatorSet_eq_empty_of_not_isConj`,
  `Papers.arxiv_2609_13644.conjugatorSet_eq_leftCoset`,
  `Papers.arxiv_2609_13644.conjugatorSet_eq_rightCoset`,
  `Papers.arxiv_2609_13644.natCard_conjugatorSet_of_mem`: conjugator coset and cardinality
  identities (`\label{lem:conjugator-cosets}`).
* `Papers.arxiv_2609_13644.subIndex`, `Papers.arxiv_2609_13644.normSubfield`,
  `Papers.arxiv_2609_13644.relNormCand`, `Papers.arxiv_2609_13644.relNormCandUnit`,
  `Papers.arxiv_2609_13644.relNormCandFieldUnit`: subfield index `d_r = \gcd(n, r)`,
  intermediate field `K_r`, and relative norm `z_{a,r} = N_{F/K_r}(a)`.
* `Papers.arxiv_2609_13644.semilinearCand_pow_div_gcd`,
  `Papers.arxiv_2609_13644.semilinearConjCand_pow_div_gcd`: `(n/d_r)`-th power formulas
  (`\label{lem:semilinear-power}`).
* `Papers.arxiv_2609_13644.isConj_mulLinearEquiv_iff`: conjugacy criterion for multiplication
  maps (`\label{lem:multiplication-conjugacy}`).
* `Papers.arxiv_2609_13644.isConj_semilinearCand_iff_inv_eq_pow`,
  `Papers.arxiv_2609_13644.isConj_semilinearCand_iff_pow_eq_one`,
  `Papers.arxiv_2609_13644.isConj_semilinearCand_semilinearConjCand_iff`: conjugacy criterion
  for semilinear candidates (`\label{thm:semilinear-conjugacy}`).
* `Papers.arxiv_2609_13644.orderOf_relNormCandUnit_dvd_of_isConj`: multiplicative order
  divisibility indicator (`\label{cor:conjugacy-indicator}`).

## Source correspondence

* `main.tex` (`arXiv:2609.13644v1`):
  * `\label{lem:conjugator-cosets}`: `conjugatorSet`, `groupCentralizer`,
    `conjugatorSet_eq_empty_of_not_isConj`, `conjugatorSet_eq_leftCoset`,
    `conjugatorSet_eq_rightCoset`, `natCard_conjugatorSet_of_mem`
  * `\label{lem:semilinear-power}`: `subIndex`, `normSubfield`, `relNormCand`,
    `relNormCandUnit`, `relNormCandFieldUnit`, `semilinearCand_pow_div_gcd`,
    `semilinearConjCand_pow_div_gcd`
  * `\label{lem:multiplication-conjugacy}`: `isConj_mulLinearEquiv_iff`
  * `\label{thm:semilinear-conjugacy}`: `isConj_semilinearCand_iff_inv_eq_pow`,
    `isConj_semilinearCand_iff_pow_eq_one`, `isConj_semilinearCand_semilinearConjCand_iff`
  * `\label{cor:conjugacy-indicator}`: `orderOf_relNormCandUnit_dvd_of_isConj`
-/

public section

namespace Papers.arxiv_2609_13644

/-! ### 1. Conjugator Sets and Coset Structure (`lem:conjugator-cosets`) -/

section ConjugatorCosets

variable {G : Type*} [Group G]

/-- The conjugator set `\mathcal{C}(T, U) = \{A \in G : A^{-1} T A = U\}` of two elements
`T, U` in a group `G`. -/
def conjugatorSet (T U : G) : Set G :=
  {A : G | A⁻¹ * T * A = U}

theorem conjugatorSet_def (T U : G) :
    conjugatorSet T U = {A : G | A⁻¹ * T * A = U} := by
  unfold conjugatorSet
  rfl

@[simp, grind =]
theorem mem_conjugatorSet {T U A : G} :
    A ∈ conjugatorSet T U ↔ A⁻¹ * T * A = U := by
  unfold conjugatorSet
  rfl

/-- The group centralizer `C_G(T) = \{C \in G : C T = T C\}` as a subgroup of `G`. -/
def groupCentralizer (T : G) : Subgroup G :=
  Subgroup.centralizer {T}

theorem groupCentralizer_def (T : G) :
    groupCentralizer T = Subgroup.centralizer {T} := by
  unfold groupCentralizer
  rfl

@[simp, grind =]
theorem mem_groupCentralizer_iff {T C : G} :
    C ∈ groupCentralizer T ↔ C * T = T * C := by
  simp only [groupCentralizer, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  exact eq_comm

/-- If `T` and `U` are not conjugate in `G`, then `\mathcal{C}(T, U) = \varnothing`
(`\label{lem:conjugator-cosets}`). -/
theorem conjugatorSet_eq_empty_of_not_isConj {T U : G} (h : ¬ IsConj T U) :
    conjugatorSet T U = ∅ := by
  ext A
  simp only [mem_conjugatorSet, Set.mem_empty_iff_false, iff_false]
  intro hA
  apply h
  refine ⟨⟨A⁻¹, A, inv_mul_cancel A, mul_inv_cancel A⟩, ?_⟩
  change A⁻¹ * T = U * A⁻¹
  calc
    A⁻¹ * T = (A⁻¹ * T * A) * A⁻¹ := by group
    _ = U * A⁻¹ := by rw [hA]

/-- Left-coset description `\mathcal{C}(T, U) = A_0 C_G(U)` for any `A_0 \in \mathcal{C}(T, U)`
(`\label{lem:conjugator-cosets}`). -/
theorem conjugatorSet_eq_leftCoset {T U A₀ : G} (hA₀ : A₀ ∈ conjugatorSet T U) :
    conjugatorSet T U = (fun C ↦ A₀ * C) '' (groupCentralizer U : Set G) := by
  rw [mem_conjugatorSet] at hA₀
  ext A
  simp only [mem_conjugatorSet, Set.mem_image, SetLike.mem_coe, mem_groupCentralizer_iff]
  constructor
  · intro hA
    refine ⟨A₀⁻¹ * A, ?_, mul_inv_cancel_left A₀ A⟩
    calc
      (A₀⁻¹ * A) * U = A₀⁻¹ * A * (A⁻¹ * T * A) := by rw [hA]
      _ = (A₀⁻¹ * T * A₀) * (A₀⁻¹ * A) := by group
      _ = U * (A₀⁻¹ * A) := by rw [hA₀]
  · rintro ⟨C, hC, rfl⟩
    calc
      (A₀ * C)⁻¹ * T * (A₀ * C) = C⁻¹ * (A₀⁻¹ * T * A₀) * C := by group
      _ = C⁻¹ * U * C := by rw [hA₀]
      _ = C⁻¹ * (U * C) := by rw [mul_assoc]
      _ = C⁻¹ * (C * U) := by rw [← hC]
      _ = U := inv_mul_cancel_left C U

/-- Right-coset description `\mathcal{C}(T, U) = C_G(T) A_0` for any `A_0 \in \mathcal{C}(T, U)`
(`\label{lem:conjugator-cosets}`). -/
theorem conjugatorSet_eq_rightCoset {T U A₀ : G} (hA₀ : A₀ ∈ conjugatorSet T U) :
    conjugatorSet T U = (fun C ↦ C * A₀) '' (groupCentralizer T : Set G) := by
  rw [mem_conjugatorSet] at hA₀
  ext A
  simp only [mem_conjugatorSet, Set.mem_image, SetLike.mem_coe, mem_groupCentralizer_iff]
  constructor
  · intro hA
    refine ⟨A * A₀⁻¹, ?_, inv_mul_cancel_right A A₀⟩
    calc
      (A * A₀⁻¹) * T = A * (A₀⁻¹ * T * A₀) * A₀⁻¹ := by group
      _ = A * U * A₀⁻¹ := by rw [hA₀]
      _ = A * (A⁻¹ * T * A) * A₀⁻¹ := by rw [hA]
      _ = T * (A * A₀⁻¹) := by group
  · rintro ⟨C, hC, rfl⟩
    calc
      (C * A₀)⁻¹ * T * (C * A₀) = A₀⁻¹ * (C⁻¹ * T * C) * A₀ := by group
      _ = A₀⁻¹ * (C⁻¹ * (T * C)) * A₀ := by rw [mul_assoc C⁻¹ T C]
      _ = A₀⁻¹ * (C⁻¹ * (C * T)) * A₀ := by rw [← hC]
      _ = A₀⁻¹ * T * A₀ := by rw [inv_mul_cancel_left]
      _ = U := hA₀

/-- Cardinality equality `|\mathcal{C}(T, U)| = |C_G(T)| = |C_G(U)|` whenever
`A_0 \in \mathcal{C}(T, U)` (`\label{lem:conjugator-cosets}`). -/
theorem natCard_conjugatorSet_of_mem {T U A₀ : G} (hA₀ : A₀ ∈ conjugatorSet T U) :
    Nat.card (conjugatorSet T U) = Nat.card (groupCentralizer T) ∧
      Nat.card (groupCentralizer T) = Nat.card (groupCentralizer U) := by
  have hleft : Nat.card (conjugatorSet T U) = Nat.card (groupCentralizer U) := by
    rw [conjugatorSet_eq_leftCoset hA₀]
    exact Nat.card_congr
      (Equiv.Set.image (fun C ↦ A₀ * C) (groupCentralizer U : Set G) (mul_right_injective A₀)).symm
  have hright : Nat.card (conjugatorSet T U) = Nat.card (groupCentralizer T) := by
    rw [conjugatorSet_eq_rightCoset hA₀]
    exact Nat.card_congr
      (Equiv.Set.image (fun C ↦ C * A₀) (groupCentralizer T : Set G) (mul_left_injective A₀)).symm
  exact ⟨hright, hright.symm.trans hleft⟩

end ConjugatorCosets

/-! ### 2. Subfield Index, Relative Norm, and Semilinear Powers (`lem:semilinear-power`) -/

section SemilinearPower

/-- The subfield index `d_r = \gcd(n, r)` where `n = [F : \mathbb{F}_2]`. -/
noncomputable def subIndex (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) : ℕ :=
  Nat.gcd (Module.finrank (ZMod 2) F) r

theorem subIndex_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    subIndex F r = Nat.gcd (Module.finrank (ZMod 2) F) r := by
  unfold subIndex
  rfl

theorem subIndex_pos (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] (r : ℕ) :
    0 < subIndex F r := by
  rw [subIndex_def]
  exact Nat.gcd_pos_of_pos_left r Module.finrank_pos

theorem subIndex_dvd_finrank (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    subIndex F r ∣ Module.finrank (ZMod 2) F := by
  rw [subIndex_def]
  exact Nat.gcd_dvd_left _ _

theorem subIndex_dvd_self (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    subIndex F r ∣ r := by
  rw [subIndex_def]
  exact Nat.gcd_dvd_right _ _

/-- The intermediate field `K_r = \mathbb{F}_{2^{d_r}}` fixed by `\sigma^{d_r}` inside `F`. -/
noncomputable def normSubfield (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    IntermediateField (ZMod 2) F :=
  IntermediateField.frobeniusPow (ZMod 2) F (subIndex F r)

theorem normSubfield_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (r : ℕ) :
    normSubfield F r = IntermediateField.frobeniusPow (ZMod 2) F (subIndex F r) := by
  unfold normSubfield
  rfl

@[simp, grind =]
theorem mem_normSubfield {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ} {x : F} :
    x ∈ normSubfield F r ↔ x ^ (2 ^ subIndex F r) = x := by
  rw [normSubfield_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

theorem finrank_normSubfield (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] (r : ℕ) :
    Module.finrank (ZMod 2) (normSubfield F r) = subIndex F r := by
  rw [normSubfield_def, IntermediateField.finrank_frobeniusPow_of_dvd (subIndex_dvd_finrank F r)]

theorem natCard_normSubfield (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] (r : ℕ) :
    Nat.card (normSubfield F r) = 2 ^ subIndex F r := by
  rw [normSubfield_def, IntermediateField.natCard_frobeniusPow_of_dvd (subIndex_dvd_finrank F r),
    Nat.card_zmod]

/-- The relative norm `z_{a,r} = N_{F/K_r}(a) \in K_r` of `a \in F^\times`. -/
noncomputable def relNormCand {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) :
    normSubfield F r :=
  Algebra.norm (normSubfield F r) (a : F)

theorem relNormCand_def {F : Type*} [Field F] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) :
    relNormCand a r = Algebra.norm (normSubfield F r) (a : F) := by
  unfold relNormCand
  rfl

theorem relNormCand_ne_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : relNormCand a r ≠ 0 := by
  rw [relNormCand_def, ne_eq, Algebra.norm_eq_zero_iff]
  exact a.ne_zero

theorem coe_relNormCand_ne_zero {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : (relNormCand a r : F) ≠ 0 := by
  simp [relNormCand_ne_zero a r]

/-- The relative norm `z_{a,r} = N_{F/K_r}(a)` viewed in the unit group `K_r^\times`. -/
noncomputable def relNormCandUnit {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : (normSubfield F r)ˣ :=
  Units.mk0 (relNormCand a r) (relNormCand_ne_zero a r)

@[simp, grind =]
theorem coe_relNormCandUnit {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : (relNormCandUnit a r : normSubfield F r) = relNormCand a r := by
  unfold relNormCandUnit
  rfl

/-- The relative norm `z_{a,r} = N_{F/K_r}(a)` embedded as a unit in `F^\times`. -/
noncomputable def relNormCandFieldUnit {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : Fˣ :=
  Units.map (normSubfield F r).val.toMonoidHom (relNormCandUnit a r)

@[simp, grind =]
theorem coe_relNormCandFieldUnit {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : (relNormCandFieldUnit a r : F) = (relNormCand a r : F) := by
  unfold relNormCandFieldUnit
  rfl

private lemma norm_inv_eq_inv {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : x ≠ 0) : Algebra.norm K x⁻¹ = (Algebra.norm K x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hx, map_one])

private lemma relNormCandUnit_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : relNormCandUnit a⁻¹ r = (relNormCandUnit a r)⁻¹ := by
  ext
  rw [Units.val_inv_eq_inv_val, coe_relNormCandUnit, coe_relNormCandUnit, relNormCand_def,
    relNormCand_def, Units.val_inv_eq_inv_val, norm_inv_eq_inv a.ne_zero]

private lemma relNormCandFieldUnit_inv {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (a : Fˣ) (r : ℕ) : relNormCandFieldUnit a⁻¹ r = (relNormCandFieldUnit a r)⁻¹ := by
  unfold relNormCandFieldUnit
  rw [relNormCandUnit_inv, map_inv]

private lemma semilinearCand_pow_apply {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r m : ℕ) (x : F) :
    (semilinearCand a r ^ m) x =
      (∏ j ∈ Finset.range m, (a : F) ^ (2 ^ (j * r))) * x ^ (2 ^ (m * r)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, semilinearCand_apply, Finset.prod_range_succ,
      mul_pow, ← pow_mul, ← pow_add, add_mul, one_mul, Nat.add_comm (m * r) r]
    ring

private lemma pow_two_pow_finrank_eq_self {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) : x ^ (2 ^ Module.finrank (ZMod 2) F) = x := by
  let _ := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F),
      Nat.card_zmod]
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_two_pow_mul_finrank_eq_self {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (k : ℕ) : x ^ (2 ^ (Module.finrank (ZMod 2) F * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, pow_add, pow_mul, ih, pow_two_pow_finrank_eq_self]

private lemma pow_two_pow_mod_finrank {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (x : F) (e : ℕ) : x ^ (2 ^ (e % Module.finrank (ZMod 2) F)) = x ^ (2 ^ e) := by
  conv_rhs => rw [← Nat.div_add_mod e (Module.finrank (ZMod 2) F)]
  rw [pow_add, pow_mul, pow_two_pow_mul_finrank_eq_self]

private lemma geomSum_two_pow_mul_sub_one (d m : ℕ) :
    (∑ k ∈ Finset.range m, 2 ^ (d * k)) * (2 ^ d - 1) = 2 ^ (d * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 2 ^ (d * m) := Nat.one_le_two_pow
    have h2 : 2 ^ (d * m) ≤ 2 ^ (d * (m + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left d (Nat.le_succ m))
    zify [h1, h2, Nat.one_le_pow d 2 (by decide), Nat.one_le_two_pow]
    rw [mul_add, mul_one, pow_add]
    ring

private lemma pow_sub_one_div_eq_geomSum_two {n d : ℕ} (hd_pos : 0 < d) (hdvd : d ∣ n) :
    (2 ^ n - 1) / (2 ^ d - 1) = ∑ k ∈ Finset.range (n / d), 2 ^ (d * k) := by
  have hqd : 1 < 2 ^ d := Nat.one_lt_two_pow hd_pos.ne'
  have hmul : (∑ k ∈ Finset.range (n / d), 2 ^ (d * k)) * (2 ^ d - 1) = 2 ^ n - 1 := by
    rw [geomSum_two_pow_mul_sub_one, Nat.mul_div_cancel' hdvd]
  rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hqd)]

private lemma injOn_mul_mod_finrank {n r : ℕ} (hn : 0 < n) :
    Set.InjOn (fun j ↦ (j * r) % n) (Finset.range (n / Nat.gcd n r) : Set ℕ) := by
  set d := Nat.gcd n r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hn
  have hdn : d ∣ n := Nat.gcd_dvd_left n r
  have hdr : d ∣ r := Nat.gcd_dvd_right n r
  intro j₁ hj₁ j₂ hj₂ heq
  simp only [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have haux : ∀ a b : ℕ, a < n / d → b < n / d → a ≤ b → (a * r) % n = (b * r) % n → a = b := by
    intro a b ha hb hle hab
    have hdvd_diff : n ∣ (b - a) * r := by
      rw [Nat.sub_mul]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right r hle)).mp hab
    have hdvd_quot : (n / d) ∣ (b - a) * (r / d) := by
      rw [← Nat.mul_dvd_mul_iff_left hd_pos, Nat.mul_div_cancel' hdn, ← mul_assoc,
        mul_comm d (b - a), mul_assoc, Nat.mul_div_cancel' hdr]
      exact hdvd_diff
    have hcop : Nat.Coprime (n / d) (r / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hdvd_ba : (n / d) ∣ (b - a) := hcop.dvd_of_dvd_mul_right hdvd_quot
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ba (by omega)
    omega
  rcases le_total j₁ j₂ with hle | hge
  · exact haux j₁ j₂ hj₁ hj₂ hle heq
  · exact (haux j₂ j₁ hj₂ hj₁ hge heq.symm).symm

private lemma image_mul_mod_finrank_eq_image_mul_gcd {n r : ℕ} (hn : 0 < n) :
    (Finset.range (n / Nat.gcd n r)).image (fun j ↦ (j * r) % n) =
      (Finset.range (n / Nat.gcd n r)).image (fun k ↦ Nat.gcd n r * k) := by
  set d := Nat.gcd n r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hn
  have hdn : d ∣ n := Nat.gcd_dvd_left n r
  have hdr : d ∣ r := Nat.gcd_dvd_right n r
  have hinj1 : Set.InjOn (fun j ↦ (j * r) % n) (Finset.range (n / d) : Set ℕ) :=
    injOn_mul_mod_finrank hn
  have hinj2 : Set.InjOn (fun k ↦ d * k) (Finset.range (n / d) : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    have hdvd_mod : d ∣ (j * r) % n :=
      (Nat.dvd_mod_iff hdn).mpr (dvd_mul_of_dvd_right hdr j)
    refine Finset.mem_image.mpr ⟨((j * r) % n) / d, Finset.mem_range.mpr ?_,
      Nat.mul_div_cancel' hdvd_mod⟩
    have hlt : (j * r) % n < n := Nat.mod_lt _ hn
    exact Nat.div_lt_div_of_lt_of_dvd hdn hlt
  · rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2]

/-- Power formula `T_{a,r}^{n/d_r} = M_{z_{a,r}}` (`\label{lem:semilinear-power}`). -/
theorem semilinearCand_pow_div_gcd {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) :
    semilinearCand a r ^ (Module.finrank (ZMod 2) F / subIndex F r) =
      mulLinearEquiv (relNormCandFieldUnit a r) := by
  let _ := Fintype.ofFinite F
  set n := Module.finrank (ZMod 2) F
  set d := subIndex F r
  have hd_eq : d = Nat.gcd n r := subIndex_def F r
  have hn : 0 < n := Module.finrank_pos
  have hd_pos : 0 < d := subIndex_pos F r
  have hdn : d ∣ n := subIndex_dvd_finrank F r
  have hnorm : (relNormCandFieldUnit a r : F) = (a : F) ^ ((2 ^ n - 1) / (2 ^ d - 1)) := by
    rw [coe_relNormCandFieldUnit, relNormCand_def]
    change algebraMap (normSubfield F r) F (Algebra.norm (normSubfield F r) (a : F)) = _
    rw [FiniteField.algebraMap_norm_eq_pow, natCard_normSubfield, ← Nat.card_zmod (n := 2),
      ← Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)]
  ext x
  rw [semilinearCand_pow_apply, mulLinearEquiv_apply, hnorm]
  have hmr : (n / d) * r = n * (r / d) := by
    calc
      (n / d) * r = (n / d) * (d * (r / d)) := by
          rw [Nat.mul_div_cancel' (subIndex_dvd_self F r)]
      _ = ((n / d) * d) * (r / d) := by ring
      _ = n * (r / d) := by rw [Nat.div_mul_cancel hdn]
  have hx : x ^ (2 ^ ((n / d) * r)) = x := by
    rw [hmr]
    exact pow_two_pow_mul_finrank_eq_self x (r / d)
  rw [hx]
  congr 1
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have hd0 : d = n := hd_eq.trans (Nat.gcd_zero_right n)
    have hdiv1 : n / d = 1 := by rw [hd0]; exact Nat.div_self hn
    have hdiv2 : (2 ^ n - 1) / (2 ^ d - 1) = 1 := by
      rw [hd0]
      exact Nat.div_self (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hn.ne'))
    rw [hdiv1, hdiv2]
    simp
  · calc
      ∏ j ∈ Finset.range (n / d), (a : F) ^ (2 ^ (j * r))
          = ∏ j ∈ Finset.range (n / d), (a : F) ^ (2 ^ ((j * r) % n)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            exact (pow_two_pow_mod_finrank (a : F) (j * r)).symm
      _ = ∏ e ∈ (Finset.range (n / d)).image (fun j ↦ (j * r) % n), (a : F) ^ (2 ^ e) := by
            rw [Finset.prod_image]
            intro j₁ hj₁ j₂ hj₂ heq
            have hj₁' : j₁ ∈ Finset.range (n / Nat.gcd n r) := hd_eq ▸ hj₁
            have hj₂' : j₂ ∈ Finset.range (n / Nat.gcd n r) := hd_eq ▸ hj₂
            exact injOn_mul_mod_finrank hn hj₁' hj₂' heq
      _ = ∏ e ∈ (Finset.range (n / d)).image (fun k ↦ d * k), (a : F) ^ (2 ^ e) := by
            simp only [hd_eq]
            rw [image_mul_mod_finrank_eq_image_mul_gcd hn]
      _ = ∏ k ∈ Finset.range (n / d), (a : F) ^ (2 ^ (d * k)) := by
            rw [Finset.prod_image]
            intro k₁ _ k₂ _ h
            exact Nat.eq_of_mul_eq_mul_left hd_pos h
      _ = (a : F) ^ (∑ k ∈ Finset.range (n / d), 2 ^ (d * k)) := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = (a : F) ^ ((2 ^ n - 1) / (2 ^ d - 1)) := by
            rw [pow_sub_one_div_eq_geomSum_two hd_pos hdn]

/-- Power formula `U_{a,r}^{n/d_r} = M_{z_{a,r}^{-1}}` (`\label{lem:semilinear-power}`). -/
theorem semilinearConjCand_pow_div_gcd {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) :
    semilinearConjCand a r ^ (Module.finrank (ZMod 2) F / subIndex F r) =
      mulLinearEquiv (relNormCandFieldUnit a r)⁻¹ := by
  have hcand : semilinearConjCand a r = semilinearCand a⁻¹ r := by
    ext x
    simp
  rw [hcand, semilinearCand_pow_div_gcd, relNormCandFieldUnit_inv]

end SemilinearPower

/-! ### 3. Conjugacy of Multiplication Maps (`lem:multiplication-conjugacy`) -/

section MultiplicationConjugacy

private def linearEquivUnit {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (T : F ≃ₗ[ZMod 2] F) : (F ≃ₗ[ZMod 2] F)ˣ where
  val := T
  inv := T⁻¹
  val_inv := mul_inv_cancel T
  inv_val := inv_mul_cancel T

private lemma mulLinearEquiv_toLinearMap_pow {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (u : Fˣ) (m : ℕ) (x : F) :
    (((mulLinearEquiv u : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) ^ m) x = (u : F) ^ m * x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    change (((mulLinearEquiv u : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) ^ m) (mulLinearEquiv u x) = _
    rw [ih, mulLinearEquiv_apply]
    ring

private lemma aeval_mulLinearEquiv_apply {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (u : Fˣ) (P : Polynomial (ZMod 2)) (x : F) :
    (Polynomial.aeval ((mulLinearEquiv u : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) P) x =
      (Polynomial.aeval (u : F) P) * x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp [map_add, LinearMap.add_apply, ihP, ihQ, add_mul]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp [Algebra.algebraMap_eq_smul_one, mulLinearEquiv_toLinearMap_pow]

private lemma aeval_comp_of_comm {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {T U C : F →ₗ[ZMod 2] F} (hcomm : C ∘ₗ T = U ∘ₗ C) (P : Polynomial (ZMod 2)) :
    C ∘ₗ Polynomial.aeval T P = Polynomial.aeval U P ∘ₗ C := by
  have hpow : ∀ m : ℕ, C ∘ₗ (T ^ m) = (U ^ m) ∘ₗ C := by
    intro m
    induction m with
    | zero =>
      ext x
      simp
    | succ m ih =>
      ext x
      calc
        (C ∘ₗ (T ^ (m + 1))) x = (C ∘ₗ (T ^ m)) (T x) := rfl
        _ = ((U ^ m) ∘ₗ C) (T x) := by rw [ih]
        _ = (U ^ m) ((C ∘ₗ T) x) := rfl
        _ = (U ^ m) ((U ∘ₗ C) x) := by rw [hcomm]
        _ = ((U ^ (m + 1)) ∘ₗ C) x := rfl
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp [map_add, LinearMap.comp_add, LinearMap.add_comp, ihP, ihQ]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    ext x
    change C (c • (T ^ m) x) = c • (U ^ m) (C x)
    rw [map_smul]
    congr 1
    exact DFunLike.congr_fun (hpow m) x

private lemma minpoly_eq_of_isConj_mulLinearEquiv {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod 2) F] {u v : Fˣ}
    (hconj : IsConj (mulLinearEquiv u) (mulLinearEquiv v)) :
    minpoly (ZMod 2) (u : F) = minpoly (ZMod 2) (v : F) := by
  have hdvd_of_semiconj : ∀ {x y : Fˣ} {C : F ≃ₗ[ZMod 2] F},
      C * mulLinearEquiv x = mulLinearEquiv y * C →
        minpoly (ZMod 2) (y : F) ∣ minpoly (ZMod 2) (x : F) := by
    intro x y C hC
    have hcomm : (C : F →ₗ[ZMod 2] F) ∘ₗ ((mulLinearEquiv x : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) =
        ((mulLinearEquiv y : F ≃ₗ[ZMod 2] F) : F →ₗ[ZMod 2] F) ∘ₗ (C : F →ₗ[ZMod 2] F) := by
      ext t
      exact DFunLike.congr_fun hC t
    have haeval := aeval_comp_of_comm hcomm (minpoly (ZMod 2) (x : F))
    have heval := DFunLike.congr_fun haeval (C.symm 1)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, aeval_mulLinearEquiv_apply,
      minpoly.aeval, zero_mul, map_zero, LinearEquiv.apply_symm_apply, mul_one] at heval
    exact minpoly.dvd (ZMod 2) (y : F) heval.symm
  obtain ⟨C, hC⟩ := hconj
  have hC1 : (C : F ≃ₗ[ZMod 2] F) * mulLinearEquiv u = mulLinearEquiv v * (C : F ≃ₗ[ZMod 2] F) :=
    hC
  have hC2 : ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) * mulLinearEquiv v =
      mulLinearEquiv u * ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by
    calc
      ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) * mulLinearEquiv v
          = ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) *
              (mulLinearEquiv v * (C : F ≃ₗ[ZMod 2] F)) *
              ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by
            rw [mul_assoc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) *
            ((C : F ≃ₗ[ZMod 2] F) * mulLinearEquiv u) *
            ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by rw [hC1]
      _ = mulLinearEquiv u * ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F) := by
            rw [← mul_assoc ((C⁻¹ : (F ≃ₗ[ZMod 2] F)ˣ) : F ≃ₗ[ZMod 2] F), ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_mul]
  have hdvd1 := hdvd_of_semiconj hC1
  have hdvd2 := hdvd_of_semiconj hC2
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
    (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (associated_of_dvd_dvd hdvd2 hdvd1)

private lemma pow_two_pow_mod_subIndex {F : Type*} [Field F] [Algebra (ZMod 2) F] {r : ℕ}
    {z : (normSubfield F r)ˣ} (m : ℕ) :
    (z : F) ^ (2 ^ (m % subIndex F r)) = (z : F) ^ (2 ^ m) := by
  have hz : (z : F) ^ (2 ^ subIndex F r) = (z : F) := mem_normSubfield.mp z.1.2
  have hmul : ∀ k : ℕ, (z : F) ^ (2 ^ (subIndex F r * k)) = (z : F) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hz]
  conv_rhs => rw [← Nat.div_add_mod m (subIndex F r)]
  rw [pow_add, pow_mul, hmul]

/-- Multiplication conjugacy lemma (`\label{lem:multiplication-conjugacy}`): for
`z, w \in K_r^\times`, `M_z` and `M_w` are conjugate in `\mathrm{GL}_{\mathbb{F}_2}(F)` if and
only if `w = z^{2^k}` for some `0 \le k < d_r`. -/
theorem isConj_mulLinearEquiv_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (r : ℕ) (z w : (normSubfield F r)ˣ) :
    IsConj (mulLinearEquiv (Units.map (normSubfield F r).val.toMonoidHom z))
        (mulLinearEquiv (Units.map (normSubfield F r).val.toMonoidHom w)) ↔
      ∃ k < subIndex F r, w = z ^ (2 ^ k) := by
  let _ := Fintype.ofFinite F
  constructor
  · intro hconj
    have hmin : minpoly (ZMod 2) ((z : normSubfield F r) : F) =
        minpoly (ZMod 2) ((w : normSubfield F r) : F) :=
      minpoly_eq_of_isConj_mulLinearEquiv hconj
    have horb : ((w : normSubfield F r) : F) ∈
        MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F))
          ((z : normSubfield F r) : F) :=
      (TauCeti.FiniteField.mem_orbit_iff_minpoly_eq (ZMod 2)).mpr hmin.symm
    obtain ⟨m, hm⟩ := (TauCeti.FiniteField.mem_orbit_iff_exists_pow_card_pow (ZMod 2)).mp horb
    rw [ZMod.card] at hm
    refine ⟨m % subIndex F r, Nat.mod_lt m (subIndex_pos F r), ?_⟩
    ext
    change ((w : normSubfield F r) : F) = ((z : normSubfield F r) : F) ^ (2 ^ (m % subIndex F r))
    rw [pow_two_pow_mod_subIndex, hm]
  · rintro ⟨k, _, rfl⟩
    refine ⟨linearEquivUnit (frobEquiv F ^ k), ?_⟩
    ext x
    change (frobEquiv F ^ k)
        (mulLinearEquiv (Units.map (normSubfield F r).val.toMonoidHom z) x) =
      mulLinearEquiv (Units.map (normSubfield F r).val.toMonoidHom (z ^ (2 ^ k)))
        ((frobEquiv F ^ k) x)
    simp only [mulLinearEquiv_apply, frobEquiv_pow_apply, Units.coe_map,
      Units.val_pow_eq_pow_val, mul_pow, map_pow]

end MultiplicationConjugacy

/-! ### 4. Semilinear Conjugacy Criterion (`thm:semilinear-conjugacy`, `cor:conjugacy-indicator`) -/

section SemilinearConjugacyTheorem

private lemma inv_eq_pow_iff_pow_succ_eq_one {G : Type*} [Group G] (z : G) (k : ℕ) :
    z⁻¹ = z ^ (2 ^ k) ↔ z ^ (2 ^ k + 1) = 1 := by
  constructor
  · intro h
    rw [pow_succ, ← h, inv_mul_cancel]
  · intro h
    rw [pow_succ] at h
    exact (eq_inv_of_mul_eq_one_left h).symm

private lemma semilinearCand_conj_of_inv_eq_pow {F : Type*} [Field F] [Finite F]
    [CharP F 2] [Algebra (ZMod 2) F] (a : Fˣ) (r : ℕ) {k : ℕ}
    (hk : (relNormCandUnit a r)⁻¹ = (relNormCandUnit a r) ^ (2 ^ k)) :
    IsConj (semilinearCand a r) (semilinearConjCand a r) := by
  set n := Module.finrank (ZMod 2) F
  set d := subIndex F r
  have hnorm_u : Algebra.norm (normSubfield F r) ((a⁻¹ * (a ^ (2 ^ k))⁻¹ : Fˣ) : F) = 1 := by
    have h1 : (Algebra.norm (normSubfield F r) (a : F))⁻¹ =
        (Algebra.norm (normSubfield F r) (a : F)) ^ (2 ^ k) := by
      have hk' := congrArg Units.val hk
      simpa [coe_relNormCandUnit, relNormCand_def] using hk'
    have hne : Algebra.norm (normSubfield F r) (a : F) ≠ 0 := relNormCand_ne_zero a r
    push_cast
    rw [map_mul, norm_inv_eq_inv a.ne_zero, norm_inv_eq_inv (pow_ne_zero _ a.ne_zero),
      map_pow, ← h1, inv_inv, inv_mul_cancel₀ hne]
  obtain ⟨y, hy⟩ :=
    (FiniteField.norm_eq_one_iff_exists_units_pow_natCard_sub_one
      (K := normSubfield F r) (L := F) ((a⁻¹ * (a ^ (2 ^ k))⁻¹ : Fˣ) : F)).mp hnorm_u
  rw [natCard_normSubfield] at hy
  have hy_units : y ^ (2 ^ d - 1) = a⁻¹ * (a ^ (2 ^ k))⁻¹ := Units.ext hy
  have hgcd : Nat.gcd (2 ^ n - 1) (2 ^ r - 1) = 2 ^ d - 1 :=
    Nat.pow_sub_one_gcd_pow_sub_one 2 n r
  have hbezout : ((2 ^ d - 1 : ℕ) : ℤ) =
      (2 ^ n - 1 : ℕ) * Nat.gcdA (2 ^ n - 1) (2 ^ r - 1) +
        (2 ^ r - 1 : ℕ) * Nat.gcdB (2 ^ n - 1) (2 ^ r - 1) := by
    rw [← hgcd]
    exact Nat.gcd_eq_gcd_ab (2 ^ n - 1) (2 ^ r - 1)
  have hy_order : y ^ (2 ^ n - 1) = 1 := by
    let _ := Fintype.ofFinite Fˣ
    have hcard_u : Fintype.card Fˣ = 2 ^ n - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_units,
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod (n := 2)]
    rw [← hcard_u]
    exact pow_card_eq_one
  set b : Fˣ := y ^ Nat.gcdB (2 ^ n - 1) (2 ^ r - 1)
  have hb : b ^ (2 ^ r - 1) = a⁻¹ * (a ^ (2 ^ k))⁻¹ := by
    calc
      b ^ (2 ^ r - 1) = b ^ ((2 ^ r - 1 : ℕ) : ℤ) := (zpow_natCast b _).symm
      _ = y ^ (Nat.gcdB (2 ^ n - 1) (2 ^ r - 1) * ((2 ^ r - 1 : ℕ) : ℤ)) :=
          (zpow_mul y _ _).symm
      _ = 1 * y ^ (Nat.gcdB (2 ^ n - 1) (2 ^ r - 1) * ((2 ^ r - 1 : ℕ) : ℤ)) :=
          (one_mul _).symm
      _ = (y ^ ((2 ^ n - 1 : ℕ) : ℤ)) ^ Nat.gcdA (2 ^ n - 1) (2 ^ r - 1) *
            y ^ (Nat.gcdB (2 ^ n - 1) (2 ^ r - 1) * ((2 ^ r - 1 : ℕ) : ℤ)) := by
          rw [zpow_natCast, hy_order, one_zpow]
      _ = y ^ (((2 ^ n - 1 : ℕ) : ℤ) * Nat.gcdA (2 ^ n - 1) (2 ^ r - 1) +
            ((2 ^ r - 1 : ℕ) : ℤ) * Nat.gcdB (2 ^ n - 1) (2 ^ r - 1)) := by
          rw [← zpow_mul, ← zpow_add, mul_comm (Nat.gcdB _ _)]
      _ = y ^ ((2 ^ d - 1 : ℕ) : ℤ) := by rw [hbezout]
      _ = y ^ (2 ^ d - 1) := zpow_natCast y _
      _ = a⁻¹ * (a ^ (2 ^ k))⁻¹ := hy_units
  have hb_pow : b ^ (2 ^ r) = a⁻¹ * (a ^ (2 ^ k))⁻¹ * b := by
    have hr1 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rw [← hr1, pow_succ, hb]
  refine ⟨linearEquivUnit (mulLinearEquiv b⁻¹ * (frobEquiv F ^ k)), ?_⟩
  ext x
  change mulLinearEquiv b⁻¹ ((frobEquiv F ^ k) (semilinearCand a r x)) =
    semilinearConjCand a r (mulLinearEquiv b⁻¹ ((frobEquiv F ^ k) x))
  simp only [mulLinearEquiv_apply, frobEquiv_pow_apply, semilinearCand_apply,
    semilinearConjCand_apply, mul_pow, ← pow_mul, ← pow_add, Nat.add_comm r k]
  have hscalar : ((b⁻¹ : Fˣ) : F) * (a : F) ^ (2 ^ k) =
      ((a⁻¹ : Fˣ) : F) * ((b⁻¹ : Fˣ) : F) ^ (2 ^ r) := by
    have hunit : b⁻¹ * a ^ (2 ^ k) = a⁻¹ * (b⁻¹) ^ (2 ^ r) := by
      rw [inv_pow]
      refine eq_mul_inv_iff_mul_eq.mpr ?_
      calc
        (b⁻¹ * a ^ (2 ^ k)) * b ^ (2 ^ r)
            = b⁻¹ * a ^ (2 ^ k) * (a⁻¹ * (a ^ (2 ^ k))⁻¹ * b) := by rw [hb_pow]
        _ = b⁻¹ * (a ^ (2 ^ k) * (a ^ (2 ^ k))⁻¹) * a⁻¹ * b := by group
        _ = b⁻¹ * a⁻¹ * b := by rw [mul_inv_cancel, mul_one]
        _ = a⁻¹ := by rw [mul_right_comm, inv_mul_cancel, one_mul]
    exact_mod_cast congrArg Units.val hunit
  calc
    ((b⁻¹ : Fˣ) : F) * ((a : F) ^ (2 ^ k) * x ^ (2 ^ (k + r)))
        = (((b⁻¹ : Fˣ) : F) * (a : F) ^ (2 ^ k)) * x ^ (2 ^ (k + r)) := by ring
    _ = (((a⁻¹ : Fˣ) : F) * ((b⁻¹ : Fˣ) : F) ^ (2 ^ r)) * x ^ (2 ^ (k + r)) := by rw [hscalar]
    _ = ((a⁻¹ : Fˣ) : F) * (((b⁻¹ : Fˣ) : F) ^ (2 ^ r) * x ^ (2 ^ (k + r))) := by ring

/-- Conjugacy characterization for semilinear candidates (`\label{thm:semilinear-conjugacy}`):
`T_{a,r} \sim U_{a,r}` if and only if `z_{a,r}^{-1} = z_{a,r}^{2^k}` for some `0 \le k < d_r`. -/
theorem isConj_semilinearCand_iff_inv_eq_pow {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) {r : ℕ} (hr : r < Module.finrank (ZMod 2) F) :
    IsConj (semilinearCand a r) (semilinearConjCand a r) ↔
      ∃ k < subIndex F r, (relNormCandUnit a r)⁻¹ = (relNormCandUnit a r) ^ (2 ^ k) := by
  constructor
  · intro hconj
    have hpow : IsConj
        (semilinearCand a r ^ (Module.finrank (ZMod 2) F / subIndex F r))
        (semilinearConjCand a r ^ (Module.finrank (ZMod 2) F / subIndex F r)) :=
      hconj.pow _
    rw [semilinearCand_pow_div_gcd, semilinearConjCand_pow_div_gcd] at hpow
    exact (isConj_mulLinearEquiv_iff r (relNormCandUnit a r) (relNormCandUnit a r)⁻¹).mp hpow
  · rintro ⟨k, _, hk⟩
    rcases Nat.eq_zero_or_pos r with rfl | _
    · have hnorm0 : relNormCandFieldUnit a 0 = a := by
        have hcardF : Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F), Nat.card_zmod (n := 2)]
        ext
        rw [coe_relNormCandFieldUnit, relNormCand_def]
        change algebraMap (normSubfield F 0) F (Algebra.norm (normSubfield F 0) (a : F)) = (a : F)
        rw [FiniteField.algebraMap_norm_eq_pow, natCard_normSubfield, subIndex_def,
          Nat.gcd_zero_right, hcardF,
          Nat.div_self (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hr.ne')), pow_one]
      have ha : a⁻¹ = a ^ (2 ^ k) := by
        have hk' := congrArg (Units.map (normSubfield F 0).val.toMonoidHom) hk
        change (relNormCandFieldUnit a 0)⁻¹ = (relNormCandFieldUnit a 0) ^ (2 ^ k) at hk'
        rwa [hnorm0] at hk'
      refine ⟨linearEquivUnit (frobEquiv F ^ k), ?_⟩
      ext x
      have ha' : ((a⁻¹ : Fˣ) : F) = (a : F) ^ (2 ^ k) := by
        exact_mod_cast congrArg Units.val ha
      change (frobEquiv F ^ k) (semilinearCand a 0 x) =
        semilinearConjCand a 0 ((frobEquiv F ^ k) x)
      simp only [semilinearCand_apply, semilinearConjCand_apply, pow_zero, pow_one,
        frobEquiv_pow_apply, mul_pow, ha']
    · exact semilinearCand_conj_of_inv_eq_pow a r hk

/-- Conjugacy characterization in exponent-sum form (`\label{thm:semilinear-conjugacy}`):
`T_{a,r} \sim U_{a,r}` if and only if `z_{a,r}^{2^k + 1} = 1` for some `0 \le k < d_r`. -/
theorem isConj_semilinearCand_iff_pow_eq_one {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) {r : ℕ} (hr : r < Module.finrank (ZMod 2) F) :
    IsConj (semilinearCand a r) (semilinearConjCand a r) ↔
      ∃ k < subIndex F r, (relNormCandUnit a r) ^ (2 ^ k + 1) = 1 := by
  rw [isConj_semilinearCand_iff_inv_eq_pow a hr]
  simp only [inv_eq_pow_iff_pow_succ_eq_one]

/-- Full chain of equivalences for semilinear conjugacy (`\label{thm:semilinear-conjugacy}`):
`T_{a,r} \sim U_{a,r} \iff (\exists k < d_r,\ z_{a,r}^{-1} = z_{a,r}^{2^k}) \iff
(\exists k < d_r,\ z_{a,r}^{2^k + 1} = 1)`. -/
theorem isConj_semilinearCand_semilinearConjCand_iff {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) {r : ℕ} (hr : r < Module.finrank (ZMod 2) F) :
    IsConj (semilinearCand a r) (semilinearConjCand a r) ↔
      (∃ k < subIndex F r, (relNormCandUnit a r)⁻¹ = (relNormCandUnit a r) ^ (2 ^ k)) ∧
        ((∃ k < subIndex F r, (relNormCandUnit a r)⁻¹ = (relNormCandUnit a r) ^ (2 ^ k)) ↔
          (∃ k < subIndex F r, (relNormCandUnit a r) ^ (2 ^ k + 1) = 1)) := by
  have h1 := isConj_semilinearCand_iff_inv_eq_pow a hr
  have h2 := isConj_semilinearCand_iff_pow_eq_one a hr
  exact ⟨fun h ↦ ⟨h1.mp h, h1.symm.trans h2⟩, fun h ↦ h1.mpr h.1⟩

/-- Multiplicative order divisibility corollary (`\label{cor:conjugacy-indicator}`): if
`T_{a,r}` and `U_{a,r}` are conjugate, then `\mathrm{ord}(z_{a,r}) \mid 2^k + 1` for some
`0 \le k < d_r`. -/
theorem orderOf_relNormCandUnit_dvd_of_isConj {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (a : Fˣ) {r : ℕ} (hr : r < Module.finrank (ZMod 2) F)
    (hconj : IsConj (semilinearCand a r) (semilinearConjCand a r)) :
    ∃ k < subIndex F r, orderOf (relNormCandUnit a r) ∣ 2 ^ k + 1 := by
  obtain ⟨k, hk, hpow⟩ := (isConj_semilinearCand_iff_pow_eq_one a hr).mp hconj
  exact ⟨k, hk, orderOf_dvd_of_pow_eq_one hpow⟩

end SemilinearConjugacyTheorem

end Papers.arxiv_2609_13644
