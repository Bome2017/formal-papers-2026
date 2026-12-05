module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "The
   Wang--Sun Sum over Affine Derangements", arXiv:2610.02806, https://arxiv.org/abs/2610.02806.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.02806/README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine Derangements, Wang--Sun Sums, and Power Representation

This module sets up the core definitions and Section 2 results for the Wang--Sun sum over
affine derangements of `ZMod n` on top of `TauCeti.AffineGroup` and Mathlib's `derangements`.

## Main declarations

- `affineElem`, `affineEquivProd`, `instFintypeAffineGroup`: explicit parametrization of
  `TauCeti.AffineGroup (ZMod n)` by translation and unit parameters `(u, v) : ZMod n × (ZMod n)ˣ`
  together with its scoped `Fintype` instance and `@[simp]` algebra.
- `sigmaParam`: the gcd parameter `Nat.gcd ((1 : ZMod n) - v).val n`, with divisibility,
  positivity, parity preservation, and integer-lift characterizations.
- `affineDerangements`: the finset of derangements in `TauCeti.AffineGroup (ZMod n)`,
  characterized by `mem_affineDerangements_iff`, `mem_affineDerangements_iff_forall`, and
  `mem_affineDerangements_iff_not_dvd`.
- `wangSunTerm`, `wangSunSubsetSum`, `wangSunSum`, `psiBlock`, `cotSum`, `cotSumReal`, `epsSign`,
  `localCount`, `jBlock`: the Wang--Sun summands, subset and full sums, cotangent and sign
  blocks, and local unit counts.
- `wangSunSubsetSum_primitiveRoot_eq`, `wangSunSum_eq_of_isPrimitiveRoot`: invariance of the
  Wang--Sun sum (and translation-invariant subset sums) under changing the primitive root of unity.
- `one_sub_pow_ne_zero_of_mem_affineDerangements`, `sin_pi_mul_div_ne_zero`,
  `prod_wangSun_factor_eq_psiBlock_pow`: denominator non-vanishing and the power representation
  expressing each derangement factor product as `(psiBlock n σ r) ^ σ`.

## Source correspondence

Formalizes Section 2 (lines 88--204) of Octavio A. Agustín-Aquino, *The Wang--Sun Sum over
Affine Derangements* (`arXiv:2610.02806`), along with the shared block definitions (`epsSign`,
`localCount`, `jBlock`, `cotSum`, `cotSumReal`) used throughout later sections. The power
representation `prod_wangSun_factor_eq_psiBlock_pow` is established for all `n ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2610_02806

/-! ### Affine group parametrization -/

/-- Construct the affine map `x ↦ v * x + u` in `TauCeti.AffineGroup (ZMod n)` from a
translation `u : ZMod n` and a unit multiplier `v : (ZMod n)ˣ`. -/
def affineElem {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) : TauCeti.AffineGroup (ZMod n) :=
  ⟨Multiplicative.ofAdd u, v⟩

/-- The left (translation) coordinate of `affineElem u v`. -/
@[simp]
theorem affineElem_left {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) :
    (affineElem u v).left = Multiplicative.ofAdd u := rfl

/-- The additive translation coordinate of `affineElem u v`. -/
theorem affineElem_left_toAdd {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) :
    (affineElem u v).left.toAdd = u := rfl

/-- The right (linear multiplier) coordinate of `affineElem u v`. -/
@[simp]
theorem affineElem_right {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) :
    (affineElem u v).right = v := rfl

/-- Action of `affineElem u v` on `x : ZMod n`. -/
@[simp]
theorem affineElem_smul {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) (x : ZMod n) :
    affineElem u v • x = u + (v : ZMod n) * x := rfl

/-- Multiplication law in `TauCeti.AffineGroup (ZMod n)` in terms of `affineElem`. -/
@[simp]
theorem affineElem_mul {n : ℕ} (u₁ u₂ : ZMod n) (v₁ v₂ : (ZMod n)ˣ) :
    affineElem u₁ v₁ * affineElem u₂ v₂ = affineElem (u₁ + (v₁ : ZMod n) * u₂) (v₁ * v₂) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simp [affineElem, TauCeti.affineAction_apply_toAdd]
  · rfl

/-- The identity element of `TauCeti.AffineGroup (ZMod n)` as `affineElem 0 1`. -/
@[simp]
theorem affineElem_one {n : ℕ} :
    affineElem (0 : ZMod n) (1 : (ZMod n)ˣ) = 1 :=
  SemidirectProduct.ext rfl rfl

/-- Inverse of `affineElem u v` in `TauCeti.AffineGroup (ZMod n)`. -/
@[simp]
theorem affineElem_inv {n : ℕ} (u : ZMod n) (v : (ZMod n)ˣ) :
    (affineElem u v)⁻¹ = affineElem (-(((v⁻¹ : (ZMod n)ˣ) : ZMod n) * u)) v⁻¹ := by
  apply mul_right_cancel (b := affineElem u v)
  rw [inv_mul_cancel, affineElem_mul, inv_mul_cancel, neg_add_cancel, affineElem_one]

/-- Injectivity of `affineElem` in both coordinates. -/
@[simp]
theorem affineElem_inj {n : ℕ} {u₁ u₂ : ZMod n} {v₁ v₂ : (ZMod n)ˣ} :
    affineElem u₁ v₁ = affineElem u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact congrArg (fun π : TauCeti.AffineGroup (ZMod n) ↦ π.left.toAdd) h
    · exact congrArg SemidirectProduct.right h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every element of `TauCeti.AffineGroup (ZMod n)` equals `affineElem π.left.toAdd π.right`. -/
@[simp]
theorem affineGroup_eq_affineElem {n : ℕ} (π : TauCeti.AffineGroup (ZMod n)) :
    affineElem π.left.toAdd π.right = π :=
  SemidirectProduct.ext rfl rfl

/-- Extensionality characterization for `TauCeti.AffineGroup (ZMod n)`. -/
theorem affineGroup_ext_iff {n : ℕ} {π₁ π₂ : TauCeti.AffineGroup (ZMod n)} :
    π₁ = π₂ ↔ π₁.left.toAdd = π₂.left.toAdd ∧ π₁.right = π₂.right := by
  rw [← affineGroup_eq_affineElem π₁, ← affineGroup_eq_affineElem π₂, affineElem_inj]
  simp only [affineElem_left, toAdd_ofAdd, affineElem_right]

/-- Pure translations `SemidirectProduct.inl (Multiplicative.ofAdd w)` in `affineElem` form. -/
theorem inl_ofAdd_eq_affineElem {n : ℕ} (w : ZMod n) :
    (SemidirectProduct.inl (Multiplicative.ofAdd w) : TauCeti.AffineGroup (ZMod n)) =
      affineElem w 1 := rfl

/-- Pure linear scalings `SemidirectProduct.inr v` in `affineElem` form. -/
theorem inr_eq_affineElem {n : ℕ} (v : (ZMod n)ˣ) :
    (SemidirectProduct.inr v : TauCeti.AffineGroup (ZMod n)) = affineElem 0 v := rfl

/-- Equivalence between `TauCeti.AffineGroup (ZMod n)` and `ZMod n × (ZMod n)ˣ`. -/
def affineEquivProd {n : ℕ} : TauCeti.AffineGroup (ZMod n) ≃ ZMod n × (ZMod n)ˣ where
  toFun π := (π.left.toAdd, π.right)
  invFun p := affineElem p.1 p.2
  left_inv π := affineGroup_eq_affineElem π
  right_inv _ := rfl

/-- Forward application of `affineEquivProd`. -/
@[simp]
theorem affineEquivProd_apply {n : ℕ} (π : TauCeti.AffineGroup (ZMod n)) :
    affineEquivProd π = (π.left.toAdd, π.right) := rfl

/-- Inverse application of `affineEquivProd`. -/
@[simp]
theorem affineEquivProd_symm_apply {n : ℕ} (p : ZMod n × (ZMod n)ˣ) :
    affineEquivProd.symm p = affineElem p.1 p.2 := rfl

/-- Scoped `Fintype` instance for `TauCeti.AffineGroup (ZMod n)` when `n ≠ 0`. -/
scoped instance instFintypeAffineGroup {n : ℕ} [NeZero n] :
    Fintype (TauCeti.AffineGroup (ZMod n)) :=
  Fintype.ofEquiv (ZMod n × (ZMod n)ˣ) affineEquivProd.symm

/-! ### The divisor parameter `sigmaParam` -/

/-- The arithmetic gcd parameter `\sigma = \gcd(1 - v, n)` attached to `v : (ZMod n)ˣ`. -/
def sigmaParam (n : ℕ) (v : (ZMod n)ˣ) : ℕ :=
  Nat.gcd ((1 : ZMod n) - v).val n

/-- Definitional unfolding of `sigmaParam`. -/
theorem sigmaParam_def (n : ℕ) (v : (ZMod n)ˣ) :
    sigmaParam n v = Nat.gcd ((1 : ZMod n) - v).val n := rfl

/-- `sigmaParam n v` divides `n`. -/
theorem sigmaParam_dvd (n : ℕ) (v : (ZMod n)ˣ) : sigmaParam n v ∣ n :=
  Nat.gcd_dvd_right _ _

/-- `sigmaParam n v` is strictly positive whenever `n ≠ 0`. -/
theorem sigmaParam_pos {n : ℕ} [NeZero n] (v : (ZMod n)ˣ) : 0 < sigmaParam n v :=
  Nat.gcd_pos_of_pos_right _ (NeZero.pos n)

/-- `sigmaParam n v` is nonzero whenever `n ≠ 0`. -/
theorem sigmaParam_ne_zero {n : ℕ} [NeZero n] (v : (ZMod n)ˣ) : sigmaParam n v ≠ 0 :=
  (sigmaParam_pos v).ne'

/-- If `n` is even, then `sigmaParam n v` is even for every unit `v : (ZMod n)ˣ`. -/
theorem even_sigmaParam {n : ℕ} (v : (ZMod n)ˣ) (hn : Even n) : Even (sigmaParam n v) := by
  rw [even_iff_two_dvd] at hn ⊢
  refine Nat.dvd_gcd ?_ hn
  rcases eq_or_ne n 0 with rfl | hn0
  · let vZ : ℤˣ := v
    rcases Int.units_eq_one_or vZ with hv | hv
    · change 2 ∣ ((1 - ((vZ : ℤˣ) : ℤ)).natAbs)
      rw [hv]
      norm_num
    · change 2 ∣ ((1 - ((vZ : ℤˣ) : ℤ)).natAbs)
      rw [hv]
      norm_num
  have : NeZero n := ⟨hn0⟩
  have hcop : (v : ZMod n).val.Coprime n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact v.isUnit
  have hv_odd : ¬ 2 ∣ (v : ZMod n).val := by
    intro h2
    have h2gcd : 2 ∣ Nat.gcd (v : ZMod n).val n := Nat.dvd_gcd h2 hn
    rw [hcop] at h2gcd
    omega
  have hzmod : ((((1 : ZMod n) - v).val : ℤ) : ZMod n) =
      ((1 - ((v : ZMod n).val : ℤ) : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hdvd_n : (n : ℤ) ∣ (((1 : ZMod n) - v).val : ℤ) - (1 - ((v : ZMod n).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hzmod, sub_self]
  have hdvd_two : (2 : ℤ) ∣ (((1 : ZMod n) - v).val : ℤ) - (1 - ((v : ZMod n).val : ℤ)) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hn) hdvd_n
  have h1v : (2 : ℤ) ∣ 1 - ((v : ZMod n).val : ℤ) := by
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (by omega : (v : ZMod n).val % 2 = 1)
    refine ⟨-k, ?_⟩
    omega
  have hval_even : (2 : ℤ) ∣ (((1 : ZMod n) - v).val : ℤ) := by
    have := dvd_add hdvd_two h1v
    simpa using this
  exact Int.natCast_dvd_natCast.mp hval_even

/-- Any integer lift `k` of `v : (ZMod n)ˣ` yields `sigmaParam n v = Int.gcd (1 - k) n`. -/
theorem sigmaParam_eq_gcd_int {n : ℕ} (v : (ZMod n)ˣ) {k : ℤ} (hk : (k : ZMod n) = v) :
    sigmaParam n v = Int.gcd (1 - k) n := by
  rw [sigmaParam_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · let vZ : ℤˣ := v
    have hkv : k = (vZ : ℤ) := hk
    change Nat.gcd (1 - (vZ : ℤ)).natAbs 0 = Int.gcd (1 - k) (0 : ℤ)
    rw [Nat.gcd_zero_right, Int.gcd_zero_right, hkv]
  have : NeZero n := ⟨hn0⟩
  have hzmod : ((((1 : ZMod n) - v).val : ℤ) : ZMod n) = ((1 - k : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hk]
  have hdvd : (n : ℤ) ∣ (((1 : ZMod n) - v).val : ℤ) - (1 - k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hzmod, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have heq : (((1 : ZMod n) - v).val : ℤ) = (1 - k) + (n : ℤ) * q := by linarith
  change Int.gcd (((1 : ZMod n) - v).val : ℤ) (n : ℤ) = Int.gcd (1 - k) (n : ℤ)
  rw [heq]
  apply Nat.dvd_antisymm
  · refine Int.dvd_gcd ?_ (Int.gcd_dvd_right (1 - k + (n : ℤ) * q) (n : ℤ))
    have hd1 : (Int.gcd (1 - k + (n : ℤ) * q) (n : ℤ) : ℤ) ∣ 1 - k + (n : ℤ) * q :=
      Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (1 - k + (n : ℤ) * q) (n : ℤ) : ℤ) ∣ (n : ℤ) * q :=
      dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) q
    simpa using dvd_sub hd1 hd2
  · refine Int.dvd_gcd ?_ (Int.gcd_dvd_right (1 - k) (n : ℤ))
    exact dvd_add (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) q)

/-- Symmetric integer-gcd formula `sigmaParam n v = Int.gcd (k - 1) n` for any integer lift
`k` of `v`. -/
theorem sigmaParam_eq_gcd_int_sub_one {n : ℕ} (v : (ZMod n)ˣ) {k : ℤ} (hk : (k : ZMod n) = v) :
    sigmaParam n v = Int.gcd (k - 1) n := by
  rw [sigmaParam_eq_gcd_int v hk]
  simp only [Int.gcd, ← Int.natAbs_neg (1 - k), neg_sub]

/-- Integer-gcd formula specialized to `(v : ZMod n).val` when `n ≠ 0`. -/
theorem sigmaParam_eq_gcd_int_val {n : ℕ} [NeZero n] (v : (ZMod n)ˣ) :
    sigmaParam n v = Int.gcd (1 - ((v : ZMod n).val : ℤ)) n :=
  sigmaParam_eq_gcd_int v (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])

/-- For `2 ≤ n`, `sigmaParam n v = Nat.gcd ((v : ZMod n).val - 1) n`. -/
theorem sigmaParam_eq_gcd_val_sub_one {n : ℕ} (v : (ZMod n)ˣ) (hn : 2 ≤ n) :
    sigmaParam n v = Nat.gcd ((v : ZMod n).val - 1) n := by
  have : NeZero n := ⟨by omega⟩
  have h1le : 1 ≤ (v : ZMod n).val := by
    by_contra hlt
    have hv0 : (v : ZMod n).val = 0 := by omega
    have hv_zero : (v : ZMod n) = 0 := by
      rw [← ZMod.natCast_zmod_val (v : ZMod n), hv0, Nat.cast_zero]
    have h01 : (0 : ZMod n) = 1 := isUnit_zero_iff.mp (hv_zero ▸ v.isUnit)
    have hval := congrArg ZMod.val h01
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : n ≠ 1)] at hval
    omega
  rw [sigmaParam_eq_gcd_int_sub_one v (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])]
  have hcast : (((v : ZMod n).val - 1 : ℕ) : ℤ) = ((v : ZMod n).val : ℤ) - 1 := by omega
  rw [← hcast]
  rfl

/-- `sigmaParam n 1 = n` for all `n : ℕ`. -/
@[simp]
theorem sigmaParam_one (n : ℕ) : sigmaParam n 1 = n := by
  simp [sigmaParam]

/-- `sigmaParam n (-1) = Nat.gcd 2 n` for all `n : ℕ`. -/
theorem sigmaParam_neg_one (n : ℕ) : sigmaParam n (-1) = Nat.gcd 2 n := by
  have h := sigmaParam_eq_gcd_int (n := n) (-1) (k := -1) (by simp)
  rw [h]
  norm_num [Int.gcd]

/-! ### Affine derangements -/

/-- Scoped decidability predicate for membership of an affine transformation in `derangements`. -/
scoped instance instDecidablePredMemDerangements {n : ℕ} [NeZero n] :
    DecidablePred (fun π : TauCeti.AffineGroup (ZMod n) ↦
      MulAction.toPerm π ∈ derangements (ZMod n)) :=
  fun π ↦ decidable_of_iff (∀ x : ZMod n, π • x ≠ x) Iff.rfl

/-- The finite set `\Delta_n` of derangements in `TauCeti.AffineGroup (ZMod n)`. -/
def affineDerangements (n : ℕ) [NeZero n] : Finset (TauCeti.AffineGroup (ZMod n)) :=
  Finset.univ.filter (fun π ↦ MulAction.toPerm π ∈ derangements (ZMod n))

/-- Definitional unfolding of `affineDerangements`. -/
theorem affineDerangements_def (n : ℕ) [NeZero n] :
    affineDerangements n =
      Finset.univ.filter (fun π ↦ MulAction.toPerm π ∈ derangements (ZMod n)) := rfl

/-- Membership in `affineDerangements n` in terms of `derangements (ZMod n)`. -/
theorem mem_affineDerangements_iff {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ affineDerangements n ↔ MulAction.toPerm π ∈ derangements (ZMod n) := by
  simp [affineDerangements]

/-- Membership in `affineDerangements n` in terms of fixed-point-freeness on `ZMod n`. -/
theorem mem_affineDerangements_iff_forall {n : ℕ} [NeZero n]
    (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ affineDerangements n ↔ ∀ x : ZMod n, π • x ≠ x := by
  rw [mem_affineDerangements_iff]
  rfl

/-- Existence of a solution to `a * x = u` in `ZMod n` is equivalent to `gcd a.val n ∣ u.val`. -/
theorem exists_mul_eq_iff_gcd_dvd {n : ℕ} [NeZero n] (a u : ZMod n) :
    (∃ x : ZMod n, a * x = u) ↔ Nat.gcd a.val n ∣ u.val := by
  constructor
  · rintro ⟨x, hax⟩
    have hmod : ((a.val * x.val : ℕ) : ZMod n) = (u.val : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hax]
    have hdvd_n : (n : ℤ) ∣ ((a.val * x.val : ℕ) : ℤ) - (u.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hax, sub_self]
    have hdvd_d : (Nat.gcd a.val n : ℤ) ∣ (a.val * x.val : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _
    have hdvd_n' : (Nat.gcd a.val n : ℤ) ∣ (n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hdvd_u : (Nat.gcd a.val n : ℤ) ∣ (u.val : ℤ) := by
      have hsub := dvd_sub hdvd_d (dvd_trans hdvd_n' hdvd_n)
      simpa using hsub
    exact Int.natCast_dvd_natCast.mp hdvd_u
  · rintro ⟨q, hq⟩
    refine ⟨((Nat.gcdA a.val n * q : ℤ) : ZMod n), ?_⟩
    have hbez : (Nat.gcd a.val n : ℤ) =
        a.val * Nat.gcdA a.val n + n * Nat.gcdB a.val n :=
      Nat.gcd_eq_gcd_ab a.val n
    have hu_eq : (u.val : ℤ) =
        a.val * (Nat.gcdA a.val n * q) + n * (Nat.gcdB a.val n * q) := by
      calc
        (u.val : ℤ) = ((Nat.gcd a.val n * q : ℕ) : ℤ) := by exact_mod_cast hq
        _ = (Nat.gcd a.val n : ℤ) * (q : ℤ) := by push_cast; rfl
        _ = (a.val * Nat.gcdA a.val n + n * Nat.gcdB a.val n) * q := by rw [hbez]
        _ = a.val * (Nat.gcdA a.val n * q) + n * (Nat.gcdB a.val n * q) := by ring
    have hcast := congrArg (Int.cast (R := ZMod n)) hu_eq
    have h1 : ((a.val * (Nat.gcdA a.val n * q) : ℤ) : ZMod n) =
        a * ((Nat.gcdA a.val n * q : ℤ) : ZMod n) := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 : ((n * (Nat.gcdB a.val n * q) : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    rw [Int.cast_add, h1, h2, add_zero, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast
    exact hcast.symm

/-- An affine map `π` is a derangement if and only if `sigmaParam n π.right` does not divide
the translation residue `π.left.toAdd.val`. -/
theorem mem_affineDerangements_iff_not_dvd {n : ℕ} [NeZero n]
    (π : TauCeti.AffineGroup (ZMod n)) :
    π ∈ affineDerangements n ↔ ¬ sigmaParam n π.right ∣ π.left.toAdd.val := by
  rw [mem_affineDerangements_iff_forall]
  have hiff : (∀ x : ZMod n, π • x ≠ x) ↔
      ¬ ∃ x : ZMod n, ((1 : ZMod n) - π.right) * x = π.left.toAdd := by
    constructor
    · rintro h ⟨x, hx⟩
      apply h x
      rw [TauCeti.AffineGroup.smul_def, ← hx]
      ring
    · intro h x hx
      apply h
      refine ⟨x, ?_⟩
      rw [TauCeti.AffineGroup.smul_def] at hx
      calc
        ((1 : ZMod n) - π.right) * x = x - (π.right : ZMod n) * x := by ring
        _ = (π.left.toAdd + (π.right : ZMod n) * x) - (π.right : ZMod n) * x := by rw [hx]
        _ = π.left.toAdd := add_sub_cancel_right _ _
  rw [hiff, exists_mul_eq_iff_gcd_dvd, sigmaParam_def]

/-- Characterization of `affineElem u v ∈ affineDerangements n`. -/
theorem affineElem_mem_affineDerangements_iff {n : ℕ} [NeZero n] (u : ZMod n) (v : (ZMod n)ˣ) :
    affineElem u v ∈ affineDerangements n ↔ ¬ sigmaParam n v ∣ u.val := by
  simpa using mem_affineDerangements_iff_not_dvd (affineElem u v)

/-- For a derangement `π`, `x - π • x` is nonzero for every `x : ZMod n`. -/
theorem sub_smul_ne_zero_of_mem_affineDerangements {n : ℕ} [NeZero n]
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ affineDerangements n) (x : ZMod n) :
    x - (π • x : ZMod n) ≠ 0 := by
  rw [sub_ne_zero]
  exact ((mem_affineDerangements_iff_forall π).mp hπ x).symm

/-! ### Wang--Sun sums and auxiliary arithmetic/analytic blocks -/

/-- The Wang--Sun summand attached to `ζ : ℂ` and `π : TauCeti.AffineGroup (ZMod n)`. -/
noncomputable def wangSunTerm (ζ : ℂ) {n : ℕ} [NeZero n]
    (π : TauCeti.AffineGroup (ZMod n)) : ℂ :=
  ((Equiv.Perm.sign (MulAction.toPerm π : Equiv.Perm (ZMod n)) : ℤ) : ℂ) *
    ∏ x : ZMod n, (1 + ζ ^ (x - (π • x : ZMod n)).val) / (1 - ζ ^ (x - (π • x : ZMod n)).val)

/-- Definitional unfolding of `wangSunTerm`. -/
theorem wangSunTerm_def (ζ : ℂ) {n : ℕ} [NeZero n] (π : TauCeti.AffineGroup (ZMod n)) :
    wangSunTerm ζ π =
      ((Equiv.Perm.sign (MulAction.toPerm π : Equiv.Perm (ZMod n)) : ℤ) : ℂ) *
        ∏ x : ZMod n,
          (1 + ζ ^ (x - (π • x : ZMod n)).val) / (1 - ζ ^ (x - (π • x : ZMod n)).val) := rfl

/-- The Wang--Sun sum `S_n(A)` restricted to a subset `A` of `TauCeti.AffineGroup (ZMod n)`. -/
noncomputable def wangSunSubsetSum (ζ : ℂ) (n : ℕ) [NeZero n]
    (A : Finset (TauCeti.AffineGroup (ZMod n))) : ℂ :=
  ∑ π ∈ A ∩ affineDerangements n, wangSunTerm ζ π

/-- Definitional unfolding of `wangSunSubsetSum`. -/
theorem wangSunSubsetSum_def (ζ : ℂ) (n : ℕ) [NeZero n]
    (A : Finset (TauCeti.AffineGroup (ZMod n))) :
    wangSunSubsetSum ζ n A = ∑ π ∈ A ∩ affineDerangements n, wangSunTerm ζ π := rfl

/-- The full Wang--Sun sum `S_n` over `affineDerangements n` at `\zeta = \exp(2\pi i / n)`. -/
noncomputable def wangSunSum (n : ℕ) [NeZero n] : ℂ :=
  wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n Finset.univ

/-- Definitional unfolding of `wangSunSum`. -/
theorem wangSunSum_def (n : ℕ) [NeZero n] :
    wangSunSum n =
      wangSunSubsetSum (Complex.exp (2 * Real.pi * Complex.I / n)) n Finset.univ := rfl

/-- Expansion of `wangSunSum n` as a sum over `affineDerangements n`. -/
theorem wangSunSum_eq_sum_affineDerangements (n : ℕ) [NeZero n] :
    wangSunSum n =
      ∑ π ∈ affineDerangements n, wangSunTerm (Complex.exp (2 * Real.pi * Complex.I / n)) π := by
  simp [wangSunSum, wangSunSubsetSum]

/-- The block `\Psi_{n, \sigma}(r)`: `1` when `n / \sigma` is even and
`i \cot(\pi r / \sigma)` when `n / \sigma` is odd. -/
noncomputable def psiBlock (n σ : ℕ) (r : ℤ) : ℂ :=
  if Even (n / σ) then 1 else Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)

/-- Definitional unfolding of `psiBlock`. -/
theorem psiBlock_def (n σ : ℕ) (r : ℤ) :
    psiBlock n σ r =
      if Even (n / σ) then 1 else Complex.I * (Real.cot (Real.pi * r / σ) : ℂ) := rfl

/-- Value of `psiBlock n σ r` when `n / σ` is even. -/
theorem psiBlock_of_even {n σ : ℕ} (r : ℤ) (h : Even (n / σ)) : psiBlock n σ r = 1 := by
  rw [psiBlock_def]
  split_ifs
  rfl

/-- Value of `psiBlock n σ r` when `n / σ` is odd. -/
theorem psiBlock_of_not_even {n σ : ℕ} (r : ℤ) (h : ¬ Even (n / σ)) :
    psiBlock n σ r = Complex.I * (Real.cot (Real.pi * r / σ) : ℂ) := by
  rw [psiBlock_def]
  split_ifs
  rfl

/-- The alternating cotangent power sum
`C_\sigma = \sum_{r=1}^{\sigma-1} (-1)^r (i \cot(\pi r / \sigma))^\sigma`. -/
noncomputable def cotSum (σ : ℕ) : ℂ :=
  ∑ r ∈ Finset.Ico 1 σ, (-1 : ℂ) ^ r * (Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)) ^ σ

/-- Definitional unfolding of `cotSum`. -/
theorem cotSum_def (σ : ℕ) :
    cotSum σ =
      ∑ r ∈ Finset.Ico 1 σ,
        (-1 : ℂ) ^ r * (Complex.I * (Real.cot (Real.pi * r / σ) : ℂ)) ^ σ := rfl

/-- The real expression
`(-1)^{\sigma/2} \sum_{r=1}^{\sigma-1} (-1)^r \cot^\sigma(\pi r / \sigma)`. -/
noncomputable def cotSumReal (σ : ℕ) : ℝ :=
  (-1 : ℝ) ^ (σ / 2) * ∑ r ∈ Finset.Ico 1 σ, (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / σ)) ^ σ

/-- Definitional unfolding of `cotSumReal`. -/
theorem cotSumReal_def (σ : ℕ) :
    cotSumReal σ =
      (-1 : ℝ) ^ (σ / 2) *
        ∑ r ∈ Finset.Ico 1 σ, (-1 : ℝ) ^ r * (Real.cot (Real.pi * r / σ)) ^ σ := rfl

/-- When `\sigma` is even, `cotSum \sigma` equals the real value `cotSumReal \sigma` coerced
to `ℂ`. -/
theorem cotSum_eq_cotSumReal {σ : ℕ} (hσ : Even σ) :
    cotSum σ = (cotSumReal σ : ℂ) := by
  obtain ⟨m, hm⟩ := hσ
  have hm_half : σ / 2 = m := by omega
  have hσ_eq : σ = 2 * m := by omega
  have hIpow : Complex.I ^ σ = (-1 : ℂ) ^ (σ / 2) := by
    rw [hm_half, hσ_eq, pow_mul, Complex.I_sq]
  rw [cotSum_def, cotSumReal_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_pow, hIpow]
  ring

/-- The multiplication sign `\epsilon_n(\sigma) = (-1)^{\sigma (n/2 - 1) / 2}`. -/
def epsSign (n σ : ℕ) : ℤ :=
  (-1 : ℤ) ^ (σ * (n / 2 - 1) / 2)

/-- Definitional unfolding of `epsSign`. -/
theorem epsSign_def (n σ : ℕ) :
    epsSign n σ = (-1 : ℤ) ^ (σ * (n / 2 - 1) / 2) := rfl

/-- The local unit multiplicity
`N_n(\sigma) = |\{v \in (\Z/n\Z)^\times : \gcd(1 - v, n) = \sigma\}|`,
totalized to `0` at `n = 0`. -/
def localCount (n σ : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | m + 1 => (Finset.univ.filter fun v : (ZMod (m + 1))ˣ ↦ sigmaParam (m + 1) v = σ).card

/-- `localCount 0 σ = 0`. -/
@[simp]
theorem localCount_zero (σ : ℕ) : localCount 0 σ = 0 := rfl

/-- For `n ≠ 0`, `localCount n σ` counts units `v : (ZMod n)ˣ` with `sigmaParam n v = σ`. -/
theorem localCount_eq_card {n : ℕ} [NeZero n] (σ : ℕ) :
    localCount n σ = (Finset.univ.filter fun v : (ZMod n)ˣ ↦ sigmaParam n v = σ).card := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- The inner divisor block `J_{n, \sigma}` in the divisor reduction formula. -/
noncomputable def jBlock (n σ : ℕ) : ℂ :=
  if Even (n / σ) then -1 else cotSum σ

/-- Definitional unfolding of `jBlock`. -/
theorem jBlock_def (n σ : ℕ) :
    jBlock n σ = if Even (n / σ) then -1 else cotSum σ := rfl

/-- Value of `jBlock n σ` when `n / σ` is even. -/
theorem jBlock_of_even {n σ : ℕ} (h : Even (n / σ)) : jBlock n σ = -1 := by
  rw [jBlock_def]
  split_ifs
  rfl

/-- Value of `jBlock n σ` when `n / σ` is odd. -/
theorem jBlock_of_not_even {n σ : ℕ} (h : ¬ Even (n / σ)) : jBlock n σ = cotSum σ := by
  rw [jBlock_def]
  split_ifs
  rfl

/-! ### Primitive-root invariance -/

private theorem pow_mod_eq_pow_of_pow_eq_one {ζ : ℂ} {n : ℕ} (hζ : ζ ^ n = 1) (k : ℕ) :
    ζ ^ (k % n) = ζ ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Conjugating `π` by a pure linear scaling `affineElem 0 ua` where `(ua : ZMod n) = a` turns
`wangSunTerm (ζ ^ a) π` into `wangSunTerm ζ (τ * π * τ⁻¹)`. -/
private theorem wangSunTerm_pow_eq_conj {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1)
    (a : ℕ) (ua : (ZMod n)ˣ) (hua : (ua : ZMod n) = a)
    (π : TauCeti.AffineGroup (ZMod n)) :
    wangSunTerm (ζ ^ a) π =
      wangSunTerm ζ (affineElem 0 ua * π * (affineElem 0 ua)⁻¹) := by
  let τ : TauCeti.AffineGroup (ZMod n) := affineElem 0 ua
  have hperm : (MulAction.toPerm (τ * π * τ⁻¹) : Equiv.Perm (ZMod n)) =
      (MulAction.toPerm τ : Equiv.Perm (ZMod n)) *
        (MulAction.toPerm π : Equiv.Perm (ZMod n)) *
        (MulAction.toPerm τ : Equiv.Perm (ZMod n))⁻¹ := by
    change MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) (τ * π * τ⁻¹) =
      MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) τ *
        MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) π *
        (MulAction.toPermHom (TauCeti.AffineGroup (ZMod n)) (ZMod n) τ)⁻¹
    simp only [map_mul, map_inv]
  have hsign : Equiv.Perm.sign (MulAction.toPerm (τ * π * τ⁻¹) : Equiv.Perm (ZMod n)) =
      Equiv.Perm.sign (MulAction.toPerm π : Equiv.Perm (ZMod n)) := by
    rw [hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      mul_comm (Equiv.Perm.sign (MulAction.toPerm τ : Equiv.Perm (ZMod n))), mul_assoc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (MulAction.toPerm τ : Equiv.Perm (ZMod n))) with
      h | h <;> simp [h]
  rw [wangSunTerm_def, wangSunTerm_def, hsign]
  congr 1
  refine Finset.prod_nbij (fun x : ZMod n ↦ (τ • x : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ MulAction.injective τ h)
    (fun y _ ↦ ⟨(τ⁻¹ • y : ZMod n), Finset.mem_univ _, by simp⟩) fun x _ ↦ ?_
  have hdiff : (τ • x : ZMod n) - ((τ * π * τ⁻¹) • (τ • x : ZMod n) : ZMod n) =
      (a : ZMod n) * (x - (π • x : ZMod n)) := by
    have hact : ((τ * π * τ⁻¹) • (τ • x : ZMod n) : ZMod n) =
        (τ • (π • x : ZMod n) : ZMod n) := by
      rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    rw [hact]
    simp only [τ, affineElem_smul, zero_add, hua]
    ring
  have hval : ((τ • x : ZMod n) - ((τ * π * τ⁻¹) • (τ • x : ZMod n) : ZMod n)).val =
      (a * (x - (π • x : ZMod n)).val) % n := by
    rw [hdiff, ← ZMod.val_natCast n (a * (x - (π • x : ZMod n)).val)]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hval, pow_mod_eq_pow_of_pow_eq_one hζ, ← pow_mul, mul_comm a, pow_mul]

/-- The Wang--Sun subset sum `wangSunSubsetSum ζ n A` does not depend on the choice of
primitive `n`-th root of unity `ζ`, provided `A` is closed under left-multiplication by
translations. -/
theorem wangSunSubsetSum_primitiveRoot_eq {n : ℕ} [NeZero n] {ζ ζ' : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hζ' : IsPrimitiveRoot ζ' n)
    (A : Finset (TauCeti.AffineGroup (ZMod n)))
    (hA : ∀ (w : ZMod n) (π : TauCeti.AffineGroup (ZMod n)),
      π ∈ A → SemidirectProduct.inl (Multiplicative.ofAdd w) * π ∈ A) :
    wangSunSubsetSum ζ n A = wangSunSubsetSum ζ' n A := by
  obtain ⟨a, _, ha_pow⟩ := hζ.eq_pow_of_pow_eq_one hζ'.pow_eq_one
  have ha_cop : a.Coprime n := (hζ.pow_iff_coprime (NeZero.pos n) a).mp (ha_pow.symm ▸ hζ')
  let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a ha_cop
  have hua : (ua : ZMod n) = a := ZMod.coe_unitOfCoprime a ha_cop
  let τ : TauCeti.AffineGroup (ZMod n) := affineElem 0 ua
  let conj : TauCeti.AffineGroup (ZMod n) → TauCeti.AffineGroup (ZMod n) :=
    fun π ↦ τ * π * τ⁻¹
  have hconj_eq : ∀ π : TauCeti.AffineGroup (ZMod n),
      conj π = affineElem ((a : ZMod n) * π.left.toAdd) π.right := by
    intro π
    rw [← affineGroup_eq_affineElem π]
    dsimp [conj, τ]
    simp only [affineElem_inv, affineElem_mul, mul_zero, neg_zero, add_zero, zero_add, hua]
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  have hconj_mem_A : ∀ π ∈ A, conj π ∈ A := by
    intro π hπ
    rw [hconj_eq π]
    have hmul : SemidirectProduct.inl (Multiplicative.ofAdd (((a : ZMod n) - 1) * π.left.toAdd)) *
        π = affineElem ((a : ZMod n) * π.left.toAdd) π.right := by
      rw [inl_ofAdd_eq_affineElem]
      nth_rw 2 [← affineGroup_eq_affineElem π]
      rw [affineElem_mul, Units.val_one, one_mul, one_mul]
      congr 1
      ring
    rw [← hmul]
    exact hA _ π hπ
  have hconj_mem_der : ∀ π ∈ affineDerangements n, conj π ∈ affineDerangements n := by
    intro π hπ
    rw [mem_affineDerangements_iff_forall] at hπ ⊢
    intro y
    have hne : (τ • (π • (τ⁻¹ • y : ZMod n) : ZMod n) : ZMod n) ≠ (τ • (τ⁻¹ • y : ZMod n)) :=
      fun h ↦ hπ (τ⁻¹ • y : ZMod n) (MulAction.injective τ h)
    calc
      (conj π • y : ZMod n) = ((τ * π * τ⁻¹) • y : ZMod n) := rfl
      _ = (τ • (π • (τ⁻¹ • y : ZMod n) : ZMod n) : ZMod n) := by rw [mul_smul, mul_smul]
      _ ≠ (τ • (τ⁻¹ • y : ZMod n) : ZMod n) := hne
      _ = y := smul_inv_smul τ y
  have hconj_maps : ∀ π ∈ A ∩ affineDerangements n, conj π ∈ A ∩ affineDerangements n := by
    intro π hπ
    rw [Finset.mem_inter] at hπ ⊢
    exact ⟨hconj_mem_A π hπ.1, hconj_mem_der π hπ.2⟩
  have hconj_inj : Set.InjOn conj (↑(A ∩ affineDerangements n) : Set _) := by
    intro π₁ _ π₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  have hconj_img : (A ∩ affineDerangements n).image conj = A ∩ affineDerangements n := by
    apply Finset.eq_of_subset_of_card_le
    · intro ρ hρ
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hρ
      exact hconj_maps π hπ
    · rw [Finset.card_image_of_injOn hconj_inj]
  have hconj_surj : Set.SurjOn conj (↑(A ∩ affineDerangements n) : Set _)
      (↑(A ∩ affineDerangements n) : Set _) := by
    intro ρ hρ
    rw [Finset.mem_coe, ← hconj_img, Finset.mem_image] at hρ
    obtain ⟨π, hπ, hπρ⟩ := hρ
    exact ⟨π, Finset.mem_coe.mpr hπ, hπρ⟩
  symm
  rw [wangSunSubsetSum_def, wangSunSubsetSum_def]
  refine Finset.sum_nbij conj hconj_maps hconj_inj hconj_surj fun π _ ↦ ?_
  rw [← ha_pow]
  exact wangSunTerm_pow_eq_conj hζ.pow_eq_one a ua hua π

/-- The full Wang--Sun sum `wangSunSum n` equals `wangSunSubsetSum ζ n Finset.univ` for any
primitive `n`-th root of unity `ζ`. -/
theorem wangSunSum_eq_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    wangSunSum n = wangSunSubsetSum ζ n Finset.univ := by
  rw [wangSunSum_def]
  exact wangSunSubsetSum_primitiveRoot_eq
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) hζ Finset.univ
    (fun _ _ _ ↦ Finset.mem_univ _)

/-! ### Non-vanishing helpers and power representation -/

/-- For a primitive `n`-th root of unity `ζ` and a derangement `π`, none of the denominators
`1 - ζ ^ (x - π • x).val` vanish. -/
theorem one_sub_pow_ne_zero_of_mem_affineDerangements {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {π : TauCeti.AffineGroup (ZMod n)}
    (hπ : π ∈ affineDerangements n) (x : ZMod n) :
    1 - ζ ^ (x - π • x).val ≠ 0 := by
  rw [sub_ne_zero]
  intro hpow
  have hdvd : n ∣ (x - π • x).val := (hζ.pow_eq_one_iff_dvd _).mp hpow.symm
  have hpos : 0 < (x - π • x).val := by
    have hne : x - π • x ≠ 0 := sub_smul_ne_zero_of_mem_affineDerangements hπ x
    exact Nat.pos_of_ne_zero fun h0 ↦ hne ((ZMod.val_eq_zero _).mp h0)
  have hlt : (x - π • x).val < n := ZMod.val_lt _
  exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hdvd

/-- Denominator non-vanishing specialized to `ζ = Complex.exp (2 * Real.pi * Complex.I / n)`. -/
theorem one_sub_exp_pow_ne_zero_of_mem_affineDerangements {n : ℕ} [NeZero n]
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ affineDerangements n) (x : ZMod n) :
    1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (x - π • x).val ≠ 0 :=
  one_sub_pow_ne_zero_of_mem_affineDerangements
    (Complex.isPrimitiveRoot_exp n (NeZero.ne n)) hπ x

/-- If `σ ≠ 0` and `(σ : ℤ)` does not divide `r`, then `Real.sin (Real.pi * r / σ) ≠ 0`. -/
theorem sin_pi_mul_div_ne_zero {σ : ℕ} (hσ : σ ≠ 0) {r : ℤ} (hr : ¬ ((σ : ℤ) ∣ r)) :
    Real.sin (Real.pi * r / σ) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro k hk
  apply hr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hσR : (σ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hσ
  have hreal : (k : ℝ) * (σ : ℝ) = (r : ℝ) := by
    have h1 : (k : ℝ) * Real.pi * (σ : ℝ) = (Real.pi * r / σ) * (σ : ℝ) :=
      congrArg (· * (σ : ℝ)) hk
    rw [div_mul_cancel₀ _ hσR] at h1
    have h2 : Real.pi * ((k : ℝ) * (σ : ℝ)) = Real.pi * (r : ℝ) := by linarith
    exact mul_left_cancel₀ hpi h2
  have hint : k * (σ : ℤ) = r := by exact_mod_cast hreal
  exact ⟨k, by linarith⟩

/-- Auxiliary fiberwise grouping: multiplying by `a : ZMod n` maps `ZMod n` onto the multiples
of `d := Nat.gcd a.val n` with uniform fiber cardinality `d`. -/
private theorem prod_mul_left_eq_prod_range_pow {n : ℕ} [NeZero n] (a : ZMod n)
    (f : ZMod n → ℂ) :
    (∏ x : ZMod n, f (a * x)) =
      (∏ m ∈ Finset.range (n / Nat.gcd a.val n), f (((Nat.gcd a.val n * m : ℕ) : ZMod n))) ^
        Nat.gcd a.val n := by
  let d : ℕ := Nat.gcd a.val n
  let N : ℕ := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (NeZero.pos n)
  have hd_dvd : d ∣ n := Nat.gcd_dvd_right _ _
  have hdN : d * N = n := Nat.mul_div_cancel' hd_dvd
  have hN_pos : 0 < N := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hdN
    exact NeZero.ne n hdN.symm
  let t : Finset (ZMod n) := (Finset.range N).image (fun m ↦ ((d * m : ℕ) : ZMod n))
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod n)), a * x ∈ t := by
    intro x _
    have hdvd : d ∣ (a * x).val := (exists_mul_eq_iff_gcd_dvd a (a * x)).mp ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := hdvd
    have hm_lt : m < N := by
      have hlt : d * m < d * N := by
        rw [← hm, hdN]
        exact ZMod.val_lt (a * x)
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, ?_⟩
    rw [← hm, ZMod.natCast_zmod_val]
  have hfiber_card : ∀ y ∈ t, (Finset.univ.filter fun x : ZMod n ↦ a * x = y).card = d := by
    intro y hy
    have hdvd_y : d ∣ y.val := by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hm
      have hdm_lt : d * m < n := by
        rw [← hdN]
        exact Nat.mul_lt_mul_left hd_pos |>.mpr hm
      rw [ZMod.val_natCast_of_lt hdm_lt]
      exact ⟨m, rfl⟩
    obtain ⟨x₀, hx₀⟩ := (exists_mul_eq_iff_gcd_dvd a y).mpr hdvd_y
    obtain ⟨a₀, ha₀⟩ := Nat.gcd_dvd_left a.val n
    have ha₀_cop : a₀.Coprime N := by
      have hgcd : Nat.gcd (d * a₀) (d * N) = d := by
        rw [← ha₀, hdN]
      rw [Nat.gcd_mul_left] at hgcd
      have : Nat.gcd a₀ N = 1 := by
        have h' : d * Nat.gcd a₀ N = d * 1 := by simpa using hgcd
        exact Nat.eq_of_mul_eq_mul_left hd_pos h'
      exact Nat.coprime_iff_gcd_eq_one.mpr this
    let φ : ℕ → ZMod n := fun k ↦ ((k * N : ℕ) : ZMod n) + x₀
    rw [← Finset.card_range d]
    symm
    refine Finset.card_nbij φ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp [φ]
      have hmul_zero : a * ((k * N : ℕ) : ZMod n) = 0 := by
        have hcalc : a * ((k * N : ℕ) : ZMod n) = ((a₀ * k * n : ℕ) : ZMod n) := by
          rw [← ZMod.natCast_zmod_val a]
          have hmulN : a.val * (k * N) = a₀ * k * n := by
            rw [ha₀]
            conv_rhs => rw [← hdN]
            change a.val.gcd n * a₀ * (k * N) = a₀ * k * (a.val.gcd n * N)
            ring
          rw [← Nat.cast_mul, hmulN]
        rw [hcalc, Nat.cast_mul, ZMod.natCast_self, mul_zero]
      rw [mul_add, hmul_zero, zero_add, hx₀]
    · intro k₁ hk₁ k₂ hk₂ hfeq
      rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
      have hsub : ((k₁ * N : ℕ) : ZMod n) = ((k₂ * N : ℕ) : ZMod n) :=
        add_right_cancel hfeq
      have h1_lt : k₁ * N < n := by
        rw [← hdN]
        exact Nat.mul_lt_mul_right hN_pos |>.mpr hk₁
      have h2_lt : k₂ * N < n := by
        rw [← hdN]
        exact Nat.mul_lt_mul_right hN_pos |>.mpr hk₂
      have hval := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h2_lt] at hval
      exact Nat.eq_of_mul_eq_mul_right hN_pos hval
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let z : ZMod n := x - x₀
      have haz : a * z = 0 := by
        dsimp [z]
        rw [mul_sub, hx, hx₀, sub_self]
      have hdvd_az : n ∣ a.val * z.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact haz
      have hdvd_Nz : N ∣ a₀ * z.val := by
        have hdvd_az' : d * N ∣ d * (a₀ * z.val) := by
          rw [hdN, ← mul_assoc, ← ha₀]
          exact hdvd_az
        exact Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_az'
      have hN_dvd_z : N ∣ z.val := ha₀_cop.symm.dvd_of_dvd_mul_left hdvd_Nz
      obtain ⟨k, hk_eq⟩ := hN_dvd_z
      have hk_lt : k < d := by
        have hlt : k * N < d * N := by
          rw [mul_comm k N, ← hk_eq, hdN]
          exact ZMod.val_lt z
        exact Nat.lt_of_mul_lt_mul_right hlt
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      dsimp [φ]
      rw [mul_comm k N, ← hk_eq, ZMod.natCast_zmod_val]
      exact sub_add_cancel x x₀
  have hinj_range : Set.InjOn (fun m ↦ ((d * m : ℕ) : ZMod n)) (Finset.range N : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hm
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    have h1_lt : d * m₁ < n := by
      rw [← hdN]
      exact Nat.mul_lt_mul_left hd_pos |>.mpr hm₁
    have h2_lt : d * m₂ < n := by
      rw [← hdN]
      exact Nat.mul_lt_mul_left hd_pos |>.mpr hm₂
    have hval := congrArg ZMod.val hm
    rw [ZMod.val_natCast_of_lt h1_lt, ZMod.val_natCast_of_lt h2_lt] at hval
    exact Nat.eq_of_mul_eq_mul_left hd_pos hval
  calc
    (∏ x : ZMod n, f (a * x))
        = ∏ y ∈ t, ∏ _x ∈ Finset.univ with a * _x = y, f y :=
      (Finset.prod_fiberwise_of_maps_to' hmaps f).symm
    _ = ∏ y ∈ t, f y ^ d := by
      refine Finset.prod_congr rfl fun y hy ↦ ?_
      rw [Finset.prod_const, hfiber_card y hy]
    _ = (∏ y ∈ t, f y) ^ d := Finset.prod_pow _ _ _
    _ = (∏ m ∈ Finset.range N, f ((d * m : ℕ) : ZMod n)) ^ d := by
      congr 1
      exact Finset.prod_image hinj_range

/-- Auxiliary evaluation of `exp (2 * π * I / n) ^ (((σ * m : ℕ) : ZMod n) - u).val`. -/
private theorem exp_zmod_sub_val {n σ : ℕ} [NeZero n] (u : ZMod n) (m : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((((σ * m : ℕ) : ZMod n) - u).val) =
      ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ σ) ^ m /
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ u.val := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ_prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hζ_pow : ζ ^ n = 1 := hζ_prim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hcast : (((((σ * m : ℕ) : ZMod n) - u).val : ℤ) : ZMod n) =
      (((σ * m : ℕ) : ℤ) - (u.val : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hdvd : (n : ℤ) ∣ (((((σ * m : ℕ) : ZMod n) - u).val : ℤ)) -
      (((σ * m : ℕ) : ℤ) - (u.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcast]
    simp
  obtain ⟨k, hk⟩ := hdvd
  have hdiff : ((((σ * m : ℕ) : ZMod n) - u).val : ℤ) =
      (σ * m : ℕ) - (u.val : ℤ) + (n : ℤ) * k := by linarith
  have hzpow : ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val : ℤ) =
      ζ ^ ((σ * m : ℕ) : ℤ) * (ζ ^ (u.val : ℤ))⁻¹ := by
    rw [hdiff, zpow_add₀ hζ_ne, zpow_sub₀ hζ_ne, zpow_mul,
      show ζ ^ (n : ℤ) = (ζ ^ n : ℂ) by norm_cast, hζ_pow, one_zpow, mul_one,
      div_eq_mul_inv]
  calc
    ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val)
        = ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val : ℤ) := by norm_cast
    _ = ζ ^ ((σ * m : ℕ) : ℤ) * (ζ ^ (u.val : ℤ))⁻¹ := hzpow
    _ = (ζ ^ σ) ^ m / ζ ^ u.val := by
      rw [← div_eq_mul_inv, ← pow_mul]
      norm_cast

/-- Reindex a product over powers `μ ^ m` (`m < N`) as a product over `nthRootsFinset N 1`. -/
private theorem prod_range_eq_prod_nthRootsFinset {μ : ℂ} {N : ℕ} (hN_pos : 0 < N)
    (hμ : IsPrimitiveRoot μ N) (F : ℂ → ℂ) :
    (∏ m ∈ Finset.range N, F (μ ^ m)) = ∏ η ∈ Polynomial.nthRootsFinset N (1 : ℂ), F η := by
  have : NeZero N := ⟨hN_pos.ne'⟩
  refine Finset.prod_nbij (fun m ↦ μ ^ m)
    (fun m _ ↦ (Polynomial.mem_nthRootsFinset hN_pos 1).mpr
      (by rw [← pow_mul, mul_comm m N, pow_mul, hμ.pow_eq_one, one_pow]))
    (fun m₁ hm₁ m₂ hm₂ hm ↦
      hμ.pow_inj (Finset.mem_range.mp hm₁) (Finset.mem_range.mp hm₂) hm)
    (fun η hη ↦ ?_) (fun _ _ ↦ rfl)
  have hη1 : η ^ N = 1 := (Polynomial.mem_nthRootsFinset hN_pos 1).mp hη
  obtain ⟨m, hm, hm_eq⟩ := hμ.eq_pow_of_pow_eq_one hη1
  exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr hm), hm_eq⟩

/-- Power representation (compression): for `π ∈ affineDerangements n`,
`\sigma = sigmaParam n \pi.right`, and
`r \equiv -\pi.\mathrm{left}.\mathrm{toAdd}.\mathrm{val} \pmod \sigma`,
the Wang--Sun factor product of `π` at `\zeta = \exp(2\pi i / n)` equals `(psiBlock n σ r) ^ σ`. -/
theorem prod_wangSun_factor_eq_psiBlock_pow {n : ℕ} [NeZero n]
    {π : TauCeti.AffineGroup (ZMod n)} (hπ : π ∈ affineDerangements n)
    {σ : ℕ} (hσ : σ = sigmaParam n π.right) {r : ℤ}
    (hr : r ≡ -(π.left.toAdd.val : ℤ) [ZMOD σ]) :
    (∏ x : ZMod n,
        (1 + (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (x - (π • x : ZMod n)).val) /
        (1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (x - (π • x : ZMod n)).val)) =
      (psiBlock n σ r) ^ σ := by
  let u : ZMod n := π.left.toAdd
  let v : (ZMod n)ˣ := π.right
  let a : ZMod n := (1 : ZMod n) - v
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  let N : ℕ := n / σ
  have hζ_prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have hσ_pos : 0 < σ := hσ ▸ sigmaParam_pos v
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hσ_dvd : σ ∣ n := hσ ▸ sigmaParam_dvd n v
  have hσN : σ * N = n := Nat.mul_div_cancel' hσ_dvd
  have hN_pos : 0 < N := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at hσN
    exact NeZero.ne n hσN.symm
  have hnot_dvd : ¬ σ ∣ u.val := by
    rw [hσ]
    exact (mem_affineDerangements_iff_not_dvd π).mp hπ
  have hdiff_eq : ∀ x : ZMod n, x - (π • x : ZMod n) = a * x - u := by
    intro x
    rw [TauCeti.AffineGroup.smul_def]
    change x - (u + (v : ZMod n) * x) = ((1 : ZMod n) - v) * x - u
    ring
  have hgroup : (∏ x : ZMod n,
      (1 + ζ ^ (x - (π • x : ZMod n)).val) / (1 - ζ ^ (x - (π • x : ZMod n)).val)) =
      (∏ m ∈ Finset.range N,
        (1 + ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val)) /
        (1 - ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val))) ^ σ := by
    let F : ZMod n → ℂ := fun y ↦ (1 + ζ ^ (y - u).val) / (1 - ζ ^ (y - u).val)
    have hrewrite : (∏ x : ZMod n,
        (1 + ζ ^ (x - (π • x : ZMod n)).val) / (1 - ζ ^ (x - (π • x : ZMod n)).val)) =
        ∏ x : ZMod n, F (a * x) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      dsimp [F]
      rw [hdiff_eq x]
    have hσ_gcd : Nat.gcd a.val n = σ := by
      rw [hσ, sigmaParam_def]
    rw [hrewrite, prod_mul_left_eq_prod_range_pow a F, hσ_gcd]
  let μ : ℂ := ζ ^ σ
  let w : ℂ := ζ ^ u.val
  have hw_ne : w ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hμ_prim : IsPrimitiveRoot μ N := hζ_prim.pow_of_dvd hσ_ne hσ_dvd
  have hwN_ne_one : w ^ N ≠ 1 := by
    intro hwN
    have hwN' : ζ ^ (u.val * N) = 1 := by
      dsimp [w] at hwN
      rwa [← pow_mul] at hwN
    have hdvd_n : n ∣ u.val * N := (hζ_prim.pow_eq_one_iff_dvd _).mp hwN'
    have hdvd_σN : σ * N ∣ u.val * N := dvd_trans (dvd_of_eq hσN) hdvd_n
    exact hnot_dvd (Nat.dvd_of_mul_dvd_mul_right hN_pos hdvd_σN)
  have hwN_sub_ne : w ^ N - 1 ≠ 0 := sub_ne_zero.mpr hwN_ne_one
  have hprod_sub : (∏ m ∈ Finset.range N, (w - μ ^ m)) = w ^ N - 1 := by
    have hnth : (∏ m ∈ Finset.range N, (w - μ ^ m)) =
        ∏ η ∈ Polynomial.nthRootsFinset N (1 : ℂ), (w - η * 1) := by
      rw [prod_range_eq_prod_nthRootsFinset hN_pos hμ_prim (fun η ↦ w - η)]
      refine Finset.prod_congr rfl fun η _ ↦ ?_
      rw [mul_one]
    rw [hnth, ← hμ_prim.pow_sub_pow_eq_prod_sub_mul w 1 hN_pos, one_pow]
  have hfactor_ne : ∀ m ∈ Finset.range N, w - μ ^ m ≠ 0 := by
    have hprod_ne : (∏ m ∈ Finset.range N, (w - μ ^ m)) ≠ 0 := by
      rw [hprod_sub]
      exact hwN_sub_ne
    exact Finset.prod_ne_zero_iff.mp hprod_ne
  have hratio : (∏ m ∈ Finset.range N,
      (1 + ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val)) /
      (1 - ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val))) =
      (∏ m ∈ Finset.range N, (w + μ ^ m)) / (∏ m ∈ Finset.range N, (w - μ ^ m)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [exp_zmod_sub_val u m]
    change (1 + μ ^ m / w) / (1 - μ ^ m / w) = (w + μ ^ m) / (w - μ ^ m)
    have hne1 : w - μ ^ m ≠ 0 := hfactor_ne m hm
    field_simp [hw_ne, hne1]
  have hinner : (∏ m ∈ Finset.range N,
      (1 + ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val)) /
      (1 - ζ ^ ((((σ * m : ℕ) : ZMod n) - u).val))) = psiBlock n σ r := by
    rw [hratio, hprod_sub]
    by_cases hN_even : Even N
    · rw [psiBlock_of_even r hN_even]
      have hprod_add : (∏ m ∈ Finset.range N, (w + μ ^ m)) = w ^ N - 1 := by
        have hmul : (∏ m ∈ Finset.range N, (w + μ ^ m)) =
            (∏ _m ∈ Finset.range N, (-1 : ℂ)) * (∏ m ∈ Finset.range N, (-w - μ ^ m)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun m _ ↦ ?_
          ring
        rw [hmul, Finset.prod_const, Finset.card_range, hN_even.neg_one_pow, one_mul,
          show (∏ m ∈ Finset.range N, (-w - μ ^ m)) =
            ∏ η ∈ Polynomial.nthRootsFinset N (1 : ℂ), (-w - η * 1) by
              rw [prod_range_eq_prod_nthRootsFinset hN_pos hμ_prim (fun η ↦ -w - η)]
              refine Finset.prod_congr rfl fun η _ ↦ ?_
              rw [mul_one],
          ← hμ_prim.pow_sub_pow_eq_prod_sub_mul (-w) 1 hN_pos, one_pow,
          hN_even.neg_pow]
      rw [hprod_add, div_self hwN_sub_ne]
    · rw [psiBlock_of_not_even r hN_even]
      have hN_odd : Odd N := Nat.not_even_iff_odd.mp hN_even
      have hprod_add : (∏ m ∈ Finset.range N, (w + μ ^ m)) = w ^ N + 1 := by
        have hnth : (∏ m ∈ Finset.range N, (w + μ ^ m)) =
            ∏ η ∈ Polynomial.nthRootsFinset N (1 : ℂ), (w + η * 1) := by
          rw [prod_range_eq_prod_nthRootsFinset hN_pos hμ_prim (fun η ↦ w + η)]
          refine Finset.prod_congr rfl fun η _ ↦ ?_
          rw [mul_one]
        rw [hnth, ← hμ_prim.pow_add_pow_eq_prod_add_mul w 1 hN_odd, one_pow]
      rw [hprod_add]
      have hdvd_r : (σ : ℤ) ∣ r - -(u.val : ℤ) := hr.symm.dvd
      obtain ⟨k, hk⟩ := hdvd_r
      have hu_eq : (u.val : ℤ) = -r + (σ : ℤ) * k := by linarith
      let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) / σ))
      have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
      have hwN_eq : w ^ N = z⁻¹ := by
        dsimp [w, ζ, z]
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg]
        have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        have hσ_neC : (σ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hσ_ne
        have hn_eqC : (n : ℂ) = (σ : ℂ) * (N : ℂ) := by exact_mod_cast hσN.symm
        have hu_eqC : (u.val : ℂ) = -(r : ℂ) + (σ : ℂ) * (k : ℂ) := by exact_mod_cast hu_eq
        have hexp_eq : (N : ℂ) * ((u.val : ℂ) * (2 * Real.pi * Complex.I / (n : ℂ))) =
            -(2 * Real.pi * Complex.I * ((r : ℂ) / (σ : ℂ))) +
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hn_eqC, hu_eqC]
          field_simp [hN_neC, hσ_neC]
        rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hz_sub_ne : 1 - z ≠ 0 := by
        intro hz1
        have hz_eq1 : z = 1 := (sub_eq_zero.mp hz1).symm
        rw [hwN_eq, hz_eq1, inv_one, sub_self] at hwN_sub_ne
        exact hwN_sub_ne rfl
      rw [hwN_eq]
      have hcot_eq : Complex.I * (Real.cot (Real.pi * r / σ) : ℂ) = (1 + z) / (1 - z) := by
        rw [Complex.ofReal_cot]
        have harg : ((Real.pi * r / σ : ℝ) : ℂ) = (Real.pi : ℂ) * ((r : ℂ) / σ) := by
          push_cast
          ring
        rw [harg, Complex.cot_pi_eq_exp_ratio]
        change Complex.I * ((z + 1) / (Complex.I * (1 - z))) = (1 + z) / (1 - z)
        field_simp [Complex.I_ne_zero, hz_sub_ne]
        ring
      rw [hcot_eq]
      field_simp [hz_ne, hz_sub_ne]
  rw [hgroup, hinner]

end Papers.arxiv_2610_02806
