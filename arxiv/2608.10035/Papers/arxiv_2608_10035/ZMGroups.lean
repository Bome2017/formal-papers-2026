module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Two new functions
   related to the sum of element orders of a finite group", arXiv:2608.10035,
   https://arxiv.org/abs/2608.10035, DOI: https://doi.org/10.1142/s0219498828500314. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10035.Defs
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Ring

/-!
# ZM-Groups and Their Subgroup Lattice

Construction and structural theory of finite ZM-groups
$\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1, b^{-1} a b = a^r \rangle$
for Marius Tărnăuceanu, *"Two new functions related to the sum of element orders of a finite
group"* (`arXiv:2608.10035`, 2026), built on the canonical `SplitMetacyclicGroup` carrier under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_10035.ZMGroup`: the group $\mathrm{ZM}(m, n, r)$ realized as
  `SplitMetacyclicGroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)`, with generators
  `ZMGroup.genA`, `ZMGroup.genB`, normal subgroup `ZMGroup.baseH`, normal form `ZMGroup.alpha`,
  and multiplicative order `ZMGroup.d`.
* `Papers.arxiv_2608_10035.ZMGroup.isZGroup`: $\mathrm{ZM}(m, n, r)$ has all Sylow subgroups
  cyclic whenever $\gcd(m, n) = 1$.
* `Papers.arxiv_2608_10035.ZMGroup.center_eq_zpowers_genB_pow_d`:
  $Z(\mathrm{ZM}(m, n, r)) = \langle b^d \rangle$ when $\gcd(m, r - 1) = 1$.
* `Papers.arxiv_2608_10035.ZMGroup.subgroupParamSet`,
  `Papers.arxiv_2608_10035.ZMGroup.paramSubgroup`, and
  `Papers.arxiv_2608_10035.ZMGroup.subgroupLatticeEquiv`: the bijection between the
  parameter set $L$ and the subgroup lattice of $\mathrm{ZM}(m, n, r)$, together with the coset
  union formula, subgroup cardinality, conjugacy classification, and cyclicity criterion.

## Source correspondence

* `paper.tex` Section 1, ZM-group presentation and subgroup
  lattice properties (lines 102–127).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10035

open scoped Pointwise

/-! ### 1. Construction of `ZMGroup` and Generator Relations -/

/-- If $r^n \equiv 1 \pmod m$ with $n > 0$, then $\gcd(r, m) = 1$. -/
theorem zmCoprime_r {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : r.Coprime m := by
  have hpow_cop : (r ^ n).Coprime m := by
    rw [Nat.Coprime]
    have hg1 : Nat.gcd (r ^ n) m ∣ r ^ n := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (r ^ n) m ∣ m := Nat.gcd_dvd_right _ _
    have hmod : r ^ n % m = 1 % m := hpow
    have hrem : Nat.gcd (r ^ n) m ∣ 1 % m := by
      rw [← hmod]
      exact (Nat.dvd_mod_iff hg2).mpr hg1
    by_cases hm1 : m = 1
    · subst hm1
      exact Nat.gcd_one_right _
    · have h1mod : 1 % m = 1 := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hrem
      exact Nat.dvd_one.mp hrem
  exact (Nat.coprime_pow_left_iff hn r m).mp hpow_cop

/-- The unit $r \bmod m \in (\mathbb{Z}/m\mathbb{Z})^\times$ arising from
$r^n \equiv 1 \pmod m$ with $n > 0$. -/
def zmUnit {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime r (zmCoprime_r hn hpow)

/-- Definitional unfolding for `zmUnit`. -/
theorem zmUnit_def {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    zmUnit hn hpow = ZMod.unitOfCoprime r (zmCoprime_r hn hpow) := by rfl

/-- Value of `zmUnit` in `ZMod m`. -/
@[simp, grind =]
theorem zmUnit_val {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    ((zmUnit hn hpow : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) := by
  rw [zmUnit_def]
  exact ZMod.coe_unitOfCoprime r (zmCoprime_r hn hpow)

/-- The $n$-th power of `zmUnit` equals $1$. -/
@[simp]
theorem zmUnit_pow {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    (zmUnit hn hpow) ^ n = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, zmUnit_val, Units.val_one, ← Nat.cast_pow]
  simpa using (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hpow

/-- The $n$-th power of `(zmUnit hn hpow)⁻¹` equals $1$. -/
theorem zmUnit_inv_pow {m n r : ℕ} (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    (zmUnit hn hpow)⁻¹ ^ n = 1 := by
  rw [inv_pow, zmUnit_pow hn hpow, inv_one]

/-- The group $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1, b^{-1} a b = a^r \rangle$,
realized on the canonical `SplitMetacyclicGroup` carrier with action parameter $u = r^{-1}$. -/
abbrev ZMGroup (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : Type :=
  SplitMetacyclicGroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

namespace ZMGroup

section Basic

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- The generator $a$ of $\mathrm{ZM}(m, n, r)$ of order $m$. -/
def genA : ZMGroup m n r hn hpow :=
  SplitMetacyclicGroup.a m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- Definitional unfolding for `ZMGroup.genA`. -/
theorem genA_def :
    (genA : ZMGroup m n r hn hpow) =
      SplitMetacyclicGroup.a m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow) := by rfl

/-- The generator $b$ of $\mathrm{ZM}(m, n, r)$ of order $n$. -/
def genB : ZMGroup m n r hn hpow :=
  SplitMetacyclicGroup.s m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- Definitional unfolding for `ZMGroup.genB`. -/
theorem genB_def :
    (genB : ZMGroup m n r hn hpow) =
      SplitMetacyclicGroup.s m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow) := by rfl

/-- The canonical normal cyclic subgroup $H = \langle a \rangle \unlhd \mathrm{ZM}(m, n, r)$. -/
def baseH : Subgroup (ZMGroup m n r hn hpow) :=
  SplitMetacyclicGroup.baseSubgroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- Definitional unfolding for `ZMGroup.baseH`. -/
theorem baseH_def :
    (baseH : Subgroup (ZMGroup m n r hn hpow)) =
      SplitMetacyclicGroup.baseSubgroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow) := by rfl

/-- `ZMGroup.baseH` is normal in `ZMGroup m n r hn hpow`. -/
instance instNormalBaseH : (baseH : Subgroup (ZMGroup m n r hn hpow)).Normal :=
  SplitMetacyclicGroup.normal_baseSubgroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- `ZMGroup.baseH` is cyclic. -/
instance instIsCyclicBaseH : IsCyclic (baseH : Subgroup (ZMGroup m n r hn hpow)) :=
  SplitMetacyclicGroup.isCyclic_baseSubgroup m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- The normal-form element $\alpha(x, y) = b^x a^y \in \mathrm{ZM}(m, n, r)$. -/
def alpha (x y : ℕ) : ZMGroup m n r hn hpow :=
  genB ^ x * genA ^ y

/-- Definitional unfolding for `ZMGroup.alpha`. -/
theorem alpha_def (x y : ℕ) :
    (alpha x y : ZMGroup m n r hn hpow) = genB ^ x * genA ^ y := by rfl

/-- Evaluation of `alpha 0 y`. -/
@[simp, grind =]
theorem alpha_zero_left (y : ℕ) : (alpha 0 y : ZMGroup m n r hn hpow) = genA ^ y := by
  rw [alpha_def, pow_zero, one_mul]

/-- Evaluation of `alpha x 0`. -/
@[simp, grind =]
theorem alpha_zero_right (x : ℕ) : (alpha x 0 : ZMGroup m n r hn hpow) = genB ^ x := by
  rw [alpha_def, pow_zero, mul_one]

/-- The multiplicative order $d = \mathrm{ord}_m(r)$ of $r$ modulo $m$. -/
noncomputable def d (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) : ℕ :=
  orderOf (zmUnit hn hpow)

/-- Definitional unfolding for `ZMGroup.d`. -/
theorem d_def (m n r : ℕ) (hn : 0 < n) (hpow : r ^ n ≡ 1 [MOD m]) :
    d m n r hn hpow = orderOf (zmUnit hn hpow) := by rfl

/-- The multiplicative order $d$ of $r \bmod m$ divides $n$. -/
theorem d_dvd_n : d m n r hn hpow ∣ n :=
  orderOf_dvd_of_pow_eq_one (zmUnit_pow hn hpow)

/-- The multiplicative order $d$ is positive. -/
theorem d_pos : 0 < d m n r hn hpow :=
  Nat.pos_of_dvd_of_pos d_dvd_n hn

/-- The cardinality of $\mathrm{ZM}(m, n, r)$ is $mn$. -/
theorem nat_card : Nat.card (ZMGroup m n r hn hpow) = m * n :=
  SplitMetacyclicGroup.nat_card m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- $\mathrm{ZM}(m, n, r)$ is finite when $m > 0$. -/
theorem finite (hm : 0 < m) : Finite (ZMGroup m n r hn hpow) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine Finite.of_injective
    (fun g : ZMGroup m n r hn hpow ↦ (g.left, g.right)) fun g₁ g₂ h ↦ ?_
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem genA_pow_eq_inl (k : ℕ) :
    (genA : ZMGroup m n r hn hpow) ^ k =
      SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod m)) := by
  rw [genA_def, SplitMetacyclicGroup.a_def, ← map_pow]
  congr 1
  simp [← ofAdd_nsmul]

private theorem genA_zpow_eq_inl (k : ℤ) :
    (genA : ZMGroup m n r hn hpow) ^ k =
      SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod m)) := by
  rw [genA_def, SplitMetacyclicGroup.a_def, ← map_zpow]
  congr 1
  simp [← ofAdd_zsmul]

private theorem genB_pow_eq_inr (k : ℕ) :
    (genB : ZMGroup m n r hn hpow) ^ k =
      SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod n)) := by
  rw [genB_def, SplitMetacyclicGroup.s_def, ← map_pow]
  congr 1
  simp [← ofAdd_nsmul]

/-- The defining relation $a^m = 1$. -/
@[simp]
theorem genA_pow_m : (genA : ZMGroup m n r hn hpow) ^ m = 1 := by
  rw [genA_pow_eq_inl, ZMod.natCast_self, ofAdd_zero, map_one]

/-- Characterization of $a^k = 1$ for $k \in \mathbb{N}$. -/
theorem genA_pow_eq_one_iff (k : ℕ) :
    (genA : ZMGroup m n r hn hpow) ^ k = 1 ↔ m ∣ k := by
  rw [genA_pow_eq_inl]
  constructor
  · intro h
    have hl : (Multiplicative.ofAdd (k : ZMod m)) = 1 := by
      simpa using congrArg SemidirectProduct.left h
    have hk : (k : ZMod m) = 0 := by simpa using congrArg Multiplicative.toAdd hl
    exact (ZMod.natCast_eq_zero_iff k m).mp hk
  · intro h
    rw [(ZMod.natCast_eq_zero_iff k m).mpr h, ofAdd_zero, map_one]

/-- Characterization of $a^k = 1$ for $k \in \mathbb{Z}$. -/
theorem genA_zpow_eq_one_iff (k : ℤ) :
    (genA : ZMGroup m n r hn hpow) ^ k = 1 ↔ (m : ℤ) ∣ k := by
  rw [genA_zpow_eq_inl]
  constructor
  · intro h
    have hl : (Multiplicative.ofAdd (k : ZMod m)) = 1 := by
      simpa using congrArg SemidirectProduct.left h
    have hk : (k : ZMod m) = 0 := by simpa using congrArg Multiplicative.toAdd hl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k m).mp hk
  · intro h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd k m).mpr h, ofAdd_zero, map_one]

/-- The generator $a$ has order $m$ when $m > 0$. -/
theorem orderOf_genA (hm : 0 < m) : orderOf (genA : ZMGroup m n r hn hpow) = m := by
  refine (orderOf_eq_iff hm).mpr ⟨genA_pow_m, fun k hkm hk0 ↦ ?_⟩
  rw [ne_eq, genA_pow_eq_one_iff]
  exact Nat.not_dvd_of_pos_of_lt hk0 hkm

/-- The defining relation $b^n = 1$. -/
@[simp]
theorem genB_pow_n : (genB : ZMGroup m n r hn hpow) ^ n = 1 := by
  rw [genB_pow_eq_inr, ZMod.natCast_self, ofAdd_zero, map_one]

/-- Characterization of $b^k = 1$ for $k \in \mathbb{N}$. -/
theorem genB_pow_eq_one_iff (k : ℕ) :
    (genB : ZMGroup m n r hn hpow) ^ k = 1 ↔ n ∣ k := by
  rw [genB_pow_eq_inr]
  constructor
  · intro h
    have hr : (Multiplicative.ofAdd (k : ZMod n)) = 1 := by
      simpa using congrArg SemidirectProduct.right h
    have hk : (k : ZMod n) = 0 := by simpa using congrArg Multiplicative.toAdd hr
    exact (ZMod.natCast_eq_zero_iff k n).mp hk
  · intro h
    rw [(ZMod.natCast_eq_zero_iff k n).mpr h, ofAdd_zero, map_one]

/-- The generator $b$ has order $n$. -/
theorem orderOf_genB : orderOf (genB : ZMGroup m n r hn hpow) = n := by
  refine (orderOf_eq_iff hn).mpr ⟨genB_pow_n, fun k hkn hk0 ↦ ?_⟩
  rw [ne_eq, genB_pow_eq_one_iff]
  exact Nat.not_dvd_of_pos_of_lt hk0 hkn

/-- The defining conjugation relation $b^{-1} a b = a^r$. -/
theorem conj_genB_inv_genA :
    (genB : ZMGroup m n r hn hpow)⁻¹ * genA * genB = genA ^ r := by
  have h := SplitMetacyclicGroup.conj_s_inl m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)
    (r : ZMod m)
  have hmul : (((zmUnit hn hpow)⁻¹ : (ZMod m)ˣ) : ZMod m) * (r : ZMod m) = 1 := by
    rw [← zmUnit_val hn hpow, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [hmul, ← genB_def, ← SplitMetacyclicGroup.a_def, ← genA_def, ← genA_pow_eq_inl] at h
  calc genB⁻¹ * genA * genB = genB⁻¹ * (genB * genA ^ r * genB⁻¹) * genB := by rw [h]
    _ = genA ^ r := by group

/-- The commutation relation $a b = b a^r$. -/
theorem genA_mul_genB :
    (genA : ZMGroup m n r hn hpow) * genB = genB * genA ^ r := by
  calc genA * genB = genB * (genB⁻¹ * genA * genB) := by group
    _ = genB * genA ^ r := by rw [conj_genB_inv_genA]

private theorem genA_pow_mul_genB (y : ℕ) :
    (genA : ZMGroup m n r hn hpow) ^ y * genB = genB * genA ^ (y * r) := by
  have h : (genB : ZMGroup m n r hn hpow)⁻¹ * genA ^ y * genB = genA ^ (y * r) := by
    calc genB⁻¹ * genA ^ y * genB = (genB⁻¹ * genA * genB) ^ y := by
          simpa [inv_inv] using
            (conj_pow (a := (genB : ZMGroup m n r hn hpow)⁻¹) (b := genA) (i := y)).symm
      _ = (genA ^ r) ^ y := by rw [conj_genB_inv_genA]
      _ = genA ^ (y * r) := by rw [← pow_mul, mul_comm]
  calc genA ^ y * genB = genB * (genB⁻¹ * genA ^ y * genB) := by group
    _ = genB * genA ^ (y * r) := by rw [h]

/-- Power commutation relation $a^y b^x = b^x a^{y r^x}$ for $x, y \in \mathbb{N}$. -/
theorem genA_pow_mul_genB_pow (x y : ℕ) :
    (genA : ZMGroup m n r hn hpow) ^ y * genB ^ x = genB ^ x * genA ^ (y * r ^ x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    calc genA ^ y * genB ^ (x + 1) = (genA ^ y * genB ^ x) * genB := by rw [pow_succ, mul_assoc]
      _ = genB ^ x * (genA ^ (y * r ^ x) * genB) := by rw [ih, mul_assoc]
      _ = genB ^ x * (genB * genA ^ (y * r ^ x * r)) := by rw [genA_pow_mul_genB]
      _ = genB ^ (x + 1) * genA ^ (y * r ^ (x + 1)) := by
        rw [← mul_assoc, ← pow_succ, mul_assoc, ← pow_succ]

private theorem genA_zpow_mul_genB (y : ℤ) :
    (genA : ZMGroup m n r hn hpow) ^ y * genB = genB * genA ^ (y * (r : ℤ)) := by
  have h : (genB : ZMGroup m n r hn hpow)⁻¹ * genA ^ y * genB = genA ^ (y * (r : ℤ)) := by
    calc genB⁻¹ * genA ^ y * genB = (genB⁻¹ * genA * genB) ^ y := by
          simpa [inv_inv] using
            (conj_zpow (a := (genB : ZMGroup m n r hn hpow)⁻¹) (b := genA) (i := y)).symm
      _ = (genA ^ (r : ℤ)) ^ y := by rw [conj_genB_inv_genA, zpow_natCast]
      _ = genA ^ (y * (r : ℤ)) := by rw [← zpow_mul, mul_comm]
  calc genA ^ y * genB = genB * (genB⁻¹ * genA ^ y * genB) := by group
    _ = genB * genA ^ (y * (r : ℤ)) := by rw [h]

private theorem genA_zpow_mul_genB_pow (x : ℕ) (y : ℤ) :
    (genA : ZMGroup m n r hn hpow) ^ y * genB ^ x = genB ^ x * genA ^ (y * (r : ℤ) ^ x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    calc genA ^ y * genB ^ (x + 1) = (genA ^ y * genB ^ x) * genB := by rw [pow_succ, mul_assoc]
      _ = genB ^ x * (genA ^ (y * (r : ℤ) ^ x) * genB) := by rw [ih, mul_assoc]
      _ = genB ^ x * (genB * genA ^ (y * (r : ℤ) ^ x * (r : ℤ))) := by rw [genA_zpow_mul_genB]
      _ = genB ^ (x + 1) * genA ^ (y * (r : ℤ) ^ (x + 1)) := by
        rw [← mul_assoc, ← pow_succ, mul_assoc, ← pow_succ]

/-- Multiplication law for the normal form $\alpha(x, y) = b^x a^y$. -/
theorem alpha_mul (x₁ y₁ x₂ y₂ : ℕ) :
    (alpha x₁ y₁ : ZMGroup m n r hn hpow) * alpha x₂ y₂ =
      alpha (x₁ + x₂) (y₁ * r ^ x₂ + y₂) := by
  rw [alpha_def, alpha_def, alpha_def]
  calc genB ^ x₁ * genA ^ y₁ * (genB ^ x₂ * genA ^ y₂)
      = genB ^ x₁ * (genA ^ y₁ * genB ^ x₂) * genA ^ y₂ := by group
    _ = genB ^ x₁ * (genB ^ x₂ * genA ^ (y₁ * r ^ x₂)) * genA ^ y₂ := by
      rw [genA_pow_mul_genB_pow]
    _ = genB ^ (x₁ + x₂) * genA ^ (y₁ * r ^ x₂ + y₂) := by
      rw [← mul_assoc, ← pow_add, mul_assoc, ← pow_add]

/-- Power formula for the normal form $\alpha(x, y)^k$. -/
theorem alpha_pow (x y k : ℕ) :
    (alpha x y : ZMGroup m n r hn hpow) ^ k =
      alpha (k * x) (y * ∑ j ∈ Finset.range k, r ^ (j * x)) := by
  induction k with
  | zero => simp [alpha_def]
  | succ k ih =>
    rw [pow_succ, ih, alpha_mul]
    congr 1
    · ring
    · rw [Finset.sum_range_succ', mul_add, zero_mul, pow_zero, mul_one, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← pow_add, add_mul, one_mul]

/-- Conjugation of $b^x$ by $\alpha(u, v)$:
$\alpha(u, v)^{-1} b^x \alpha(u, v) = b^x a^{v(1 - r^x)}$. -/
theorem conj_alpha_genB_pow (u v x : ℕ) :
    (alpha u v : ZMGroup m n r hn hpow)⁻¹ * genB ^ x * alpha u v =
      genB ^ x * genA ^ ((v : ℤ) * (1 - (r : ℤ) ^ x)) := by
  rw [alpha_def, mul_inv_rev]
  have hcomm : (genB : ZMGroup m n r hn hpow) ^ u * genB ^ x = genB ^ x * genB ^ u := by
    rw [← pow_add, ← pow_add, add_comm]
  calc (genA ^ v)⁻¹ * (genB ^ u)⁻¹ * genB ^ x * (genB ^ u * genA ^ v)
      = genA ^ (-(v : ℤ)) * ((genB ^ u)⁻¹ * (genB ^ x * genB ^ u)) * genA ^ (v : ℤ) := by
        rw [zpow_neg, zpow_natCast]; group
    _ = genA ^ (-(v : ℤ)) * genB ^ x * genA ^ (v : ℤ) := by
        rw [← hcomm, inv_mul_cancel_left]
    _ = genB ^ x * genA ^ (-(v : ℤ) * (r : ℤ) ^ x) * genA ^ (v : ℤ) := by
        rw [genA_zpow_mul_genB_pow]
    _ = genB ^ x * genA ^ ((v : ℤ) * (1 - (r : ℤ) ^ x)) := by
        rw [mul_assoc, ← zpow_add]
        congr 2
        ring

private theorem alpha_right (x y : ℕ) :
    (alpha x y : ZMGroup m n r hn hpow).right = Multiplicative.ofAdd (x : ZMod n) := by
  rw [alpha_def, SemidirectProduct.mul_right, genB_pow_eq_inr, genA_pow_eq_inl,
    SemidirectProduct.right_inr, SemidirectProduct.right_inl, mul_one]

/-- Uniqueness of normal-form coordinates on $0 \le x < n$, $0 \le y < m$. -/
theorem alpha_eq_iff {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < n) (hy₁ : y₁ < m) (hx₂ : x₂ < n) (hy₂ : y₂ < m) :
    (alpha x₁ y₁ : ZMGroup m n r hn hpow) = alpha x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    have hright : (x₁ : ZMod n) = (x₂ : ZMod n) := by
      have hr := congrArg SemidirectProduct.right h
      rw [alpha_right, alpha_right] at hr
      exact Multiplicative.ofAdd.injective hr
    have hx : x₁ = x₂ := by
      have hmod := (ZMod.natCast_eq_natCast_iff x₁ x₂ n).mp hright
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hmod
    subst hx
    have hA : (genA : ZMGroup m n r hn hpow) ^ y₁ = genA ^ y₂ := by
      simpa [alpha_def] using h
    have hleft : (y₁ : ZMod m) = (y₂ : ZMod m) := by
      rw [genA_pow_eq_inl, genA_pow_eq_inl] at hA
      exact Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hA)
    have hy : y₁ = y₂ := by
      have hmod := (ZMod.natCast_eq_natCast_iff y₁ y₂ m).mp hleft
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hy₁, Nat.mod_eq_of_lt hy₂] at hmod
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every element of $\mathrm{ZM}(m, n, r)$ has a unique normal form $b^x a^y$ with
$0 \le x < n$ and $0 \le y < m$. -/
theorem existsUnique_alpha (hm : 0 < m) (g : ZMGroup m n r hn hpow) :
    ∃! p : Fin n × Fin m, g = alpha p.1 p.2 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let x : Fin n := ⟨(Multiplicative.toAdd g.right).val, ZMod.val_lt _⟩
  let h : ZMGroup m n r hn hpow := (genB ^ (x : ℕ))⁻¹ * g
  have hh_right : h.right = 1 := by
    simp only [h, SemidirectProduct.mul_right, SemidirectProduct.inv_right, genB_pow_eq_inr,
      SemidirectProduct.right_inr, x, ZMod.natCast_zmod_val, ofAdd_toAdd, inv_mul_cancel]
  let y : Fin m := ⟨(Multiplicative.toAdd h.left).val, ZMod.val_lt _⟩
  have hh_eq : h = genA ^ (y : ℕ) := by
    ext
    · simp only [genA_pow_eq_inl, SemidirectProduct.left_inl, y, ZMod.natCast_zmod_val,
        ofAdd_toAdd]
    · simp only [hh_right, genA_pow_eq_inl, SemidirectProduct.right_inl]
  refine ⟨(x, y), ?_, ?_⟩
  · dsimp only
    rw [alpha_def, ← hh_eq]
    simp [h]
  · intro p hp
    have heq : (alpha p.1 p.2 : ZMGroup m n r hn hpow) = alpha x y := by
      rw [← hp, alpha_def, ← hh_eq]
      simp [h]
    obtain ⟨hx, hy⟩ := (alpha_eq_iff p.1.2 p.2.2 x.2 y.2).mp heq
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)

/-- The base subgroup $H$ equals $\langle a \rangle$. -/
theorem baseH_eq_zpowers_genA :
    (baseH : Subgroup (ZMGroup m n r hn hpow)) = Subgroup.zpowers genA := by
  ext g
  rw [baseH_def, SplitMetacyclicGroup.baseSubgroup_eq_range_inl, genA_def,
    SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨Multiplicative.toAdd x, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd (1 * i), rfl⟩

/-- An element $\alpha(x, y)$ lies in $H = \langle a \rangle$ if and only if $n \mid x$. -/
theorem mem_baseH_alpha_iff (x y : ℕ) :
    (alpha x y : ZMGroup m n r hn hpow) ∈ baseH ↔ n ∣ x := by
  rw [baseH_def, SplitMetacyclicGroup.mem_baseSubgroup_iff, alpha_right]
  constructor
  · intro h
    exact (ZMod.natCast_eq_zero_iff x n).mp (by simpa using congrArg Multiplicative.toAdd h)
  · intro h
    rw [(ZMod.natCast_eq_zero_iff x n).mpr h, ofAdd_zero]

/-- Isomorphism $H \cong C_m$ (as `Multiplicative (ZMod m)`). -/
def baseH_mulEquiv :
    (baseH : Subgroup (ZMGroup m n r hn hpow)) ≃* Multiplicative (ZMod m) :=
  SplitMetacyclicGroup.baseSubgroupMulEquiv m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- Isomorphism $\mathrm{ZM}(m, n, r)/H \cong C_n$ (as `Multiplicative (ZMod n)`). -/
def quotient_baseH_mulEquiv :
    ZMGroup m n r hn hpow ⧸ (baseH : Subgroup (ZMGroup m n r hn hpow)) ≃*
      Multiplicative (ZMod n) :=
  SplitMetacyclicGroup.quotientBaseMulEquiv m n (zmUnit hn hpow)⁻¹ (zmUnit_inv_pow hn hpow)

/-- The cardinality of $H$ is $m$. -/
@[simp]
theorem natCard_baseH : Nat.card (baseH : Subgroup (ZMGroup m n r hn hpow)) = m := by
  rw [Nat.card_congr baseH_mulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-! ### 2. `IsZGroup` and Center -/

/-- Whenever $m > 0$ and $\gcd(m, n) = 1$, $\mathrm{ZM}(m, n, r)$ is a Z-group (all Sylow
subgroups are cyclic). -/
theorem isZGroup (hm : 0 < m) (hcop : m.Coprime n) : IsZGroup (ZMGroup m n r hn hpow) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hle : (SemidirectProduct.rightHom :
        ZMGroup m n r hn hpow →* Multiplicative (ZMod n)).ker ≤
      (SemidirectProduct.inl : Multiplicative (ZMod m) →* ZMGroup m n r hn hpow).range := by
    rw [← SplitMetacyclicGroup.baseSubgroup_def, SplitMetacyclicGroup.baseSubgroup_eq_range_inl]
  have hcop' : (Nat.card (Multiplicative (ZMod m))).Coprime
      (Nat.card (Multiplicative (ZMod n))) := by
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using hcop
  exact isZGroup_of_coprime hle hcop'

/-- The center of $\mathrm{ZM}(m, n, r)$ equals $\langle b^d \rangle$ when $m > 0$, $r \ge 1$,
and $\gcd(m, r - 1) = 1$. -/
theorem center_eq_zpowers_genB_pow_d (hm : 0 < m) (hr : 1 ≤ r) (hcop_mr : m.Coprime (r - 1)) :
    Subgroup.center (ZMGroup m n r hn hpow) =
      Subgroup.zpowers ((genB : ZMGroup m n r hn hpow) ^ d m n r hn hpow) := by
  have hcomm_genA : ∀ x : ℕ,
      (genB : ZMGroup m n r hn hpow) ^ x * genA = genA * genB ^ x ↔
        d m n r hn hpow ∣ x := fun x ↦ by
    have h1 : (genA : ZMGroup m n r hn hpow) * genB ^ x = genB ^ x * genA ^ (r ^ x) := by
      simpa [pow_one, one_mul] using genA_pow_mul_genB_pow (hn := hn) (hpow := hpow) x 1
    rw [h1, mul_left_cancel_iff]
    constructor
    · intro heq
      have hcast : ((r ^ x : ℕ) : ZMod m) = (1 : ZMod m) := by
        rw [genA_pow_eq_inl, genA_def, SplitMetacyclicGroup.a_def] at heq
        simpa using (Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective heq)).symm
      have hunit : (zmUnit hn hpow) ^ x = 1 := by
        ext
        simpa [← Nat.cast_pow] using hcast
      exact orderOf_dvd_of_pow_eq_one hunit
    · intro hdvd
      have hunit : (zmUnit hn hpow) ^ x = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hcast : ((r ^ x : ℕ) : ZMod m) = (1 : ZMod m) := by
        simpa [← Nat.cast_pow] using congrArg Units.val hunit
      rw [genA_pow_eq_inl, genA_def, SplitMetacyclicGroup.a_def, hcast]
  have hbd_center : (genB : ZMGroup m n r hn hpow) ^ d m n r hn hpow ∈
      Subgroup.center (ZMGroup m n r hn hpow) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨⟨x, y⟩, rfl, -⟩ := existsUnique_alpha (hn := hn) (hpow := hpow) hm g
    rw [alpha_def]
    have hA : (genB : ZMGroup m n r hn hpow) ^ d m n r hn hpow * genA =
        genA * genB ^ d m n r hn hpow := (hcomm_genA _).mpr dvd_rfl
    have hAy : genA ^ (y : ℕ) * (genB : ZMGroup m n r hn hpow) ^ d m n r hn hpow =
        genB ^ d m n r hn hpow * genA ^ (y : ℕ) := (Commute.pow_left hA.symm y).eq
    have hBx : genB ^ (x : ℕ) * (genB : ZMGroup m n r hn hpow) ^ d m n r hn hpow =
        genB ^ d m n r hn hpow * genB ^ (x : ℕ) := by rw [← pow_add, ← pow_add, add_comm]
    calc genB ^ (x : ℕ) * genA ^ (y : ℕ) * genB ^ d m n r hn hpow
        = genB ^ (x : ℕ) * (genA ^ (y : ℕ) * genB ^ d m n r hn hpow) := by rw [mul_assoc]
      _ = genB ^ (x : ℕ) * (genB ^ d m n r hn hpow * genA ^ (y : ℕ)) := by rw [hAy]
      _ = (genB ^ (x : ℕ) * genB ^ d m n r hn hpow) * genA ^ (y : ℕ) := by rw [← mul_assoc]
      _ = genB ^ d m n r hn hpow * (genB ^ (x : ℕ) * genA ^ (y : ℕ)) := by rw [hBx, mul_assoc]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hbd_center)
  intro g hg
  obtain ⟨⟨x, y⟩, rfl, -⟩ := existsUnique_alpha (hn := hn) (hpow := hpow) hm g
  have hcg := Subgroup.mem_center_iff.mp hg
  have hA : (genB : ZMGroup m n r hn hpow) ^ (x : ℕ) * genA = genA * genB ^ (x : ℕ) := by
    have h1 := hcg genA
    rw [alpha_def] at h1
    have hAy : genA * (genA : ZMGroup m n r hn hpow) ^ (y : ℕ) = genA ^ (y : ℕ) * genA := by
      rw [← pow_succ', ← pow_succ]
    have h2 : (genB : ZMGroup m n r hn hpow) ^ (x : ℕ) * genA * genA ^ (y : ℕ) =
        genA * genB ^ (x : ℕ) * genA ^ (y : ℕ) := by
      calc genB ^ (x : ℕ) * genA * genA ^ (y : ℕ)
          = genB ^ (x : ℕ) * (genA ^ (y : ℕ) * genA) := by rw [mul_assoc, hAy]
        _ = genA * (genB ^ (x : ℕ) * genA ^ (y : ℕ)) := by rw [← mul_assoc, ← h1]
        _ = genA * genB ^ (x : ℕ) * genA ^ (y : ℕ) := by rw [← mul_assoc]
    exact mul_right_cancel h2
  have hdx : d m n r hn hpow ∣ (x : ℕ) := (hcomm_genA x).mp hA
  have hB : (genA : ZMGroup m n r hn hpow) ^ (y : ℕ) * genB = genB * genA ^ (y : ℕ) := by
    have h1 := hcg genB
    rw [alpha_def] at h1
    have hBx : genB * (genB : ZMGroup m n r hn hpow) ^ (x : ℕ) = genB ^ (x : ℕ) * genB := by
      rw [← pow_succ', ← pow_succ]
    have h2 : (genB : ZMGroup m n r hn hpow) ^ (x : ℕ) * (genA ^ (y : ℕ) * genB) =
        genB ^ (x : ℕ) * (genB * genA ^ (y : ℕ)) := by
      calc genB ^ (x : ℕ) * (genA ^ (y : ℕ) * genB)
          = genB * (genB ^ (x : ℕ) * genA ^ (y : ℕ)) := by rw [← mul_assoc, ← h1]
        _ = genB ^ (x : ℕ) * (genB * genA ^ (y : ℕ)) := by rw [← mul_assoc, hBx, mul_assoc]
    exact mul_left_cancel h2
  rw [genA_pow_mul_genB, mul_left_cancel_iff] at hB
  have hmy : m ∣ (y : ℕ) := by
    have hpow_one : (genA : ZMGroup m n r hn hpow) ^ ((y : ℕ) * (r - 1)) = 1 := by
      have hr1 : (y : ℕ) * r = (y : ℕ) * (r - 1) + y := by
        have := Nat.sub_add_cancel hr
        calc (y : ℕ) * r = (y : ℕ) * (r - 1 + 1) := by rw [this]
          _ = (y : ℕ) * (r - 1) + y := by rw [mul_add, mul_one]
      rw [hr1, pow_add] at hB
      exact mul_eq_right.mp hB
    have hdvd : m ∣ (y : ℕ) * (r - 1) := (genA_pow_eq_one_iff _).mp hpow_one
    exact hcop_mr.dvd_of_dvd_mul_right hdvd
  have hy0 : (y : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hmy y.2
  obtain ⟨k, hk⟩ := hdx
  refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), ?_⟩
  rw [alpha_def, hy0, pow_zero, mul_one, hk, pow_mul, zpow_natCast]

end Basic

/-! ### 3. Geometric Sum, Subgroup Lattice Bijection, Conjugacy, and Cyclicity -/

/-- The geometric sum $\sum_{j = 0}^{n / n_1 - 1} r^{j n_1}$ equal to
$\frac{r^n - 1}{r^{n_1} - 1}$ when $n_1 \mid n$ and $r \ge 2$. -/
def zmGeomSum (r n n₁ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n / n₁), r ^ (j * n₁)

/-- Definitional unfolding for `zmGeomSum`. -/
theorem zmGeomSum_def (r n n₁ : ℕ) :
    zmGeomSum r n n₁ = ∑ j ∈ Finset.range (n / n₁), r ^ (j * n₁) := by rfl

/-- Algebraic identity $(r^{n_1} - 1) \cdot \mathrm{zmGeomSum}(r, n, n_1) = r^n - 1$ for
$r \ge 1$ and $n_1 \mid n$. -/
theorem zmGeomSum_mul_sub {r n n₁ : ℕ} (hr : 1 ≤ r) (hdvd : n₁ ∣ n) :
    (r ^ n₁ - 1) * zmGeomSum r n n₁ = r ^ n - 1 := by
  have hr1 : 1 ≤ r ^ n₁ := Nat.one_le_pow n₁ r hr
  have hrn : 1 ≤ r ^ n := Nat.one_le_pow n r hr
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_sub hrn, Nat.cast_one, Nat.cast_pow, Nat.cast_pow,
    zmGeomSum_def, Nat.cast_sum]
  have hsum : (∑ j ∈ Finset.range (n / n₁), ((r ^ (j * n₁) : ℕ) : ℤ)) =
      ∑ j ∈ Finset.range (n / n₁), ((r : ℤ) ^ n₁) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_pow, ← pow_mul, mul_comm]
  rw [hsum, mul_comm, geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hdvd]

/-- Exact quotient formula $\mathrm{zmGeomSum}(r, n, n_1) = (r^n - 1) / (r^{n_1} - 1)$ for
$r \ge 2$, $n_1 > 0$, and $n_1 \mid n$. -/
theorem zmGeomSum_eq_div {r n n₁ : ℕ} (hr : 2 ≤ r) (hn₁ : 0 < n₁) (hdvd : n₁ ∣ n) :
    zmGeomSum r n n₁ = (r ^ n - 1) / (r ^ n₁ - 1) := by
  have hgt : 1 < r ^ n₁ := one_lt_pow₀ (by omega) hn₁.ne'
  have hpos : 0 < r ^ n₁ - 1 := Nat.sub_pos_of_lt hgt
  rw [← zmGeomSum_mul_sub (by omega : 1 ≤ r) hdvd, Nat.mul_div_cancel_left _ hpos]

/-- The parameter set
$L = \{(m_1, n_1, s) \in \mathbb{N}^3 \mid m_1 \mid m, n_1 \mid n, s < m_1,
m_1 \mid s \cdot \mathrm{zmGeomSum}(r, n, n_1)\}$
indexing all subgroups of $\mathrm{ZM}(m, n, r)$. -/
def subgroupParamSet (m n r : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧ t.1 ∣ t.2.2 * zmGeomSum r n t.2.1}

/-- Definitional unfolding for `subgroupParamSet`. -/
theorem subgroupParamSet_def (m n r : ℕ) :
    subgroupParamSet m n r =
      {t | t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧ t.1 ∣ t.2.2 * zmGeomSum r n t.2.1} := by rfl

/-- Membership characterization for `subgroupParamSet`. -/
@[simp, grind =]
theorem mem_subgroupParamSet_iff {m n r : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ subgroupParamSet m n r ↔
      t.1 ∣ m ∧ t.2.1 ∣ n ∧ t.2.2 < t.1 ∧ t.1 ∣ t.2.2 * zmGeomSum r n t.2.1 := by rfl

section SubgroupLattice

variable {m n r : ℕ} {hn : 0 < n} {hpow : r ^ n ≡ 1 [MOD m]}

/-- The parameterized subgroup $H_{(m_1, n_1, s)} = \langle a^{m_1}, \alpha(n_1, s) \rangle$
of $\mathrm{ZM}(m, n, r)$. -/
def paramSubgroup (m₁ n₁ s : ℕ) : Subgroup (ZMGroup m n r hn hpow) :=
  Subgroup.closure {genA ^ m₁, alpha n₁ s}

/-- Definitional unfolding for `paramSubgroup`. -/
theorem paramSubgroup_def (m₁ n₁ s : ℕ) :
    (paramSubgroup m₁ n₁ s : Subgroup (ZMGroup m n r hn hpow)) =
      Subgroup.closure {genA ^ m₁, alpha n₁ s} := by rfl

/-- The $(n / n_1)$-th power of $\alpha(n_1, s)$ lies in $H$ and equals
$a^{s \cdot \mathrm{zmGeomSum}(r, n, n_1)}$. -/
theorem alpha_pow_div {n₁ : ℕ} (hdvd : n₁ ∣ n) (s : ℕ) :
    (alpha n₁ s : ZMGroup m n r hn hpow) ^ (n / n₁) = genA ^ (s * zmGeomSum r n n₁) := by
  rw [alpha_pow, Nat.div_mul_cancel hdvd, alpha_def, genB_pow_n, one_mul, zmGeomSum_def]

private theorem orderOf_genA_pow (hm : 0 < m) {m₁ : ℕ} (hm₁ : m₁ ∣ m) :
    orderOf ((genA : ZMGroup m n r hn hpow) ^ m₁) = m / m₁ := by
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ hm
  rw [orderOf_pow' _ hm₁_pos.ne', orderOf_genA hm, Nat.gcd_eq_right hm₁]

private theorem orderOf_genB_pow {n₁ : ℕ} (hn₁ : n₁ ∣ n) :
    orderOf ((genB : ZMGroup m n r hn hpow) ^ n₁) = n / n₁ := by
  have hn₁_pos : 0 < n₁ := Nat.pos_of_dvd_of_pos hn₁ hn
  rw [orderOf_pow' _ hn₁_pos.ne', orderOf_genB, Nat.gcd_eq_right hn₁]

private theorem zpowers_genA_pow_normal (m₁ : ℕ) :
    (Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ m₁)).Normal := by
  constructor
  intro x hx g
  have hconjB_inv : ∀ a' : ZMGroup m n r hn hpow,
      a' ∈ Subgroup.zpowers (genA ^ m₁) →
        genB⁻¹ * a' * genB ∈ Subgroup.zpowers (genA ^ m₁) := by
    intro a' ha'
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha'
    refine Subgroup.mem_zpowers_iff.mpr ⟨j * (r : ℤ), ?_⟩
    have h1 : (genB : ZMGroup m n r hn hpow)⁻¹ * (genA ^ m₁) ^ j * genB =
        (genB⁻¹ * genA ^ m₁ * genB) ^ j := by
      simpa [inv_inv] using
        (conj_zpow (a := (genB : ZMGroup m n r hn hpow)⁻¹) (b := genA ^ m₁) (i := j)).symm
    have h2 : (genB : ZMGroup m n r hn hpow)⁻¹ * genA ^ m₁ * genB = (genA ^ m₁) ^ r := by
      have h3 : (genB : ZMGroup m n r hn hpow)⁻¹ * genA ^ m₁ * genB =
          (genB⁻¹ * genA * genB) ^ m₁ := by
        simpa [inv_inv] using
          (conj_pow (a := (genB : ZMGroup m n r hn hpow)⁻¹) (b := genA) (i := m₁)).symm
      rw [h3, conj_genB_inv_genA, ← pow_mul, mul_comm r m₁, pow_mul]
    calc (genA ^ m₁) ^ (j * (r : ℤ))
        = (genA ^ m₁) ^ ((r : ℤ) * j) := by rw [mul_comm]
      _ = ((genA ^ m₁) ^ r) ^ j := by rw [zpow_mul, zpow_natCast]
      _ = (genB⁻¹ * genA ^ m₁ * genB) ^ j := by rw [h2]
      _ = genB⁻¹ * (genA ^ m₁) ^ j * genB := h1.symm
  have hconjB_inv_pow : ∀ t : ℕ, ∀ b' ∈ Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ m₁),
      (genB⁻¹) ^ t * b' * ((genB⁻¹) ^ t)⁻¹ ∈ Subgroup.zpowers (genA ^ m₁) := by
    intro t
    induction t with
    | zero => intro b' hb'; simpa using hb'
    | succ t iht =>
      intro b' hb'
      have hstep : (genB⁻¹) ^ (t + 1) * b' * ((genB⁻¹) ^ (t + 1))⁻¹ =
          genB⁻¹ * ((genB⁻¹) ^ t * b' * ((genB⁻¹) ^ t)⁻¹) * genB := by
        rw [pow_succ', mul_inv_rev, inv_inv]
        group
      rw [hstep]
      exact hconjB_inv _ (iht b' hb')
  have hconjB : ∀ a' : ZMGroup m n r hn hpow,
      a' ∈ Subgroup.zpowers (genA ^ m₁) →
        genB * a' * genB⁻¹ ∈ Subgroup.zpowers (genA ^ m₁) := by
    intro a' ha'
    have hBn : (genB : ZMGroup m n r hn hpow) = (genB⁻¹) ^ (n - 1) := by
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ', Nat.sub_add_cancel hn, genB_pow_n]
    rw [hBn]
    exact hconjB_inv_pow (n - 1) a' ha'
  have hconjB_pow : ∀ t : ℕ, ∀ a' ∈ Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ m₁),
      genB ^ t * a' * (genB ^ t)⁻¹ ∈ Subgroup.zpowers (genA ^ m₁) := by
    intro t
    induction t with
    | zero => intro a' ha'; simpa using ha'
    | succ t iht =>
      intro a' ha'
      have hstep : (genB : ZMGroup m n r hn hpow) ^ (t + 1) * a' * (genB ^ (t + 1))⁻¹ =
          genB * (genB ^ t * a' * (genB ^ t)⁻¹) * genB⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        group
      rw [hstep]
      exact hconjB _ (iht a' ha')
  have : NeZero n := ⟨hn.ne'⟩
  let u : ℕ := (Multiplicative.toAdd g.right).val
  have hg_eq : g = SemidirectProduct.inl g.left * genB ^ u := by
    rw [genB_pow_eq_inr]
    dsimp only [u]
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
    ext <;> simp
  have hlinl_mem : (SemidirectProduct.inl g.left : ZMGroup m n r hn hpow) ∈
      Subgroup.zpowers genA := by
    rw [← baseH_eq_zpowers_genA, baseH_def, SplitMetacyclicGroup.mem_baseSubgroup_iff,
      SemidirectProduct.right_inl]
  obtain ⟨j₁, hj₁⟩ := Subgroup.mem_zpowers_iff.mp hlinl_mem
  have hconj_step : g * x * g⁻¹ =
      genA ^ j₁ * (genB ^ u * x * (genB ^ u)⁻¹) * (genA ^ j₁)⁻¹ := by
    rw [hg_eq, ← hj₁]
    group
  rw [hconj_step]
  have hx' : genB ^ u * x * (genB ^ u)⁻¹ ∈
        Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ m₁) :=
    hconjB_pow u x hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx'
  refine Subgroup.mem_zpowers_iff.mpr ⟨k, ?_⟩
  rw [← hk, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  ring

private theorem mem_zpowers_genA_pow_iff_dvd {m₁ : ℕ} (hm₁ : m₁ ∣ m) (k : ℕ) :
    (genA : ZMGroup m n r hn hpow) ^ k ∈ Subgroup.zpowers (genA ^ m₁) ↔ m₁ ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_natCast, ← zpow_mul] at hj
    have h1 : (genA : ZMGroup m n r hn hpow) ^ ((k : ℤ) - (m₁ : ℤ) * j) = 1 := by
      rw [zpow_sub, zpow_natCast, hj, mul_inv_cancel]
    have hmdvd : (m : ℤ) ∣ (k : ℤ) - (m₁ : ℤ) * j := (genA_zpow_eq_one_iff _).mp h1
    have hm₁dvd : (m₁ : ℤ) ∣ (k : ℤ) - (m₁ : ℤ) * j :=
      dvd_trans (Int.ofNat_dvd.mpr hm₁) hmdvd
    have hk : (m₁ : ℤ) ∣ (k : ℤ) := (dvd_sub_left (dvd_mul_right (m₁ : ℤ) j)).mp hm₁dvd
    exact Int.ofNat_dvd.mp hk
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    exact Subgroup.mem_zpowers_iff.mpr ⟨(q : ℤ), zpow_natCast _ q⟩

private theorem mem_zpowers_genA_pow_zpow_iff_dvd {m₁ : ℕ} (hm₁ : m₁ ∣ m) (k : ℤ) :
    (genA : ZMGroup m n r hn hpow) ^ k ∈ Subgroup.zpowers (genA ^ m₁) ↔ (m₁ : ℤ) ∣ k := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h
    rw [← zpow_natCast, ← zpow_mul] at hj
    have h1 : (genA : ZMGroup m n r hn hpow) ^ (k - (m₁ : ℤ) * j) = 1 := by
      rw [zpow_sub, hj, mul_inv_cancel]
    have hmdvd : (m : ℤ) ∣ k - (m₁ : ℤ) * j := (genA_zpow_eq_one_iff _).mp h1
    have hm₁dvd : (m₁ : ℤ) ∣ k - (m₁ : ℤ) * j :=
      dvd_trans (Int.ofNat_dvd.mpr hm₁) hmdvd
    exact (dvd_sub_left (dvd_mul_right (m₁ : ℤ) j)).mp hm₁dvd
  · rintro ⟨q, rfl⟩
    rw [zpow_mul, zpow_natCast]
    exact Subgroup.mem_zpowers_iff.mpr ⟨q, rfl⟩

private theorem mem_paramSubgroup_iff_exists_range {t : ℕ × ℕ × ℕ}
    (ht : t ∈ subgroupParamSet m n r) (g : ZMGroup m n r hn hpow) :
    g ∈ paramSubgroup t.1 t.2.1 t.2.2 ↔
      ∃ k ∈ Finset.range (n / t.2.1),
        ∃ h ∈ Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ t.1),
          g = alpha t.2.1 t.2.2 ^ k * h := by
  rcases ht with ⟨hm₁, hn₁, _, hL⟩
  let A₁ : Subgroup (ZMGroup m n r hn hpow) := Subgroup.zpowers (genA ^ t.1)
  have hnorm : A₁.Normal := zpowers_genA_pow_normal t.1
  have hpow_mem : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (n / t.2.1) ∈ A₁ := by
    rw [alpha_pow_div hn₁]
    exact (mem_zpowers_genA_pow_iff_dvd hm₁ _).mpr hL
  have hq_pos : 0 < n / t.2.1 := Nat.div_pos (Nat.le_of_dvd hn hn₁) (Nat.pos_of_dvd_of_pos hn₁ hn)
  constructor
  · intro hg
    have hsup : paramSubgroup t.1 t.2.1 t.2.2 = Subgroup.zpowers (alpha t.2.1 t.2.2) ⊔ A₁ := by
      rw [paramSubgroup_def, show ({genA ^ t.1, alpha t.2.1 t.2.2} : Set _) =
        {alpha t.2.1 t.2.2} ∪ {genA ^ t.1} by ext; simp [or_comm],
        Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]
    rw [hsup, ← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hg
    obtain ⟨x, hx, h, hh, rfl⟩ := hg
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    let q : ℕ := n / t.2.1
    let rem : ℤ := z % (q : ℤ)
    let quo : ℤ := z / (q : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hq_pos.ne')
    have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hq_pos)
    let k : ℕ := rem.toNat
    have hk_lt : k < q := by omega
    have hz : z = (k : ℤ) + (q : ℤ) * quo := by
      have hdiv := Int.emod_add_mul_ediv z (q : ℤ)
      have hk_cast : (k : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      linarith
    have hpow_z : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ ((q : ℤ) * quo) ∈ A₁ := by
      rw [zpow_mul, zpow_natCast]
      exact A₁.zpow_mem hpow_mem quo
    refine ⟨k, Finset.mem_range.mpr hk_lt,
      (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ ((q : ℤ) * quo) * h,
      A₁.mul_mem hpow_z hh, ?_⟩
    rw [hz, zpow_add, zpow_natCast, mul_assoc]
  · rintro ⟨k, _, h, hh, rfl⟩
    have hA_le : A₁ ≤ paramSubgroup t.1 t.2.1 t.2.2 :=
      Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have ha_mem : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ∈ paramSubgroup t.1 t.2.1 t.2.2 :=
      Subgroup.subset_closure (by simp)
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ ha_mem k) (hA_le hh)

/-- Coset union description of $H_{(m_1, n_1, s)}$ (paper Section 1):
$H_{(m_1, n_1, s)} = \bigcup_{k = 1}^{n / n_1} \alpha(n_1, s)^k \langle a^{m_1} \rangle$. -/
theorem paramSubgroup_eq_biUnion {t : ℕ × ℕ × ℕ} (ht : t ∈ subgroupParamSet m n r) :
    ((paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) :
        Set (ZMGroup m n r hn hpow)) =
      ⋃ k ∈ Finset.Icc 1 (n / t.2.1),
        (fun h ↦ (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ k * h) ''
          (Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ t.1) :
            Set (ZMGroup m n r hn hpow)) := by
  rcases ht with ⟨hm₁, hn₁, hs, hL⟩
  have hpow_mem : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (n / t.2.1) ∈
      Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ t.1) := by
    rw [alpha_pow_div hn₁]
    exact (mem_zpowers_genA_pow_iff_dvd hm₁ _).mpr hL
  have hq_pos : 0 < n / t.2.1 := Nat.div_pos (Nat.le_of_dvd hn hn₁) (Nat.pos_of_dvd_of_pos hn₁ hn)
  ext g
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image, Finset.mem_Icc]
  rw [mem_paramSubgroup_iff_exists_range ⟨hm₁, hn₁, hs, hL⟩]
  constructor
  · rintro ⟨k, hk, h, hh, rfl⟩
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨n / t.2.1, ⟨hq_pos, le_rfl⟩,
        ((alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (n / t.2.1))⁻¹ * h,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hpow_mem) hh, ?_⟩
      simp
    · exact ⟨k, ⟨Nat.pos_of_ne_zero hk0, hk.le⟩, h, hh, rfl⟩
  · rintro ⟨k, ⟨hk1, hkle⟩, h, hh, rfl⟩
    by_cases hkeq : k = n / t.2.1
    · subst hkeq
      exact ⟨0, Finset.mem_range.mpr hq_pos,
        (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (n / t.2.1) * h,
        Subgroup.mul_mem _ hpow_mem hh, by simp⟩
    · exact ⟨k, Finset.mem_range.mpr (lt_of_le_of_ne hkle hkeq), h, hh, rfl⟩

/-- Intersection of $H_{(m_1, n_1, s)}$ with $H = \langle a \rangle$ equals
$\langle a^{m_1} \rangle$. -/
theorem paramSubgroup_inf_baseH {t : ℕ × ℕ × ℕ} (ht : t ∈ subgroupParamSet m n r) :
    (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) ⊓ baseH =
      Subgroup.zpowers (genA ^ t.1) := by
  have hn₁ : t.2.1 ∣ n := ht.2.1
  have hn₁_pos : 0 < t.2.1 := Nat.pos_of_dvd_of_pos hn₁ hn
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro g ⟨hgP, hgH⟩
    obtain ⟨k, hk, h, hh, rfl⟩ := (mem_paramSubgroup_iff_exists_range ht g).mp hgP
    have hhH : h ∈ (baseH : Subgroup (ZMGroup m n r hn hpow)) := by
      rw [baseH_eq_zpowers_genA]
      exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers genA) t.1) hh
    have halpH : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ k ∈ baseH := by
      have := Subgroup.mul_mem baseH hgH (Subgroup.inv_mem baseH hhH)
      simpa using this
    rw [alpha_pow, mem_baseH_alpha_iff] at halpH
    have hdiv : (n / t.2.1) ∣ k := by
      have hmul : (n / t.2.1) * t.2.1 ∣ k * t.2.1 := by rwa [Nat.div_mul_cancel hn₁]
      exact (Nat.mul_dvd_mul_iff_right hn₁_pos).mp hmul
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt hdiv (Finset.mem_range.mp hk)
    simpa [hk0] using hh
  · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  · rw [baseH_eq_zpowers_genA]
    exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers genA) t.1)

/-- Order of $H_{(m_1, n_1, s)}$ factored as $(m / m_1) \cdot (n / n_1)$. -/
theorem natCard_paramSubgroup_eq_mul (hm : 0 < m) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ subgroupParamSet m n r) :
    Nat.card (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) =
      (m / t.1) * (n / t.2.1) := by
  have hm₁ : t.1 ∣ m := ht.1
  have hn₁ : t.2.1 ∣ n := ht.2.1
  have hn₁_pos : 0 < t.2.1 := Nat.pos_of_dvd_of_pos hn₁ hn
  let A₁ : Subgroup (ZMGroup m n r hn hpow) := Subgroup.zpowers (genA ^ t.1)
  let f : Fin (n / t.2.1) × A₁ → paramSubgroup t.1 t.2.1 t.2.2 := fun p ↦
    ⟨(alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (p.1 : ℕ) * p.2.1,
      (mem_paramSubgroup_iff_exists_range ht _).mpr
        ⟨p.1, Finset.mem_range.mpr p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ heq
      have hval : (alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (k₁ : ℕ) * h₁.1 =
          alpha t.2.1 t.2.2 ^ (k₂ : ℕ) * h₂.1 := congrArg Subtype.val heq
      have hA_le_H : A₁ ≤ baseH := by
        rw [baseH_eq_zpowers_genA]
        exact Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers genA) t.1)
      have hdiff : ((alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (k₁ : ℕ))⁻¹ *
          alpha t.2.1 t.2.2 ^ (k₂ : ℕ) ∈ baseH := by
        have : ((alpha t.2.1 t.2.2 : ZMGroup m n r hn hpow) ^ (k₁ : ℕ))⁻¹ *
            alpha t.2.1 t.2.2 ^ (k₂ : ℕ) = h₁.1 * h₂.1⁻¹ := by
          calc _ = ((alpha t.2.1 t.2.2) ^ (k₁ : ℕ))⁻¹ *
                (alpha t.2.1 t.2.2 ^ (k₂ : ℕ) * h₂.1) * h₂.1⁻¹ := by group
            _ = ((alpha t.2.1 t.2.2) ^ (k₁ : ℕ))⁻¹ *
                (alpha t.2.1 t.2.2 ^ (k₁ : ℕ) * h₁.1) * h₂.1⁻¹ := by rw [← hval]
            _ = _ := by group
        rw [this]
        exact Subgroup.mul_mem baseH (hA_le_H h₁.2) (Subgroup.inv_mem baseH (hA_le_H h₂.2))
      have hk_eq : k₁ = k₂ := by
        have hright : ((k₁ : ℕ) * t.2.1 : ZMod n) = ((k₂ : ℕ) * t.2.1 : ZMod n) := by
          rw [baseH_def, SplitMetacyclicGroup.mem_baseSubgroup_iff, SemidirectProduct.mul_right,
            SemidirectProduct.inv_right, alpha_pow, alpha_pow, alpha_right, alpha_right] at hdiff
          have := mul_eq_one_iff_inv_eq.mp (by simpa using hdiff)
          exact Multiplicative.ofAdd.injective (by simpa using this)
        have hmod : (k₁ : ℕ) * t.2.1 ≡ (k₂ : ℕ) * t.2.1 [MOD n] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [Nat.cast_mul, Nat.cast_mul]; exact hright)
        have hlt1 : (k₁ : ℕ) * t.2.1 < n := by
          calc (k₁ : ℕ) * t.2.1 < (n / t.2.1) * t.2.1 := Nat.mul_lt_mul_of_pos_right k₁.2 hn₁_pos
            _ = n := Nat.div_mul_cancel hn₁
        have hlt2 : (k₂ : ℕ) * t.2.1 < n := by
          calc (k₂ : ℕ) * t.2.1 < (n / t.2.1) * t.2.1 := Nat.mul_lt_mul_of_pos_right k₂.2 hn₁_pos
            _ = n := Nat.div_mul_cancel hn₁
        rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hn₁_pos hmod)
      subst hk_eq
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hval))
    · rintro ⟨g, hg⟩
      obtain ⟨k, hk, h, hh, rfl⟩ := (mem_paramSubgroup_iff_exists_range ht g).mp hg
      exact ⟨(⟨k, Finset.mem_range.mp hk⟩, ⟨h, hh⟩), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_fin,
    Nat.card_zpowers, orderOf_genA_pow hm hm₁, mul_comm]

/-- Order of $H_{(m_1, n_1, s)}$: $|H_{(m_1, n_1, s)}| = \frac{mn}{m_1 n_1}$ (paper Section 1). -/
theorem natCard_paramSubgroup (hm : 0 < m) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ subgroupParamSet m n r) :
    Nat.card (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) =
      (m * n) / (t.1 * t.2.1) := by
  rw [natCard_paramSubgroup_eq_mul hm ht]
  have hm₁ : t.1 ∣ m := ht.1
  have hn₁ : t.2.1 ∣ n := ht.2.1
  have hpos : 0 < t.1 * t.2.1 :=
    Nat.mul_pos (Nat.pos_of_dvd_of_pos hm₁ hm) (Nat.pos_of_dvd_of_pos hn₁ hn)
  symm
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  calc m * n = (m / t.1 * t.1) * (n / t.2.1 * t.2.1) := by
        rw [Nat.div_mul_cancel hm₁, Nat.div_mul_cancel hn₁]
    _ = (m / t.1) * (n / t.2.1) * (t.1 * t.2.1) := by ring

private theorem subgroup_eq_zpowers_of_le_zpowers {G : Type*} [Group G] [Finite G]
    {a : G} {S : Subgroup G} (hS : S ≤ Subgroup.zpowers a) :
    ∃ k : ℕ, k ∣ orderOf a ∧ S = Subgroup.zpowers (a ^ k) := by
  let o := orderOf a
  have ho : 0 < o := orderOf_pos a
  have hdiv : Nat.card S ∣ o := by
    dsimp only [o]
    rw [← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le hS
  let k := o / Nat.card S
  have hk_dvd : k ∣ o := Nat.div_dvd_of_dvd hdiv
  have hS_le : S ≤ Subgroup.zpowers (a ^ k) := by
    intro x hx
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hS hx)
    have hpow1 : (a ^ z) ^ (Nat.card S) = 1 := by
      have : Fintype S := Fintype.ofFinite S
      have h1 : (⟨a ^ z, hx⟩ : S) ^ (Nat.card S) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using congrArg Subtype.val h1
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one] at hpow1
    have ho_eq : (o : ℤ) = (k : ℤ) * (Nat.card S : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hdiv).symm
    change (o : ℤ) ∣ z * (Nat.card S : ℤ) at hpow1
    rw [ho_eq] at hpow1
    have hk_z : (k : ℤ) ∣ z := by
      have hcard_pos : (0 : ℤ) < (Nat.card S : ℤ) := Nat.cast_pos.mpr Nat.card_pos
      exact (Int.mul_dvd_mul_iff_right hcard_pos.ne').mp hpow1
    obtain ⟨q, hq⟩ := hk_z
    refine Subgroup.mem_zpowers_iff.mpr ⟨q, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, ← hq]
  have hcard_eq : Nat.card (Subgroup.zpowers (a ^ k)) = Nat.card S := by
    rw [Nat.card_zpowers, orderOf_pow, Nat.gcd_eq_right hk_dvd]
    exact Nat.div_div_self hdiv ho.ne'
  refine ⟨k, hk_dvd, ?_⟩
  exact Subgroup.eq_of_le_of_card_ge hS_le (by rw [hcard_eq])

private theorem paramSubgroup_map_rightHom {t : ℕ × ℕ × ℕ} (_ht : t ∈ subgroupParamSet m n r) :
    (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)).map
        SemidirectProduct.rightHom =
      Subgroup.zpowers (Multiplicative.ofAdd (t.2.1 : ZMod n)) := by
  rw [paramSubgroup_def, MonoidHom.map_closure]
  have himg : (SemidirectProduct.rightHom : ZMGroup m n r hn hpow →* Multiplicative (ZMod n)) ''
      {genA ^ t.1, alpha t.2.1 t.2.2} = {1, Multiplicative.ofAdd (t.2.1 : ZMod n)} := by
    ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; change (genA ^ t.1).right = 1; simp [genA_pow_eq_inl]
      · right; exact alpha_right t.2.1 t.2.2
    · rintro (rfl | rfl)
      · exact ⟨genA ^ t.1, Or.inl rfl, by change (genA ^ t.1).right = 1; simp [genA_pow_eq_inl]⟩
      · exact ⟨alpha t.2.1 t.2.2, Or.inr rfl, alpha_right t.2.1 t.2.2⟩
  rw [himg]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
  rw [Subgroup.closure_le]
  intro y hy
  rcases hy with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

/-- Bijection between the parameter set $L$ and the subgroup lattice of $\mathrm{ZM}(m, n, r)$
sending $(m_1, n_1, s) \mapsto H_{(m_1, n_1, s)}$ (paper Section 1). -/
noncomputable def subgroupLatticeEquiv (hm : 0 < m) :
    subgroupParamSet m n r ≃ Subgroup (ZMGroup m n r hn hpow) := by
  have : Finite (ZMGroup m n r hn hpow) := finite hm
  refine Equiv.ofBijective (fun t ↦ paramSubgroup t.1.1 t.1.2.1 t.1.2.2) ⟨?_, ?_⟩
  · rintro ⟨⟨m₁, n₁, s₁⟩, ht₁⟩ ⟨⟨m₂, n₂, s₂⟩, ht₂⟩ heq
    dsimp only at heq
    have hinf : Subgroup.zpowers ((genA : ZMGroup m n r hn hpow) ^ m₁) =
        Subgroup.zpowers (genA ^ m₂) := by
      have h1 := paramSubgroup_inf_baseH (hn := hn) (hpow := hpow) ht₁
      have h2 := paramSubgroup_inf_baseH (hn := hn) (hpow := hpow) ht₂
      dsimp only at h1 h2
      rw [← h1, ← h2, heq]
    have hm_card : m / m₁ = m / m₂ := by
      have := congrArg (fun K : Subgroup (ZMGroup m n r hn hpow) ↦ Nat.card K) hinf
      rwa [Nat.card_zpowers, Nat.card_zpowers, orderOf_genA_pow hm ht₁.1,
        orderOf_genA_pow hm ht₂.1] at this
    have hm_eq : m₁ = m₂ := by
      have hpos : 0 < m / m₁ :=
        Nat.div_pos (Nat.le_of_dvd hm ht₁.1) (Nat.pos_of_dvd_of_pos ht₁.1 hm)
      have h1 : m / m₁ * m₁ = m / m₁ * m₂ := by
        rw [Nat.div_mul_cancel ht₁.1, hm_card, Nat.div_mul_cancel ht₂.1]
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    have hmap : Subgroup.zpowers (Multiplicative.ofAdd (n₁ : ZMod n)) =
        Subgroup.zpowers (Multiplicative.ofAdd (n₂ : ZMod n)) := by
      have h1 := paramSubgroup_map_rightHom (hn := hn) (hpow := hpow) ht₁
      have h2 := paramSubgroup_map_rightHom (hn := hn) (hpow := hpow) ht₂
      dsimp only at h1 h2
      rw [← h1, ← h2, heq]
    have hn_eq : n₁ = n₂ := by
      have : NeZero n := ⟨hn.ne'⟩
      have hord : ∀ k : ℕ, k ∣ n →
          orderOf (Multiplicative.ofAdd (k : ZMod n)) = n / k := fun k hk ↦ by
        have h1 : Multiplicative.ofAdd (k : ZMod n) =
            (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by simp [← ofAdd_nsmul]
        rw [h1, orderOf_pow]
        have ho1 : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
          refine (orderOf_eq_iff hn).mpr ⟨by simp [← ofAdd_nsmul], fun j hjn hj0 ↦ ?_⟩
          simp only [← ofAdd_nsmul]
          intro h
          have hj : (j : ZMod n) = 0 := by simpa using congrArg Multiplicative.toAdd h
          exact Nat.not_dvd_of_pos_of_lt hj0 hjn ((ZMod.natCast_eq_zero_iff j n).mp hj)
        rw [ho1, Nat.gcd_eq_right hk]
      have hn_card : n / n₁ = n / n₂ := by
        have := congrArg (fun K : Subgroup (Multiplicative (ZMod n)) ↦ Nat.card K) hmap
        rwa [Nat.card_zpowers, Nat.card_zpowers, hord n₁ ht₁.2.1, hord n₂ ht₂.2.1] at this
      have hpos : 0 < n / n₁ :=
        Nat.div_pos (Nat.le_of_dvd hn ht₁.2.1) (Nat.pos_of_dvd_of_pos ht₁.2.1 hn)
      have h1 : n / n₁ * n₁ = n / n₁ * n₂ := by
        rw [Nat.div_mul_cancel ht₁.2.1, hn_card, Nat.div_mul_cancel ht₂.2.1]
      exact Nat.eq_of_mul_eq_mul_left hpos h1
    subst hm_eq hn_eq
    have hmem1 : (alpha n₁ s₁ : ZMGroup m n r hn hpow) ∈ paramSubgroup m₁ n₁ s₂ := by
      rw [← heq]
      exact Subgroup.subset_closure (by simp)
    have hmem2 : (alpha n₁ s₂ : ZMGroup m n r hn hpow) ∈ paramSubgroup m₁ n₁ s₂ :=
      Subgroup.subset_closure (by simp)
    have hdiff_mem : (alpha n₁ s₁ : ZMGroup m n r hn hpow)⁻¹ * alpha n₁ s₂ ∈
        Subgroup.zpowers (genA ^ m₁) := by
      have h2 := paramSubgroup_inf_baseH (hn := hn) (hpow := hpow) ht₂
      dsimp only at h2
      rw [← h2]
      refine ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hmem1) hmem2, ?_⟩
      change _ ∈ (baseH : Subgroup (ZMGroup m n r hn hpow))
      rw [baseH_def, SplitMetacyclicGroup.mem_baseSubgroup_iff, SemidirectProduct.mul_right,
        SemidirectProduct.inv_right, alpha_right, alpha_right, inv_mul_cancel]
    have hdiff_eq : (alpha n₁ s₁ : ZMGroup m n r hn hpow)⁻¹ * alpha n₁ s₂ =
        genA ^ ((s₂ : ℤ) - (s₁ : ℤ)) := by
      rw [alpha_def, alpha_def, mul_inv_rev, zpow_sub, zpow_natCast, zpow_natCast]
      group
    rw [hdiff_eq, mem_zpowers_genA_pow_zpow_iff_dvd ht₁.1] at hdiff_mem
    dsimp only at hdiff_mem
    have hs1 : s₁ < m₁ := ht₁.2.2.1
    have hs2 : s₂ < m₁ := ht₂.2.2.1
    have hs_eq : s₁ = s₂ := by
      obtain ⟨q, hq⟩ := hdiff_mem
      have hq0 : q = 0 := by nlinarith
      subst hq0
      omega
    subst hs_eq
    rfl
  · intro K
    have hK_inf : K ⊓ baseH ≤ Subgroup.zpowers (genA : ZMGroup m n r hn hpow) := by
      rw [← baseH_eq_zpowers_genA]
      exact inf_le_right
    obtain ⟨m₁, hm₁_dvd, hm₁_eq⟩ := subgroup_eq_zpowers_of_le_zpowers hK_inf
    rw [orderOf_genA hm] at hm₁_dvd
    have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁_dvd hm
    have : NeZero n := ⟨hn.ne'⟩
    have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
      refine (orderOf_eq_iff hn).mpr ⟨by simp [← ofAdd_nsmul], fun j hjn hj0 ↦ ?_⟩
      simp only [← ofAdd_nsmul]
      intro h
      have hj : (j : ZMod n) = 0 := by simpa using congrArg Multiplicative.toAdd h
      exact Nat.not_dvd_of_pos_of_lt hj0 hjn ((ZMod.natCast_eq_zero_iff j n).mp hj)
    have hK_map_le : K.map SemidirectProduct.rightHom ≤
        Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod n)) := by
      intro y _
      refine Subgroup.mem_zpowers_iff.mpr ⟨((Multiplicative.toAdd y).val : ℤ), ?_⟩
      simp [← ofAdd_zsmul]
    obtain ⟨n₁, hn₁_dvd, hn₁_eq⟩ := subgroup_eq_zpowers_of_le_zpowers hK_map_le
    rw [hord1] at hn₁_dvd
    have hn₁_mem : (Multiplicative.ofAdd (1 : ZMod n)) ^ n₁ ∈ K.map SemidirectProduct.rightHom := by
      rw [hn₁_eq]
      exact Subgroup.mem_zpowers _
    obtain ⟨g, hgK, hgr⟩ := Subgroup.mem_map.mp hn₁_mem
    obtain ⟨⟨x, y⟩, rfl, -⟩ := existsUnique_alpha (hn := hn) (hpow := hpow) hm g
    have hx_eq : (x : ZMod n) = (n₁ : ZMod n) := by
      have hgr' : Multiplicative.ofAdd ((x : ℕ) : ZMod n) = Multiplicative.ofAdd (n₁ : ZMod n) := by
        simpa [alpha_right, ← ofAdd_nsmul] using hgr
      exact Multiplicative.ofAdd.injective hgr'
    have hgenB_eq : (genB : ZMGroup m n r hn hpow) ^ (x : ℕ) = genB ^ n₁ := by
      rw [genB_pow_eq_inr, genB_pow_eq_inr, hx_eq]
    have halp_y : (alpha n₁ (y : ℕ) : ZMGroup m n r hn hpow) ∈ K := by
      rw [alpha_def, ← hgenB_eq, ← alpha_def]
      exact hgK
    let s : ℕ := (y : ℕ) % m₁
    have hs_lt : s < m₁ := Nat.mod_lt _ hm₁_pos
    have hgenA_m₁ : (genA : ZMGroup m n r hn hpow) ^ m₁ ∈ K := by
      have : (genA : ZMGroup m n r hn hpow) ^ m₁ ∈ K ⊓ baseH := by
        rw [hm₁_eq]
        exact Subgroup.mem_zpowers _
      exact this.1
    have halp_s : (alpha n₁ s : ZMGroup m n r hn hpow) ∈ K := by
      let q : ℕ := (y : ℕ) / m₁
      have hy_eq : (y : ℕ) = s + m₁ * q := (Nat.mod_add_div (y : ℕ) m₁).symm
      have hEq : (alpha n₁ s : ZMGroup m n r hn hpow) =
          alpha n₁ (y : ℕ) * ((genA ^ m₁) ^ q)⁻¹ := by
        rw [alpha_def, alpha_def, hy_eq, pow_add, ← pow_mul]
        group
      rw [hEq]
      exact Subgroup.mul_mem K halp_y (Subgroup.inv_mem K (Subgroup.pow_mem K hgenA_m₁ q))
    have hL : m₁ ∣ s * zmGeomSum r n n₁ := by
      have hpowK : (alpha n₁ s : ZMGroup m n r hn hpow) ^ (n / n₁) ∈ K ⊓ baseH := by
        refine ⟨Subgroup.pow_mem K halp_s _, ?_⟩
        rw [alpha_pow_div hn₁_dvd, baseH_eq_zpowers_genA]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers genA) _
      rw [hm₁_eq, alpha_pow_div hn₁_dvd, mem_zpowers_genA_pow_iff_dvd hm₁_dvd] at hpowK
      exact hpowK
    have ht : (m₁, n₁, s) ∈ subgroupParamSet m n r := ⟨hm₁_dvd, hn₁_dvd, hs_lt, hL⟩
    refine ⟨⟨(m₁, n₁, s), ht⟩, ?_⟩
    have hle : (paramSubgroup m₁ n₁ s : Subgroup (ZMGroup m n r hn hpow)) ≤ K := by
      rw [paramSubgroup_def, Subgroup.closure_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact hgenA_m₁
      · exact halp_s
    have hcard_K : Nat.card K = (m / m₁) * (n / n₁) := by
      let φ : K →* Multiplicative (ZMod n) :=
        (SemidirectProduct.rightHom : ZMGroup m n r hn hpow →* _).comp K.subtype
      have hker : Nat.card φ.ker = m / m₁ := by
        have hker_eq : φ.ker = (K ⊓ baseH).subgroupOf K := by
          ext ⟨z, hz⟩
          simp [φ, Subgroup.mem_subgroupOf, baseH_def, SplitMetacyclicGroup.mem_baseSubgroup_iff]
        rw [hker_eq]
        have hinj : Function.Injective (K.subtype) := Subtype.val_injective
        have hmap_eq : ((K ⊓ baseH).subgroupOf K).map K.subtype = K ⊓ baseH :=
          Subgroup.map_subgroupOf_eq_of_le inf_le_left
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype hinj).toEquiv, hmap_eq,
          hm₁_eq, Nat.card_zpowers, orderOf_genA_pow hm hm₁_dvd]
      have hrange : Nat.card φ.range = n / n₁ := by
        have hrange_eq : φ.range = K.map SemidirectProduct.rightHom := by
          ext y
          simp [φ]
        rw [hrange_eq, hn₁_eq, Nat.card_zpowers, orderOf_pow, hord1, Nat.gcd_eq_right hn₁_dvd]
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [h1, h2, hrange, hker, mul_comm]
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [natCard_paramSubgroup_eq_mul hm ht, hcard_K]

/-- Evaluation of `subgroupLatticeEquiv`. -/
@[simp]
theorem subgroupLatticeEquiv_apply (hm : 0 < m) (t : subgroupParamSet m n r) :
    (subgroupLatticeEquiv (hn := hn) (hpow := hpow) hm t :
      Subgroup (ZMGroup m n r hn hpow)) = paramSubgroup t.1.1 t.1.2.1 t.1.2.2 := by rfl

private theorem mulAut_conj_smul_eq_map {G : Type*} [Group G] (g : G) (K : Subgroup G) :
    MulAut.conj g • K = K.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  rfl

/-- Every parameterized subgroup $H_{(m_1, n_1, s)}$ is conjugate to $H_{(m_1, n_1, 0)}$ by a
power of $a$ whenever $m > 0$ and $\gcd(m, n) = 1$. -/
theorem paramSubgroup_isConj_zero (hm : 0 < m) (hcop_mn : m.Coprime n)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ subgroupParamSet m n r) :
    ∃ v : ℕ,
      MulAut.conj ((genA : ZMGroup m n r hn hpow) ^ v) •
          (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) =
        paramSubgroup t.1 t.2.1 0 := by
  have : Finite (ZMGroup m n r hn hpow) := finite hm
  have : NeZero m := ⟨hm.ne'⟩
  rcases t with ⟨m₁, n₁, s⟩
  rcases ht with ⟨hm₁, hn₁, hs, hL⟩
  dsimp only at hm₁ hn₁ hs hL
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ hm
  by_cases hr0 : r = 0
  · subst hr0
    have hm_dvd : m ∣ 1 := by
      have h0 : (0 : ℕ) ^ n = 0 := zero_pow hn.ne'
      rw [h0] at hpow
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hpow.symm)
    have hm1 : m = 1 := Nat.dvd_one.mp hm_dvd
    have hm₁1 : m₁ = 1 := Nat.dvd_one.mp (hm1 ▸ hm₁)
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨0, by simp⟩
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hrn₁ : 1 ≤ r ^ n₁ := Nat.one_le_pow n₁ r hr1
    let g : ℕ := Nat.gcd m₁ (r ^ n₁ - 1)
    have hg_m₁ : g ∣ m₁ := Nat.gcd_dvd_left _ _
    have hg_r : g ∣ r ^ n₁ - 1 := Nat.gcd_dvd_right _ _
    have hr_mod : r ^ n₁ ≡ 1 [MOD g] := by
      have : r ^ n₁ = (r ^ n₁ - 1) + 1 := (Nat.sub_add_cancel hrn₁).symm
      rw [this]
      exact (Nat.modEq_zero_iff_dvd.mpr hg_r).add_right 1
    have hsum_mod : zmGeomSum r n n₁ ≡ n / n₁ [MOD g] := by
      rw [zmGeomSum_def]
      have h1 : ∀ j ∈ Finset.range (n / n₁), r ^ (j * n₁) ≡ 1 [MOD g] := fun j _ ↦ by
        rw [mul_comm, pow_mul]
        simpa using hr_mod.pow j
      have hsum_zmod : ((∑ j ∈ Finset.range (n / n₁), r ^ (j * n₁) : ℕ) : ZMod g) =
          ((n / n₁ : ℕ) : ZMod g) := by
        rw [Nat.cast_sum]
        calc ∑ j ∈ Finset.range (n / n₁), ((r ^ (j * n₁) : ℕ) : ZMod g)
            = ∑ j ∈ Finset.range (n / n₁), (1 : ZMod g) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h1 j hj)
          _ = ((n / n₁ : ℕ) : ZMod g) := by simp
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hsum_zmod
    have hg_s_mul : g ∣ s * (n / n₁) := by
      have hg_s_sum : g ∣ s * zmGeomSum r n n₁ := dvd_trans hg_m₁ hL
      exact (Nat.ModEq.dvd_iff (hsum_mod.mul_left s) dvd_rfl).mp hg_s_sum
    have hg_cop : g.Coprime (n / n₁) :=
      (hcop_mn.coprime_dvd_left (dvd_trans hg_m₁ hm₁)).coprime_dvd_right (Nat.div_dvd_of_dvd hn₁)
    have hg_s : g ∣ s := hg_cop.dvd_of_dvd_mul_right hg_s_mul
    obtain ⟨q, hq⟩ := hg_s
    let aB : ℤ := Nat.gcdA m₁ (r ^ n₁ - 1)
    let bB : ℤ := Nat.gcdB m₁ (r ^ n₁ - 1)
    have hbez : (g : ℤ) = (m₁ : ℤ) * aB + ((r ^ n₁ - 1 : ℕ) : ℤ) * bB :=
      Nat.gcd_eq_gcd_ab m₁ (r ^ n₁ - 1)
    let w : ℤ := bB * (q : ℤ)
    let v : ℕ := ((-w : ZMod m)).val
    have hv_cast : (v : ZMod m) = (-w : ZMod m) := by
      simp [v]
    have hgenA_v : (genA : ZMGroup m n r hn hpow) ^ v = genA ^ (-w) := by
      rw [genA_pow_eq_inl, genA_zpow_eq_inl]
      congr 2
      exact_mod_cast hv_cast
    refine ⟨v, ?_⟩
    have ht0 : (m₁, n₁, 0) ∈ subgroupParamSet m n r := ⟨hm₁, hn₁, hm₁_pos, by simp⟩
    have hle : MulAut.conj ((genA : ZMGroup m n r hn hpow) ^ v) •
          (paramSubgroup m₁ n₁ s : Subgroup (ZMGroup m n r hn hpow)) ≤
        paramSubgroup m₁ n₁ 0 := by
      rw [mulAut_conj_smul_eq_map, Subgroup.map_le_iff_le_comap, paramSubgroup_def,
        Subgroup.closure_le]
      intro z hz
      simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rcases hz with rfl | rfl
      · have hcomm : (genA : ZMGroup m n r hn hpow) ^ v * genA ^ m₁ * (genA ^ v)⁻¹ =
            genA ^ m₁ := by
          rw [← pow_add, add_comm, pow_add, mul_inv_cancel_right]
        rw [hcomm]
        exact Subgroup.subset_closure (by simp)
      · have hcalc : (genA : ZMGroup m n r hn hpow) ^ v * alpha n₁ s * (genA ^ v)⁻¹ =
            alpha n₁ 0 * (genA ^ m₁) ^ (aB * (q : ℤ)) := by
          rw [hgenA_v, alpha_def, alpha_zero_right]
          have h1 : (genA : ZMGroup m n r hn hpow) ^ (-w) * (genB ^ n₁ * genA ^ s) *
              (genA ^ (-w))⁻¹ =
              genB ^ n₁ * genA ^ ((s : ℤ) - w * ((r : ℤ) ^ n₁ - 1)) := by
            calc genA ^ (-w) * (genB ^ n₁ * genA ^ s) * (genA ^ (-w))⁻¹
                = (genA ^ (-w) * genB ^ n₁) * (genA ^ (s : ℤ) * genA ^ w) := by
                  rw [zpow_natCast, zpow_neg, inv_inv]; group
              _ = genB ^ n₁ * genA ^ ((-w) * (r : ℤ) ^ n₁) * genA ^ ((s : ℤ) + w) := by
                  rw [genA_zpow_mul_genB_pow, ← zpow_add]
              _ = genB ^ n₁ * genA ^ ((s : ℤ) - w * ((r : ℤ) ^ n₁ - 1)) := by
                  rw [mul_assoc, ← zpow_add]
                  congr 2
                  ring
          rw [h1, ← zpow_natCast (genA : ZMGroup m n r hn hpow) m₁, ← zpow_mul]
          congr 2
          have hsub : ((r ^ n₁ - 1 : ℕ) : ℤ) = (r : ℤ) ^ n₁ - 1 := by
            rw [Nat.cast_sub hrn₁, Nat.cast_pow, Nat.cast_one]
          have hs_eq : (s : ℤ) = (g : ℤ) * (q : ℤ) := by exact_mod_cast hq
          rw [hs_eq, hbez, hsub]
          simp only [w]
          ring
        rw [hcalc]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [mulAut_conj_smul_eq_map,
      Nat.card_congr (Subgroup.equivMapOfInjective _ _ (MulAut.conj _).injective).symm.toEquiv,
      natCard_paramSubgroup_eq_mul hm ht0, natCard_paramSubgroup_eq_mul hm ⟨hm₁, hn₁, hs, hL⟩]

/-- Two subgroups of $\mathrm{ZM}(m, n, r)$ are conjugate if and only if they have the same order
(paper Section 1). -/
theorem isConj_subgroups_iff_natCard_eq (hm : 0 < m) (hcop_mn : m.Coprime n)
    (K₁ K₂ : Subgroup (ZMGroup m n r hn hpow)) :
    (∃ g : ZMGroup m n r hn hpow, MulAut.conj g • K₁ = K₂) ↔ Nat.card K₁ = Nat.card K₂ := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [mulAut_conj_smul_eq_map]
    exact Nat.card_congr (Subgroup.equivMapOfInjective K₁ _ (MulAut.conj g).injective).toEquiv
  · intro hcard
    obtain ⟨⟨⟨m₁, n₁, s₁⟩, ht₁⟩, hK₁⟩ :=
      (subgroupLatticeEquiv (hn := hn) (hpow := hpow) hm).surjective K₁
    obtain ⟨⟨⟨m₂, n₂, s₂⟩, ht₂⟩, hK₂⟩ :=
      (subgroupLatticeEquiv (hn := hn) (hpow := hpow) hm).surjective K₂
    simp only [subgroupLatticeEquiv_apply] at hK₁ hK₂
    subst hK₁ hK₂
    rw [natCard_paramSubgroup_eq_mul hm ht₁, natCard_paramSubgroup_eq_mul hm ht₂] at hcard
    dsimp only at hcard
    have hcop12 : (m / m₁).Coprime (n / n₂) :=
      (hcop_mn.coprime_dvd_left (Nat.div_dvd_of_dvd ht₁.1)).coprime_dvd_right
        (Nat.div_dvd_of_dvd ht₂.2.1)
    have hcop21 : (m / m₂).Coprime (n / n₁) :=
      (hcop_mn.coprime_dvd_left (Nat.div_dvd_of_dvd ht₂.1)).coprime_dvd_right
        (Nat.div_dvd_of_dvd ht₁.2.1)
    have hm_div_eq : m / m₁ = m / m₂ := by
      refine Nat.dvd_antisymm ?_ ?_
      · exact hcop12.dvd_of_dvd_mul_right ⟨n / n₁, hcard.symm⟩
      · exact hcop21.dvd_of_dvd_mul_right ⟨n / n₂, hcard⟩
    have hm_eq : m₁ = m₂ := by
      have hpos : 0 < m / m₁ :=
        Nat.div_pos (Nat.le_of_dvd hm ht₁.1) (Nat.pos_of_dvd_of_pos ht₁.1 hm)
      exact Nat.eq_of_mul_eq_mul_left hpos
        (by rw [Nat.div_mul_cancel ht₁.1, hm_div_eq, Nat.div_mul_cancel ht₂.1])
    have hn_div_eq : n / n₁ = n / n₂ := by
      have hpos : 0 < m / m₁ :=
        Nat.div_pos (Nat.le_of_dvd hm ht₁.1) (Nat.pos_of_dvd_of_pos ht₁.1 hm)
      exact Nat.eq_of_mul_eq_mul_left hpos (by rwa [← hm_div_eq] at hcard)
    have hn_eq : n₁ = n₂ := by
      have hpos : 0 < n / n₁ :=
        Nat.div_pos (Nat.le_of_dvd hn ht₁.2.1) (Nat.pos_of_dvd_of_pos ht₁.2.1 hn)
      exact Nat.eq_of_mul_eq_mul_left hpos
        (by rw [Nat.div_mul_cancel ht₁.2.1, hn_div_eq, Nat.div_mul_cancel ht₂.2.1])
    subst hm_eq hn_eq
    obtain ⟨v₁, hv₁⟩ := paramSubgroup_isConj_zero (hn := hn) (hpow := hpow) hm hcop_mn ht₁
    obtain ⟨v₂, hv₂⟩ := paramSubgroup_isConj_zero (hn := hn) (hpow := hpow) hm hcop_mn ht₂
    refine ⟨(genA ^ v₂)⁻¹ * genA ^ v₁, ?_⟩
    rw [map_mul, mul_smul, hv₁, ← hv₂, map_inv, inv_smul_smul]

/-- Cyclicity criterion for subgroups of $\mathrm{ZM}(m, n, r)$ (paper Section 1):
$H_{(m_1, n_1, s)}$ is cyclic if and only if $(m / m_1) \mid (r^{n_1} - 1)$. -/
theorem paramSubgroup_isCyclic_iff (hm : 0 < m) (hr : 1 ≤ r) (hcop_mn : m.Coprime n)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ subgroupParamSet m n r) :
    IsCyclic (paramSubgroup t.1 t.2.1 t.2.2 : Subgroup (ZMGroup m n r hn hpow)) ↔
      (m / t.1) ∣ (r ^ t.2.1 - 1) := by
  have : Finite (ZMGroup m n r hn hpow) := finite hm
  rcases t with ⟨m₁, n₁, s⟩
  rcases ht with ⟨hm₁, hn₁, hs, hL⟩
  dsimp only at hm₁ hn₁ hs hL
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ hm
  have hrn₁ : 1 ≤ r ^ n₁ := Nat.one_le_pow n₁ r hr
  have ht0 : (m₁, n₁, 0) ∈ subgroupParamSet m n r := ⟨hm₁, hn₁, hm₁_pos, by simp⟩
  obtain ⟨v, hv⟩ := paramSubgroup_isConj_zero (hn := hn) (hpow := hpow) hm hcop_mn
    (t := (m₁, n₁, s)) ⟨hm₁, hn₁, hs, hL⟩
  dsimp only at hv
  rw [mulAut_conj_smul_eq_map] at hv
  have hequiv : (paramSubgroup m₁ n₁ s : Subgroup (ZMGroup m n r hn hpow)) ≃*
      paramSubgroup m₁ n₁ 0 :=
    (Subgroup.equivMapOfInjective _ _
      (MulAut.conj ((genA : ZMGroup m n r hn hpow) ^ v)).injective).trans
        (MulEquiv.subgroupCongr hv)
  have hcyc_iff : IsCyclic (paramSubgroup m₁ n₁ s : Subgroup (ZMGroup m n r hn hpow)) ↔
      IsCyclic (paramSubgroup m₁ n₁ 0 : Subgroup (ZMGroup m n r hn hpow)) :=
    ⟨fun _ ↦ isCyclic_of_surjective hequiv hequiv.surjective,
      fun _ ↦ isCyclic_of_surjective hequiv.symm hequiv.symm.surjective⟩
  rw [hcyc_iff]
  have hcomm_iff : Commute ((genA : ZMGroup m n r hn hpow) ^ m₁) (genB ^ n₁) ↔
      (m / m₁) ∣ (r ^ n₁ - 1) := by
    rw [Commute, SemiconjBy, genA_pow_mul_genB_pow, mul_left_cancel_iff]
    have hsplit : m₁ * r ^ n₁ = m₁ * (r ^ n₁ - 1) + m₁ := by
      calc m₁ * r ^ n₁ = m₁ * (r ^ n₁ - 1 + 1) := by rw [Nat.sub_add_cancel hrn₁]
        _ = m₁ * (r ^ n₁ - 1) + m₁ := by rw [mul_add, mul_one]
    rw [hsplit, pow_add]
    constructor
    · intro h
      have h1 : (genA : ZMGroup m n r hn hpow) ^ (m₁ * (r ^ n₁ - 1)) = 1 :=
        mul_eq_right.mp h
      have hmdvd : m ∣ m₁ * (r ^ n₁ - 1) := (genA_pow_eq_one_iff _).mp h1
      rw [← Nat.mul_div_cancel' hm₁] at hmdvd
      exact (Nat.mul_dvd_mul_iff_left hm₁_pos).mp hmdvd
    · intro hdvd
      have hmdvd : m ∣ m₁ * (r ^ n₁ - 1) := by
        rw [← Nat.mul_div_cancel' hm₁]
        exact Nat.mul_dvd_mul_left m₁ hdvd
      rw [(genA_pow_eq_one_iff _).mpr hmdvd, one_mul]
  let P : Subgroup (ZMGroup m n r hn hpow) := paramSubgroup m₁ n₁ 0
  constructor
  · intro hcyc
    have ha : (genA : ZMGroup m n r hn hpow) ^ m₁ ∈ P :=
      Subgroup.subset_closure (by simp)
    have hb : (genB : ZMGroup m n r hn hpow) ^ n₁ ∈ P := by
      rw [← alpha_zero_right]
      exact Subgroup.subset_closure (by simp)
    let _ := IsCyclic.commGroup (α := P)
    have hc : (⟨genA ^ m₁, ha⟩ : P) * ⟨genB ^ n₁, hb⟩ = ⟨genB ^ n₁, hb⟩ * ⟨genA ^ m₁, ha⟩ :=
      mul_comm _ _
    exact hcomm_iff.mp (congrArg Subtype.val hc)
  · intro hdvd
    have hcomm : Commute ((genA : ZMGroup m n r hn hpow) ^ m₁) (genB ^ n₁) :=
      hcomm_iff.mpr hdvd
    let x : P := ⟨genA ^ m₁, Subgroup.subset_closure (by simp)⟩
    let y : P :=
      ⟨genB ^ n₁, by rw [← alpha_zero_right]; exact Subgroup.subset_closure (by simp)⟩
    have hcomm_xy : Commute x y := Subtype.ext hcomm
    have hox : orderOf x = m / m₁ := by
      rw [← Subgroup.orderOf_coe, orderOf_genA_pow hm hm₁]
    have hoy : orderOf y = n / n₁ := by
      rw [← Subgroup.orderOf_coe, orderOf_genB_pow hn₁]
    have hcop_xy : (orderOf x).Coprime (orderOf y) := by
      rw [hox, hoy]
      exact (hcop_mn.coprime_dvd_left (Nat.div_dvd_of_dvd hm₁)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hn₁)
    have hoxy : orderOf (x * y) = Nat.card (paramSubgroup m₁ n₁ 0 :
        Subgroup (ZMGroup m n r hn hpow)) := by
      rw [hcomm_xy.orderOf_mul_eq_mul_orderOf_of_coprime hcop_xy, hox, hoy,
        natCard_paramSubgroup_eq_mul hm ht0]
    exact isCyclic_of_orderOf_eq_card (x * y) hoxy

end SubgroupLattice

end ZMGroup

end Papers.arxiv_2608_10035
end
