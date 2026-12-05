module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan, Shubh Narayan Singh, Surbhi
   Kumari, Shidra Jamil, "On the Independence Number of the Prime-Coprime Graph of a Finite
   Group", arXiv:2604.18475, https://arxiv.org/abs/2604.18475. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.OrderOfElement.PrimeCoprimeGraph
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2604_18475.GeneralBound

import PaperLib.Combinatorics.ErdosHajnal.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.Torsion
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Prime-Coprime Graph Independence Number for Semidihedral Groups

This module constructs the generalized semidihedral group `SemidihedralGroup8n n` ($SD_{8n}$) of
order $8n$ on the canonical `SplitMetacyclicGroup` carrier, establishes its presentation
relations, upstream compatibility with `SemidihedralGroup k` ($SD_{2^{k+4}}$), and coset
element-order partition, and determines the exact independence number
$\alpha(\Theta(SD_{8n})) = 6n - 2m$ for every positive integer $n = 2^k m$ with $m$ odd, proved
unconditionally under standard Lean axioms.

## Main declarations

- **Carrier and presentation (`SD_{8n}`)**:
  - `Papers.arxiv_2604_18475.semidihedralScaleUnit`: the self-inverse unit
    $2n - 1 \in (\mathbb{Z}/4n\mathbb{Z})^\times$.
  - `Papers.arxiv_2604_18475.SemidihedralGroup8n`: the semidihedral group $SD_{8n}$ defined as
    `SplitMetacyclicGroup (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n)`.
  - `Papers.arxiv_2604_18475.semidihedralA`, `Papers.arxiv_2604_18475.semidihedralB`:
    canonical generators $a, b$ satisfying $|SD_{8n}| = 8n$, $a^{4n} = 1$, $|a| = 4n$, $b^2 = 1$,
    $|b| = 2$, $bab^{-1} = a^{2n - 1}$, and non-commutativity for $n \ge 2$.
  - `Papers.arxiv_2604_18475.semidihedralGroup8n_twoPow_mulEquiv`: explicit isomorphism
    $SD_{8 \cdot 2^{k+1}} \simeq^* \mathrm{SemidihedralGroup}\ k$.
- **Element order partition**:
  - `Papers.arxiv_2604_18475.orderOf_semidihedralGroup8n_inl`: orders in the base subgroup
    $\langle a \rangle \simeq \mathbb{Z}_{4n}$.
  - `Papers.arxiv_2604_18475.semidihedralGroup8n_coset_sq`,
    `Papers.arxiv_2604_18475.orderOf_semidihedralGroup8n_coset_of_even`,
    `Papers.arxiv_2604_18475.orderOf_semidihedralGroup8n_coset_of_odd`: $|a^i b| = 2$ for even
    $i$ and $|a^i b| = 4$ for odd $i$.
- **Exact independence number**:
  - `Papers.arxiv_2604_18475.natCard_semiprimeOrderSet_semidihedral_four`:
    $|I_4(SD_{8n})| = 6n - 2m$.
  - `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_semidihedral`:
    $\alpha(\Theta(SD_{8n})) = 6n - 2m$.
  - `Papers.arxiv_2604_18475.indepNum_primeCoprimeGraph_semidihedralGroup`:
    $\alpha(\Theta(\mathrm{SemidihedralGroup}\ k)) = 3 \cdot 2^{k+2} - 2$.
- **Non-degenerate witnesses**: exact evaluations for $SD_{24}$ ($n = 3$), $SD_{32}$ ($n = 4$),
  $SD_{48}$ ($n = 6$), and `SemidihedralGroup 0` ($SD_{16}$).

## Source correspondence

`p2-rr-sns-arxiv-version.tex` (Section 3, lines 634–656):
- Lines 634–636: `SemidihedralGroup8n`, `semidihedralA`, `semidihedralB`,
  `natCard_semidihedralGroup8n`, `semidihedralA_pow`, `orderOf_semidihedralA`,
  `semidihedralB_sq`, `orderOf_semidihedralB`, `semidihedral_conj`,
  `not_isMulCommutative_semidihedralGroup8n`.
- Lines 637–644: `orderOf_semidihedralGroup8n_inl`, `semidihedralGroup8n_coset_sq`,
  `orderOf_semidihedralGroup8n_coset_of_even`, `orderOf_semidihedralGroup8n_coset_of_odd`,
  `orderOf_semidihedralA_pow_mul_semidihedralB_of_even`,
  `orderOf_semidihedralA_pow_mul_semidihedralB_of_odd`.
- Lines 647–656 (Proposition on $SD_{8n}$): `natCard_semiprimeOrderSet_semidihedral_four`,
  `indepNum_primeCoprimeGraph_semidihedral`, `indepNum_primeCoprimeGraph_semidihedralGroup`.

## Formalization Notes

None for lines 634–656.
-/

public section

namespace Papers.arxiv_2604_18475

open PaperLib

/-! ### Carrier and Presentation of `SD_{8n}` -/

section Carrier

private lemma semidihedral_scale_val_sq_eq_one (n : ℕ) :
    ((2 * n : ZMod (4 * n)) - 1) ^ 2 = 1 := by
  have h4n : (4 : ZMod (4 * n)) * (n : ZMod (4 * n)) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (4 * n)
  calc ((2 * n : ZMod (4 * n)) - 1) ^ 2
      = ((4 : ZMod (4 * n)) * (n : ZMod (4 * n))) * (n : ZMod (4 * n)) -
          (4 : ZMod (4 * n)) * (n : ZMod (4 * n)) + 1 := by ring
    _ = 1 := by rw [h4n, zero_mul, sub_zero, zero_add]

/-- Self-inverse scaling unit $2n - 1 \in (\mathbb{Z}/4n\mathbb{Z})^\times$ defining the
semidihedral group $SD_{8n}$ as a split metacyclic group. -/
@[expose] def semidihedralScaleUnit (n : ℕ) : (ZMod (4 * n))ˣ where
  val := (2 * n : ZMod (4 * n)) - 1
  inv := (2 * n : ZMod (4 * n)) - 1
  val_inv := by rw [← sq]; exact semidihedral_scale_val_sq_eq_one n
  inv_val := by rw [← sq]; exact semidihedral_scale_val_sq_eq_one n

/-- Underlying ring value of `semidihedralScaleUnit n` in `ZMod (4 * n)`. -/
@[simp]
theorem val_semidihedralScaleUnit (n : ℕ) :
    ((semidihedralScaleUnit n : (ZMod (4 * n))ˣ) : ZMod (4 * n)) =
      (2 * n : ZMod (4 * n)) - 1 := rfl

/-- The scaling unit `semidihedralScaleUnit n` has square `1` for every `n : ℕ`. -/
theorem semidihedralScaleUnit_sq (n : ℕ) : (semidihedralScaleUnit n) ^ 2 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, val_semidihedralScaleUnit, Units.val_one]
  exact semidihedral_scale_val_sq_eq_one n

/-- Generalized semidihedral group $SD_{8n} = \mathbb{Z}_{4n} \rtimes_{2n-1} \mathbb{Z}_2$ of
order $8n$, realized on the canonical `SplitMetacyclicGroup` carrier. -/
abbrev SemidihedralGroup8n (n : ℕ) : Type :=
  SplitMetacyclicGroup (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n)

/-- Canonical base generator $a = (1, 0)$ of `SemidihedralGroup8n n`. -/
@[expose] def semidihedralA (n : ℕ) : SemidihedralGroup8n n :=
  SplitMetacyclicGroup.a (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n)

/-- Unfolding equation for `semidihedralA`. -/
theorem semidihedralA_def (n : ℕ) :
    semidihedralA n =
      SplitMetacyclicGroup.a (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n) :=
  rfl

/-- Left coordinate of `semidihedralA n`. -/
@[simp]
theorem left_semidihedralA (n : ℕ) :
    (semidihedralA n).left = Multiplicative.ofAdd (1 : ZMod (4 * n)) := rfl

/-- Right coordinate of `semidihedralA n`. -/
@[simp]
theorem right_semidihedralA (n : ℕ) : (semidihedralA n).right = 1 := rfl

/-- Canonical acting generator $b = (0, 1)$ of `SemidihedralGroup8n n`. -/
@[expose] def semidihedralB (n : ℕ) : SemidihedralGroup8n n :=
  SplitMetacyclicGroup.s (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n)

/-- Unfolding equation for `semidihedralB`. -/
theorem semidihedralB_def (n : ℕ) :
    semidihedralB n =
      SplitMetacyclicGroup.s (4 * n) 2 (semidihedralScaleUnit n) (semidihedralScaleUnit_sq n) :=
  rfl

/-- Left coordinate of `semidihedralB n`. -/
@[simp]
theorem left_semidihedralB (n : ℕ) : (semidihedralB n).left = 1 := rfl

/-- Right coordinate of `semidihedralB n`. -/
@[simp]
theorem right_semidihedralB (n : ℕ) :
    (semidihedralB n).right = Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- Cardinality of `SemidihedralGroup8n n`: $|SD_{8n}| = 8n$. -/
theorem natCard_semidihedralGroup8n (n : ℕ) : Nat.card (SemidihedralGroup8n n) = 8 * n := by
  rw [SplitMetacyclicGroup.nat_card]
  ring

/-- Natural-number powers of `semidihedralA n` correspond to base elements `(k, 0)`. -/
theorem semidihedralA_pow_nat (n k : ℕ) :
    (semidihedralA n) ^ k = SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod (4 * n))) := by
  rw [semidihedralA_def, SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    mul_one]

/-- Base relation $a^{4n} = 1$ in `SemidihedralGroup8n n`. -/
theorem semidihedralA_pow (n : ℕ) : (semidihedralA n) ^ (4 * n) = 1 := by
  rw [semidihedralA_pow_nat, ZMod.natCast_self, ofAdd_zero, map_one]

/-- The base generator `semidihedralA n` has order $4n$ whenever $n \neq 0$. -/
theorem orderOf_semidihedralA {n : ℕ} [NeZero n] : orderOf (semidihedralA n) = 4 * n := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [semidihedralA_def, SplitMetacyclicGroup.a_def,
    orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf (1 : ZMod (4 * n)) = 4 * n
  exact ZMod.addOrderOf_one (4 * n)

/-- Acting generator relation $b^2 = 1$ in `SemidihedralGroup8n n`. -/
theorem semidihedralB_sq (n : ℕ) : (semidihedralB n) ^ 2 = 1 := by
  rw [semidihedralB_def, SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
    mul_one, ZMod.natCast_self, ofAdd_zero, map_one]

/-- The acting generator `semidihedralB n` has order $2$. -/
theorem orderOf_semidihedralB (n : ℕ) : orderOf (semidihedralB n) = 2 := by
  rw [semidihedralB_def, SplitMetacyclicGroup.s_def,
    orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod 2) = 2
  exact ZMod.addOrderOf_one 2

/-- Conjugation relation $b a b^{-1} = a^{2n - 1}$ in `SemidihedralGroup8n n` for `n ≥ 1`. -/
theorem semidihedral_conj {n : ℕ} (hn : 1 ≤ n) :
    semidihedralB n * semidihedralA n * (semidihedralB n)⁻¹ =
      (semidihedralA n) ^ (2 * n - 1) := by
  rw [semidihedralA_pow_nat, semidihedralB_def, semidihedralA_def, SplitMetacyclicGroup.a_def,
    SplitMetacyclicGroup.conj_s_inl, val_semidihedralScaleUnit, mul_one,
    Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- `SemidihedralGroup8n n` is non-commutative for every integer `n ≥ 2`. -/
theorem not_isMulCommutative_semidihedralGroup8n {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsMulCommutative (SemidihedralGroup8n n) := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  intro hu
  have hval : (2 * n : ZMod (4 * n)) - 1 = 1 := by
    simpa only [val_semidihedralScaleUnit, Units.val_one] using
      congrArg (fun u : (ZMod (4 * n))ˣ ↦ (u : ZMod (4 * n))) hu
  have hzero : ((2 * n - 2 : ℕ) : ZMod (4 * n)) = 0 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat]
    linear_combination hval
  have hdvd : 4 * n ∣ 2 * n - 2 := (ZMod.natCast_eq_zero_iff (2 * n - 2) (4 * n)).mp hzero
  have hle : 4 * n ≤ 2 * n - 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma twoPow_mod_eq (k : ℕ) : 4 * 2 ^ (k + 1) = 2 ^ (k + 3) := by ring

/-- Upstream compatibility: for every `k : ℕ`, `SemidihedralGroup8n (2 ^ (k + 1))` is isomorphic
to `SemidihedralGroup k` ($SD_{2^{k+4}}$). -/
def semidihedralGroup8n_twoPow_mulEquiv (k : ℕ) :
    SemidihedralGroup8n (2 ^ (k + 1)) ≃* SemidihedralGroup k where
  toFun g :=
    ⟨Multiplicative.ofAdd
        (ZMod.castHom (twoPow_mod_eq k).symm.dvd _ (Multiplicative.toAdd g.left)),
      g.right⟩
  invFun g :=
    ⟨Multiplicative.ofAdd
        (ZMod.castHom (twoPow_mod_eq k).dvd _ (Multiplicative.toAdd g.left)),
      g.right⟩
  left_inv g := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      have hcomp := ZMod.castHom_comp (twoPow_mod_eq k).dvd (twoPow_mod_eq k).symm.dvd
      simpa only [toAdd_ofAdd, RingHom.comp_apply, ZMod.castHom_self, RingHom.id_apply] using
        RingHom.congr_fun hcomp (Multiplicative.toAdd g.left)))
    rfl
  right_inv g := SemidirectProduct.ext
    (Multiplicative.toAdd.injective (by
      have hcomp := ZMod.castHom_comp (twoPow_mod_eq k).symm.dvd (twoPow_mod_eq k).dvd
      simpa only [toAdd_ofAdd, RingHom.comp_apply, ZMod.castHom_self, RingHom.id_apply] using
        RingHom.congr_fun hcomp (Multiplicative.toAdd g.left)))
    rfl
  map_mul' g₁ g₂ := by
    let φ : ZMod (4 * 2 ^ (k + 1)) →+* ZMod (2 ^ (k + 3)) :=
      ZMod.castHom (twoPow_mod_eq k).symm.dvd _
    have hunit :
        Units.map φ.toMonoidHom (semidihedralScaleUnit (2 ^ (k + 1))) =
          SemidihedralGroup.scaleUnit k := by
      ext
      change φ ((semidihedralScaleUnit (2 ^ (k + 1)) : (ZMod (4 * 2 ^ (k + 1)))ˣ) : _) = _
      rw [val_semidihedralScaleUnit, SemidihedralGroup.val_scaleUnit, map_sub, map_mul, map_ofNat,
        map_natCast, map_one, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ']
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
    change φ (Multiplicative.toAdd (g₁ * g₂).left) = _
    simp only [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd,
      SplitMetacyclicGroup.action_apply_toAdd, map_add, map_mul]
    congr 1
    congr 1
    have hz := congrArg (fun u : (ZMod (2 ^ (k + 3)))ˣ ↦ (u : ZMod (2 ^ (k + 3))))
      (map_zpow (Units.map φ.toMonoidHom) (semidihedralScaleUnit (2 ^ (k + 1)))
        (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ))
    simp only [hunit, Units.coe_map] at hz
    exact hz

/-- Right coordinate evaluation of `semidihedralGroup8n_twoPow_mulEquiv`. -/
@[simp]
theorem semidihedralGroup8n_twoPow_mulEquiv_right (k : ℕ)
    (g : SemidihedralGroup8n (2 ^ (k + 1))) :
    (semidihedralGroup8n_twoPow_mulEquiv k g).right = g.right := by
  simp [semidihedralGroup8n_twoPow_mulEquiv]

end Carrier

/-! ### Element Order Partition -/

section ElementOrders

/-- Elements in the cyclic base subgroup `⟨a⟩` of `SemidihedralGroup8n n` have the same order as
in `Multiplicative (ZMod (4 * n))`. -/
theorem orderOf_semidihedralGroup8n_inl {n : ℕ} (i : ZMod (4 * n)) :
    orderOf (SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup8n n) =
      orderOf (Multiplicative.ofAdd i) :=
  orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective _

/-- Product expression for a coset element $a^k b = (k, 1)$ in `SemidihedralGroup8n n`. -/
theorem semidihedralA_pow_mul_semidihedralB (n k : ℕ) :
    (semidihedralA n) ^ k * semidihedralB n =
      ⟨Multiplicative.ofAdd (k : ZMod (4 * n)), Multiplicative.ofAdd 1⟩ := by
  rw [semidihedralA_pow_nat, semidihedralB_def, SplitMetacyclicGroup.s_def]
  refine SemidirectProduct.ext ?_ ?_
  · simp [SemidirectProduct.mul_left]
  · simp [SemidirectProduct.mul_right]

/-- Product expression $a^{i.\mathrm{val}} b = (i, 1)$ for every residue `i : ZMod (4 * n)`. -/
theorem semidihedralA_pow_val_mul_semidihedralB {n : ℕ} [NeZero n] (i : ZMod (4 * n)) :
    (semidihedralA n) ^ i.val * semidihedralB n =
      ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [semidihedralA_pow_mul_semidihedralB, ZMod.natCast_zmod_val]

/-- Square of a non-base element $(i, 1) \in SD_{8n}$: $(i, 1)^2 = (2n \cdot i, 0)$. -/
theorem semidihedralGroup8n_coset_sq (n : ℕ) (i : ZMod (4 * n)) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup8n n) ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((2 * n : ZMod (4 * n)) * i)) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  rw [sq]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul,
      SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, hcast1, zpow_one,
      val_semidihedralScaleUnit]
    ring
  · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    rw [← ofAdd_add]
    decide

/-- When `i.val` is even, the coset element `(i, 1)` in `SemidihedralGroup8n n` has order `2`. -/
theorem orderOf_semidihedralGroup8n_coset_of_even {n : ℕ} [NeZero n] {i : ZMod (4 * n)}
    (hi : Even i.val) :
    orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup8n n) = 2 := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · have h0 : (2 * n : ZMod (4 * n)) * i = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (ZMod.dvd_val_iff_natCast_mul_eq_zero (by ring : (2 * n) * 2 = 4 * n) i).mp
          (even_iff_two_dvd.mp hi)
    rw [semidihedralGroup8n_coset_sq, h0, ofAdd_zero, map_one]
  · have hr := congrArg SemidirectProduct.right h1
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)

/-- When `i.val` is odd, the coset element `(i, 1)` in `SemidihedralGroup8n n` has order `4`. -/
theorem orderOf_semidihedralGroup8n_coset_of_odd {n : ℕ} [NeZero n] {i : ZMod (4 * n)}
    (hi : Odd i.val) :
    orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup8n n) = 4 := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  let g : SemidihedralGroup8n n := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  have hg2_ne : g ^ 2 ≠ 1 := by
    rw [semidihedralGroup8n_coset_sq]
    intro h1
    have hl := congrArg (fun z : SemidihedralGroup8n n ↦ Multiplicative.toAdd z.left) h1
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
      toAdd_one] at hl
    have heven : Even i.val := even_iff_two_dvd.mpr
      ((ZMod.dvd_val_iff_natCast_mul_eq_zero (by ring : (2 * n) * 2 = 4 * n) i).mpr
        (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hl))
    exact Nat.not_even_iff_odd.mpr hi heven
  have hg4 : g ^ 4 = 1 := by
    rw [show g ^ 4 = (g ^ 2) ^ 2 by rw [← pow_mul], semidihedralGroup8n_coset_sq, ← map_pow,
      ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    have h4n : (4 : ZMod (4 * n)) * (n : ZMod (4 * n)) = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (4 * n)
    have h0 : (2 : ZMod (4 * n)) * ((2 * n : ZMod (4 * n)) * i) = 0 := by
      calc (2 : ZMod (4 * n)) * ((2 * n : ZMod (4 * n)) * i)
          = ((4 : ZMod (4 * n)) * (n : ZMod (4 * n))) * i := by ring
        _ = 0 := by rw [h4n, zero_mul]
    rw [h0, ofAdd_zero, map_one]
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
  have hndvd : ¬ orderOf g ∣ 2 := fun h2 ↦ hg2_ne (orderOf_dvd_iff_pow_eq_one.mp h2)
  obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf g ∣ 2 ^ 2 from hdvd)
  have hr2 : r = 2 := by
    by_contra hne
    have hr1 : r ≤ 1 := by omega
    exact hndvd (hord ▸ pow_one 2 ▸ Nat.pow_dvd_pow 2 hr1)
  rw [hord, hr2]
  rfl

/-- For every even natural number `i`, the element $a^i b$ of `SemidihedralGroup8n n` has
order `2`. -/
theorem orderOf_semidihedralA_pow_mul_semidihedralB_of_even {n i : ℕ} [NeZero n] (hi : Even i) :
    orderOf ((semidihedralA n) ^ i * semidihedralB n) = 2 := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [semidihedralA_pow_mul_semidihedralB]
  apply orderOf_semidihedralGroup8n_coset_of_even
  rw [ZMod.val_natCast, even_iff_two_dvd]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hi
  refine ⟨(i % (4 * n)) / 2, ?_⟩
  have hmod : i % (4 * n) % 2 = 0 := by
    have : 2 ∣ 4 * n := ⟨2 * n, by ring⟩
    rw [Nat.mod_mod_of_dvd i this]
    omega
  omega

/-- For every odd natural number `i`, the element $a^i b$ of `SemidihedralGroup8n n` has
order `4`. -/
theorem orderOf_semidihedralA_pow_mul_semidihedralB_of_odd {n i : ℕ} [NeZero n] (hi : Odd i) :
    orderOf ((semidihedralA n) ^ i * semidihedralB n) = 4 := by
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [semidihedralA_pow_mul_semidihedralB]
  apply orderOf_semidihedralGroup8n_coset_of_odd
  rw [ZMod.val_natCast, Nat.odd_iff]
  have : 2 ∣ 4 * n := ⟨2 * n, by ring⟩
  rw [Nat.mod_mod_of_dvd i this]
  exact Nat.odd_iff.mp hi

end ElementOrders

/-! ### Independence Number of `Θ(SD_{8n})` -/

section IndependenceNumber

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

private lemma right_eq_ofAdd_one_of_ne_one {n : ℕ} {g : SemidihedralGroup8n n}
    (hg : g.right ≠ 1) : g.right = Multiplicative.ofAdd (1 : ZMod 2) := by
  have hne : Multiplicative.toAdd g.right ≠ (0 : ZMod 2) := fun h0 ↦
    hg (Multiplicative.toAdd.injective (by simpa only [toAdd_one] using h0))
  have h1 : Multiplicative.toAdd g.right = (1 : ZMod 2) := zmod_two_eq_one_of_ne_zero hne
  exact Multiplicative.toAdd.injective (by simpa only [toAdd_ofAdd] using h1)

private def semiprimeOrderSetSemidihedralEquiv {n : ℕ} [NeZero n] :
    semiprimeOrderSet (SemidihedralGroup8n n) 4 ≃
      semiprimeOrderSet (Multiplicative (ZMod (4 * n))) 4 ⊕ Fin (2 * n) where
  toFun := fun ⟨g, hg⟩ ↦
    if hj : g.right = 1 then
      Sum.inl ⟨g.left, by
        rw [mem_semiprimeOrderSet_iff] at hg ⊢
        have hg_eq : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hj
        rw [hg_eq, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective] at hg
        exact hg⟩
    else
      Sum.inr ⟨(Multiplicative.toAdd g.left).val / 2, by
        have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
        have hlt : (Multiplicative.toAdd g.left).val < 4 * n := ZMod.val_lt _
        omega⟩
  invFun := fun
    | .inl ⟨x, hx⟩ => ⟨SemidirectProduct.inl x, by
        rw [mem_semiprimeOrderSet_iff] at hx ⊢
        rwa [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]⟩
    | .inr t => ⟨⟨Multiplicative.ofAdd ((2 * t.1 + 1 : ℕ) : ZMod (4 * n)),
        Multiplicative.ofAdd 1⟩, by
        have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
        rw [mem_semiprimeOrderSet_iff, orderOf_semidihedralGroup8n_coset_of_odd]
        rw [ZMod.val_natCast_of_lt (by omega)]
        exact ⟨t.1, rfl⟩⟩
  left_inv := fun ⟨g, hg⟩ ↦ by
    have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
    by_cases hj : g.right = 1
    · simp only [hj, ↓reduceDIte]
      exact Subtype.ext (SemidirectProduct.ext rfl hj.symm)
    · simp only [hj, ↓reduceDIte]
      have hright : g.right = Multiplicative.ofAdd (1 : ZMod 2) :=
        right_eq_ofAdd_one_of_ne_one hj
      have hg_eq :
          g = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g.left), Multiplicative.ofAdd 1⟩ :=
        SemidirectProduct.ext rfl hright
      have hodd : Odd (Multiplicative.toAdd g.left).val := by
        rcases Nat.even_or_odd (Multiplicative.toAdd g.left).val with hev | hodd
        · exfalso
          rw [mem_semiprimeOrderSet_iff, hg_eq,
            orderOf_semidihedralGroup8n_coset_of_even hev] at hg
          exact (by decide : ¬ 4 ∣ 2) hg
        · exact hodd
      apply Subtype.ext
      refine SemidirectProduct.ext ?_ hright.symm
      dsimp only
      obtain ⟨t, ht⟩ := hodd
      have hdiv : 2 * ((Multiplicative.toAdd g.left).val / 2) + 1 =
          (Multiplicative.toAdd g.left).val := by omega
      rw [hdiv, ZMod.natCast_zmod_val, ofAdd_toAdd]
  right_inv := fun
    | .inl ⟨x, hx⟩ => by simp
    | .inr t => by
        have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
        have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := fun h ↦
          (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
        simp only [hne, ↓reduceDIte, toAdd_ofAdd,
          ZMod.val_natCast_of_lt (by omega : 2 * t.1 + 1 < 4 * n)]
        congr 1
        ext
        dsimp only
        omega

private lemma natCard_semiprimeOrderSet_zmod_four_mul_four {n k m : ℕ} (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    Nat.card (semiprimeOrderSet (Multiplicative (ZMod (4 * n))) 4) = 4 * n - 2 * m := by
  have hn_pos : 0 < n := heq ▸ mul_pos (pow_pos (by decide) k) hm.pos
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) hn_pos.ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod (4 * n))) = 4 * n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have h4n_eq : 4 * n = 2 ^ (k + 2) * m := by rw [heq]; ring
  have hdvd4 : 4 ∣ Fintype.card (Multiplicative (ZMod (4 * n))) := by
    rw [hcard]
    exact dvd_mul_right 4 n
  have key := IsCyclic.card_filter_dvd_orderOf_mul_prod_primeFactors
    (α := Multiplicative (ZMod (4 * n))) hdvd4
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact Nat.primeFactors_prime_pow (by decide) Nat.prime_two
  have hfac4 : (4 : ℕ).factorization 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.prime_two.factorization_pow]
    simp
  have hfac4n : (4 * n).factorization 2 = k + 2 := by
    rw [h4n_eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) hm.pos.ne',
      Finsupp.coe_add, Pi.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
  rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hcard, hfac4n, hfac4,
    show k + 2 - 2 + 1 = k + 1 by omega] at key
  have h2k_sub : 4 * n * (2 ^ (k + 1) - 1) = (4 * n - 2 * m) * 2 ^ (k + 1) := by
    calc 4 * n * (2 ^ (k + 1) - 1)
        = (2 * m * (2 ^ (k + 1) - 1)) * 2 ^ (k + 1) := by rw [heq]; ring
      _ = (4 * n - 2 * m) * 2 ^ (k + 1) := by
        congr 1
        rw [Nat.mul_sub, mul_one, heq]
        ring_nf
  rw [h2k_sub] at key
  have hfin : (Finset.univ.filter fun τ : Multiplicative (ZMod (4 * n)) ↦ 4 ∣ orderOf τ).card =
      4 * n - 2 * m :=
    Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) (k + 1)) key
  rw [natCard_semiprimeOrderSet_eq]
  exact hfin

/-- For every positive integer `n = 2 ^ k * m` with `m` odd, the set `I_4(SD_{8n})` of elements of
`SemidihedralGroup8n n` whose order is divisible by `4` has cardinality `6 * n - 2 * m`. -/
theorem natCard_semiprimeOrderSet_semidihedral_four {n k m : ℕ} (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    Nat.card (semiprimeOrderSet (SemidihedralGroup8n n) 4) = 6 * n - 2 * m := by
  have hn_pos : 0 < n := heq ▸ mul_pos (pow_pos (by decide) k) hm.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hm_le_n : m ≤ n := by
    rw [heq]
    exact Nat.le_mul_of_pos_left m (pow_pos (by decide) k)
  rw [Nat.card_congr semiprimeOrderSetSemidihedralEquiv, Nat.card_sum, Nat.card_fin,
    natCard_semiprimeOrderSet_zmod_four_mul_four hm heq]
  omega

private lemma not_mem_indepSet_of_mem_primeIdentitySet {G : Type*} [Group G] {I : Finset G}
    (hI : (Group.primeCoprimeGraph G).IsIndepSet (I : Set G)) (hcard : 1 < I.card)
    {g : G} (hg : g ∈ Group.primeIdentitySet G) : g ∉ I := by
  intro hgI
  obtain ⟨y, hyI, hyne⟩ := Finset.exists_mem_ne hcard g
  exact hI hgI hyI hyne.symm (Group.isUniversal_of_mem_primeIdentitySet hg hyne.symm)

/-- For every positive integer `n = 2 ^ k * m` with `m` odd, the independence number of
`Group.primeCoprimeGraph (SemidihedralGroup8n n)` equals `6 * n - 2 * m`. -/
theorem indepNum_primeCoprimeGraph_semidihedral {n k m : ℕ} (hm : Odd m)
    (heq : n = 2 ^ k * m) :
    (Group.primeCoprimeGraph (SemidihedralGroup8n n)).indepNum = 6 * n - 2 * m := by
  have hm_pos : 0 < m := hm.pos
  have hn_pos : 0 < n := heq ▸ mul_pos (pow_pos (by decide) k) hm_pos
  have hm_le_n : m ≤ n := by
    rw [heq]
    exact Nat.le_mul_of_pos_left m (pow_pos (by decide) k)
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (4 * n) := ⟨Nat.mul_ne_zero (by decide) hn_pos.ne'⟩
  let _ : Fintype (SemidihedralGroup8n n) :=
    Fintype.ofEquiv (Multiplicative (ZMod (4 * n)) × Multiplicative (ZMod 2))
      ⟨fun p ↦ ⟨p.1, p.2⟩, fun g ↦ (g.left, g.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h4_mem : 4 ∈ semiprimeDivisors (8 * n) :=
    mem_semiprimeDivisors_iff.mpr
      ⟨Nat.prime_two.mul_isAlmostPrime_two Nat.prime_two, ⟨2 * n, by ring⟩, by omega⟩
  have hlower : 6 * n - 2 * m ≤ (Group.primeCoprimeGraph (SemidihedralGroup8n n)).indepNum := by
    rw [← natCard_semiprimeOrderSet_semidihedral_four hm heq]
    exact card_semiprimeOrderSet_le_indepNum h4_mem
  refine le_antisymm ?_ hlower
  obtain ⟨I, hI⟩ := (Group.primeCoprimeGraph (SemidihedralGroup8n n)).exists_isNIndepSet_indepNum
  have hcard_ge : 4 * n ≤ I.card := by rw [hI.card_eq]; omega
  have hcard_gt1 : 1 < I.card := by omega
  have hex_coset : ∃ g ∈ I, g.right = Multiplicative.ofAdd (1 : ZMod 2) := by
    by_contra hno
    push Not at hno
    have h1_not_mem : (1 : SemidihedralGroup8n n) ∉ I :=
      not_mem_indepSet_of_mem_primeIdentitySet hI.isIndepSet hcard_gt1
        Group.one_mem_primeIdentitySet
    have hsub :
        I ⊆ (Finset.univ.erase (1 : Multiplicative (ZMod (4 * n)))).image SemidirectProduct.inl :=
      fun x hx ↦ by
        have hright : x.right = 1 := by
          by_contra hne
          exact hno x hx (right_eq_ofAdd_one_of_ne_one hne)
        have hx_eq : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hright
        have hleft_ne : x.left ≠ 1 := fun h1 ↦ by
          apply h1_not_mem
          have : x = 1 := SemidirectProduct.ext h1 hright
          exact this ▸ hx
        rw [hx_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hleft_ne, Finset.mem_univ _⟩)
    have hle_card : I.card ≤ 4 * n - 1 := by
      calc I.card
          ≤ ((Finset.univ.erase (1 : Multiplicative (ZMod (4 * n)))).image
              SemidirectProduct.inl).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase (1 : Multiplicative (ZMod (4 * n)))).card := Finset.card_image_le
        _ = (Finset.univ : Finset (Multiplicative (ZMod (4 * n)))).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_univ _)
        _ = 4 * n - 1 := by rw [Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
    omega
  obtain ⟨g₀, hg₀I, hg₀right⟩ := hex_coset
  have hg₀_eq :
      g₀ = ⟨Multiplicative.ofAdd (Multiplicative.toAdd g₀.left), Multiplicative.ofAdd 1⟩ :=
    SemidirectProduct.ext rfl hg₀right
  have hg₀_ord : orderOf g₀ = 4 := by
    rcases Nat.even_or_odd (Multiplicative.toAdd g₀.left).val with hev | hodd
    · exfalso
      have hord2 : orderOf g₀ = 2 := by
        rw [hg₀_eq]
        exact orderOf_semidihedralGroup8n_coset_of_even hev
      have hmem : g₀ ∈ Group.primeIdentitySet (SemidihedralGroup8n n) :=
        Group.mem_primeIdentitySet_iff.mpr (Or.inr (hord2.symm ▸ Nat.prime_two))
      exact not_mem_indepSet_of_mem_primeIdentitySet hI.isIndepSet hcard_gt1 hmem hg₀I
    · rw [hg₀_eq]
      exact orderOf_semidihedralGroup8n_coset_of_odd hodd
  have hsub_four : I ⊆ semiprimeOrderFinset (SemidihedralGroup8n n) 4 := fun x hx ↦ by
    rw [mem_semiprimeOrderFinset_iff]
    by_cases hxeq : x = g₀
    · rw [hxeq, hg₀_ord]
    · have hnadj := hI.isIndepSet hx hg₀I hxeq
      dsimp only at hnadj
      rw [Group.primeCoprimeGraph_adj, hg₀_ord] at hnadj
      push Not at hnadj
      have hgcd := hnadj hxeq
      set d := Nat.gcd (orderOf x) 4
      have hd4 : d ∣ 4 := Nat.gcd_dvd_right _ _
      have hdle : d ≤ 4 := Nat.le_of_dvd (by decide) hd4
      have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by decide)
      have hd1 : d ≠ 1 := hgcd.1
      have hd2 : d ≠ 2 := fun h ↦ hgcd.2 (h ▸ Nat.prime_two)
      have hd3 : d ≠ 3 := fun h ↦ by rw [h] at hd4; exact (by decide : ¬ 3 ∣ 4) hd4
      have hd4_eq : d = 4 := by omega
      have hd_dvd : d ∣ orderOf x := Nat.gcd_dvd_left (orderOf x) 4
      rwa [hd4_eq] at hd_dvd
  calc (Group.primeCoprimeGraph (SemidihedralGroup8n n)).indepNum
      = I.card := hI.card_eq.symm
    _ ≤ (semiprimeOrderFinset (SemidihedralGroup8n n) 4).card := Finset.card_le_card hsub_four
    _ = Nat.card (semiprimeOrderSet (SemidihedralGroup8n n) 4) :=
        (natCard_semiprimeOrderSet_eq (SemidihedralGroup8n n) 4).symm
    _ = 6 * n - 2 * m := natCard_semiprimeOrderSet_semidihedral_four hm heq

/-- Specialization to the semidihedral $2$-group `SemidihedralGroup k` ($SD_{2^{k+4}}$):
$\alpha(\Theta(\mathrm{SemidihedralGroup}\ k)) = 3 \cdot 2^{k+2} - 2$. -/
theorem indepNum_primeCoprimeGraph_semidihedralGroup (k : ℕ) :
    (Group.primeCoprimeGraph (SemidihedralGroup k)).indepNum = 3 * 2 ^ (k + 2) - 2 := by
  rw [← SimpleGraph.indepNum_congr
      (MulEquiv.primeCoprimeGraphIso (semidihedralGroup8n_twoPow_mulEquiv k)),
    indepNum_primeCoprimeGraph_semidihedral (k := k + 1) (m := 1) (by decide) (by ring)]
  have h : 6 * 2 ^ (k + 1) = 3 * 2 ^ (k + 2) := by ring
  omega

end IndependenceNumber

/-! ### Non-Degenerate Witnesses -/

section Witnesses

/-- Witness for `SemidihedralGroup8n 3` ($SD_{24}$, $k = 0$, $m = 3$):
$|I_4(SD_{24})| = 12$ and $\alpha(\Theta(SD_{24})) = 12$. -/
theorem indepNum_primeCoprimeGraph_semidihedral_three :
    Nat.card (semiprimeOrderSet (SemidihedralGroup8n 3) 4) = 12 ∧
      (Group.primeCoprimeGraph (SemidihedralGroup8n 3)).indepNum = 12 :=
  ⟨natCard_semiprimeOrderSet_semidihedral_four (by decide : Odd 3)
      (by decide : 3 = 2 ^ 0 * 3),
    indepNum_primeCoprimeGraph_semidihedral (by decide : Odd 3)
      (by decide : 3 = 2 ^ 0 * 3)⟩

/-- Witness for `SemidihedralGroup8n 4` ($SD_{32}$, $k = 2$, $m = 1$):
$|I_4(SD_{32})| = 22$ and $\alpha(\Theta(SD_{32})) = 22$. -/
theorem indepNum_primeCoprimeGraph_semidihedral_four :
    Nat.card (semiprimeOrderSet (SemidihedralGroup8n 4) 4) = 22 ∧
      (Group.primeCoprimeGraph (SemidihedralGroup8n 4)).indepNum = 22 :=
  ⟨natCard_semiprimeOrderSet_semidihedral_four (by decide : Odd 1)
      (by decide : 4 = 2 ^ 2 * 1),
    indepNum_primeCoprimeGraph_semidihedral (by decide : Odd 1)
      (by decide : 4 = 2 ^ 2 * 1)⟩

/-- Witness for `SemidihedralGroup8n 6` ($SD_{48}$, $k = 1$, $m = 3$):
$|I_4(SD_{48})| = 30$ and $\alpha(\Theta(SD_{48})) = 30$. -/
theorem indepNum_primeCoprimeGraph_semidihedral_six :
    Nat.card (semiprimeOrderSet (SemidihedralGroup8n 6) 4) = 30 ∧
      (Group.primeCoprimeGraph (SemidihedralGroup8n 6)).indepNum = 30 :=
  ⟨natCard_semiprimeOrderSet_semidihedral_four (by decide : Odd 3)
      (by decide : 6 = 2 ^ 1 * 3),
    indepNum_primeCoprimeGraph_semidihedral (by decide : Odd 3)
      (by decide : 6 = 2 ^ 1 * 3)⟩

/-- Witness for `SemidihedralGroup 0` ($SD_{16}$): $\alpha(\Theta(SD_{16})) = 10$. -/
theorem indepNum_primeCoprimeGraph_semidihedralGroup_zero :
    (Group.primeCoprimeGraph (SemidihedralGroup 0)).indepNum = 10 :=
  indepNum_primeCoprimeGraph_semidihedralGroup 0

end Witnesses

end Papers.arxiv_2604_18475
