module

/- Source paper attribution (adapted work):
   Adapted from: Salvatore Tringali and Weihao Yan, "Torsion groups and the
   Bienvenu--Geroldinger conjecture", arXiv:2601.19592,
   https://arxiv.org/abs/2601.19592 (published in Bull. Lond. Math. Soc. 58 (2026),
   No. 7, e70439, DOI: 10.1112/blms.70439). Copyright (c) 2026 Salvatore Tringali
   and Weihao Yan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2601_19592.Order
public import Papers.arxiv_2601_19592.PairPow
public import Papers.arxiv_2601_19592.Pullback

import Mathlib.Tactic.NormNum

/-!
# Order Preservation and Power Preservation of the Pullback

This module formalizes the first part of Section 4 (`04_properties_of_pullback.tex`) of Salvatore
Tringali and Weihao Yan, "Torsion groups and the Bienvenu--Geroldinger conjecture"
(`arXiv:2601.19592`), establishing that the pullback of an isomorphism between reduced finitary
power monoids preserves element orders and torsion properties, and preserves natural powers
whenever both monoids are cancellative (with a counterexample showing cancellativity of both
monoids cannot be dropped), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_19592.elemOrder_pullback`,
  `Papers.arxiv_2601_19592.isTorsionElem_pullback_iff`,
  `Papers.arxiv_2601_19592.isTorsionMonoid_iff_of_mulEquiv`:
  the pullback of an isomorphism $\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
  \mathcal{P}_{\mathrm{fin}, 1}(K)$ preserves element orders, torsion elements, and the
  torsion property of monoids.
- `Papers.arxiv_2601_19592.exists_le_pullback_pow_eq`:
  bound $\mathrm{pullback}(f)(x^k) = \mathrm{pullback}(f)(x)^\ell$ for some $\ell \le k$ when
  $K$ is cancellative.
- `Papers.arxiv_2601_19592.pullback_pow`:
  exact power preservation $\mathrm{pullback}(f)(x^k) = \mathrm{pullback}(f)(x)^k$ when both
  $H$ and $K$ are cancellative.
- `Papers.arxiv_2601_19592.exists_noncancellative_pullback_pow_ne`:
  sharpness witness on the cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and the
  $2$-element idempotent monoid $\mathrm{WithZero}(\mathrm{Unit})$ showing that cancellativity of
  both monoids is necessary for power preservation.

## Source correspondence

- `04_properties_of_pullback.tex` (`arXiv:2601.19592`, Section 4,
  Part 1):
  - Proposition 4.1:
    `Papers.arxiv_2601_19592.elemOrder_pullback`,
    `Papers.arxiv_2601_19592.isTorsionElem_pullback_iff`,
    `Papers.arxiv_2601_19592.isTorsionMonoid_iff_of_mulEquiv`.
  - Lemma 4.2:
    `Papers.arxiv_2601_19592.exists_le_pullback_pow_eq`.
  - Proposition 4.3:
    `Papers.arxiv_2601_19592.pullback_pow`.
  - Example 4.4 (example following Proposition 4.3):
    `Papers.arxiv_2601_19592.exists_noncancellative_pullback_pow_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19592

open ReducedFinPowerMonoid

section OrderAndPowers

/-- The pullback of an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ preserves the monoid order of every element $x \in H$. -/
@[simp, grind =]
theorem elemOrder_pullback {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    elemOrder (pullback f x) = elemOrder x := by
  have hset : {k : ℕ | 1 ≤ k ∧ pair (pullback f x) ^ k = pair (pullback f x) ^ (k - 1)} =
      {k : ℕ | 1 ≤ k ∧ pair x ^ k = pair x ^ (k - 1)} := by
    ext k
    simp only [Set.mem_ofPred_eq, ← map_pair_pow, f.injective.eq_iff]
  cases h : elemOrder x with
  | coe n =>
    rw [elemOrder_eq_coe_iff_isLeast_pair_pow_eq] at h ⊢
    rwa [hset]
  | top =>
    rw [elemOrder_eq_top_iff, isTorsionElem_iff_exists_pair_pow_eq]
    rintro ⟨k, hk, hkeq⟩
    have hkx : pair x ^ k = pair x ^ (k - 1) := by
      apply f.injective
      simpa only [map_pair_pow] using hkeq
    exact elemOrder_eq_top_iff.mp h
      (isTorsionElem_iff_exists_pair_pow_eq.mpr ⟨k, hk, hkx⟩)

/-- The pullback of an isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$ preserves and reflects torsion elements. -/
theorem isTorsionElem_pullback_iff {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    IsTorsionElem (pullback f x) ↔ IsTorsionElem x := by
  rw [← elemOrder_ne_top_iff, ← elemOrder_ne_top_iff, elemOrder_pullback]

/-- If $\mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ for monoids
$H$ and $K$, then $H$ is a torsion monoid if and only if $K$ is a torsion monoid. -/
theorem isTorsionMonoid_iff_of_mulEquiv {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    IsTorsionMonoid H ↔ IsTorsionMonoid K := by
  rw [isTorsionMonoid_iff, isTorsionMonoid_iff]
  constructor
  · intro hH y
    rw [← (pullback f).apply_symm_apply y, isTorsionElem_pullback_iff]
    exact hH ((pullback f).symm y)
  · intro hK x
    exact (isTorsionElem_pullback_iff f x).mp (hK (pullback f x))

/-- If $H$ and $K$ are monoids with $K$ cancellative and $f : \mathcal{P}_{\mathrm{fin}, 1}(H)
\simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, then for every $x \in H$ and $k \in \mathbb{N}$ there
exists $\ell \le k$ such that $\mathrm{pullback}(f)(x^k) = \mathrm{pullback}(f)(x)^\ell$. -/
theorem exists_le_pullback_pow_eq {H K : Type*} [Monoid H] [Monoid K] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) (k : ℕ) :
    ∃ ℓ : ℕ, ℓ ≤ k ∧ pullback f (x ^ k) = (pullback f x) ^ ℓ := by
  set y : K := pullback f x
  have hord : elemOrder y = elemOrder x := elemOrder_pullback f x
  have hred : ∀ j : ℕ, (j : ℕ∞) < elemOrder x →
      ∃ ℓ : ℕ, ℓ ≤ j ∧ pullback f (x ^ j) = y ^ ℓ := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact ⟨0, le_rfl, by rw [pow_zero, pullback_one, pow_zero]⟩
    · have hfac : pair (x ^ j) * (pair x) ^ (j - 1) = (pair x) ^ (j + (j - 1)) :=
        pair_pow_mul_pair_pow_eq x hj_pos le_rfl
      have hfacK : pair (pullback f (x ^ j)) * (pair y) ^ (j - 1) = (pair y) ^ (j + (j - 1)) := by
        simpa only [map_mul, map_pair_eq_pair_pullback, map_pair_pow] using congrArg f hfac
      have hmem : pullback f (x ^ j) ∈ (pair y) ^ (j + (j - 1)) := by
        rw [← hfacK]
        exact mem_mul.mpr ⟨pullback f (x ^ j), mem_pair_iff.mpr (Or.inr rfl), 1,
          ((pair y) ^ (j - 1)).one_mem, mul_one _⟩
      obtain ⟨ℓ₀, hℓ₀_le, hℓ₀_eq⟩ := mem_pair_pow_iff.mp hmem
      have hℓ_ex : ∃ ℓ : ℕ, ℓ ≤ j + (j - 1) ∧ (ℓ : ℕ∞) < elemOrder y ∧
          y ^ ℓ = pullback f (x ^ j) := by
        cases hordy : elemOrder y with
        | top => exact ⟨ℓ₀, hℓ₀_le, ENat.natCast_lt_top ℓ₀, hℓ₀_eq⟩
        | coe n =>
          obtain ⟨ℓ, hℓ_lt, hℓ_pow⟩ := exists_lt_pow_eq_of_elemOrder_eq_coe hordy ℓ₀
          have hℓ_le : ℓ ≤ j + (j - 1) := by
            by_cases hle : ℓ ≤ ℓ₀
            · exact hle.trans hℓ₀_le
            · have hℓ₀_lt : ℓ₀ < n := by omega
              have hne : y ^ ℓ₀ ≠ y ^ ℓ :=
                pow_injective_on_Iio_elemOrder (by omega)
                  (by rw [hordy]; exact Nat.cast_lt.mpr hℓ_lt)
              exact False.elim (hne hℓ_pow)
          exact ⟨ℓ, hℓ_le, Nat.cast_lt.mpr hℓ_lt, hℓ_pow.symm.trans hℓ₀_eq⟩
      obtain ⟨ℓ, hℓ_le, hℓ_lt, hℓ_eq⟩ := hℓ_ex
      have hℓ_pos : 1 ≤ ℓ := by
        by_contra h0
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0
        rw [pow_zero] at hℓ_eq
        have hx1 : x ^ j = 1 := (pullback f).injective (hℓ_eq.symm.trans (pullback_one f).symm)
        exact pow_injective_on_Iio_elemOrder hj_pos hj (by rw [pow_zero, hx1])
      have hle_j : ℓ ≤ j := by
        by_contra hgt
        have hr : j - 1 < ℓ - 1 := by omega
        have hs : ℓ - 1 ≤ j + (j - 1) := by omega
        have hne := pair_pow_mul_pair_pow_ne (z := y) hℓ_pos (IsRegular.all y) hℓ_lt.le hr hs
        rw [hℓ_eq] at hne
        exact hne hfacK
      exact ⟨ℓ, hle_j, hℓ_eq.symm⟩
  cases hx : elemOrder x with
  | top => exact hred k (hx ▸ ENat.natCast_lt_top k)
  | coe n =>
    obtain ⟨i, hi_lt, hi_eq⟩ := exists_lt_pow_eq_of_elemOrder_eq_coe hx k
    have hi_le : i ≤ k := by
      by_contra hgt
      have hk_lt : k < n := by omega
      have hne : x ^ k ≠ x ^ i :=
        pow_injective_on_Iio_elemOrder (by omega) (by rw [hx]; exact Nat.cast_lt.mpr hi_lt)
      exact hne hi_eq
    obtain ⟨ℓ, hℓ_le, hℓ_eq⟩ := hred i (by rw [hx]; exact Nat.cast_lt.mpr hi_lt)
    exact ⟨ℓ, hℓ_le.trans hi_le, by rw [hi_eq, hℓ_eq]⟩

/-- If $H$ and $K$ are cancellative monoids and $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$, then the pullback of $f$ preserves all natural powers:
$\mathrm{pullback}(f)(x^k) = \mathrm{pullback}(f)(x)^k$. -/
@[simp, grind =]
theorem pullback_pow {H K : Type*} [Monoid H] [Monoid K] [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) (k : ℕ) :
    pullback f (x ^ k) = (pullback f x) ^ k := by
  set y : K := pullback f x
  have hord : elemOrder y = elemOrder x := elemOrder_pullback f x
  have hsmall : ∀ r : ℕ, (r : ℕ∞) < elemOrder x → pullback f (x ^ r) = y ^ r := by
    intro r hr
    obtain ⟨ℓ, hℓ_le, hℓ_eq⟩ := exists_le_pullback_pow_eq f x r
    obtain ⟨m, hm_le, hm_eq⟩ := exists_le_pullback_pow_eq f.symm y ℓ
    rw [pullback_symm] at hm_eq
    have hsymm_y : (pullback f).symm y = x := (pullback f).symm_apply_apply x
    rw [hsymm_y] at hm_eq
    have hxr : x ^ r = x ^ m := by
      have := congrArg (pullback f).symm hℓ_eq
      rw [(pullback f).symm_apply_apply] at this
      exact this.trans hm_eq
    have hmr : m = r := by
      by_contra hne
      have hlt : m < r := by omega
      exact pow_injective_on_Iio_elemOrder hlt hr hxr.symm
    have hℓr : ℓ = r := by omega
    rwa [hℓr] at hℓ_eq
  cases hx : elemOrder x with
  | top => exact hsmall k (hx ▸ ENat.natCast_lt_top k)
  | coe n =>
    have hn_pos : 0 < n := by
      have hpos := elemOrder_pos x
      rw [hx] at hpos
      exact Nat.cast_pos.mp hpos
    let r : ℕ := k % n
    have hr_lt : r < n := Nat.mod_lt k hn_pos
    have hmod : k ≡ r [MOD n] := (Nat.mod_modEq k n).symm
    have hxk : x ^ k = x ^ r :=
      (pow_eq_pow_iff_modEq_of_isRegular (IsRegular.all x) hx).mpr hmod
    have hyk : y ^ k = y ^ r :=
      (pow_eq_pow_iff_modEq_of_isRegular (IsRegular.all y) (hord.trans hx)).mpr hmod
    rw [hxk, hyk]
    exact hsmall r (by rw [hx]; exact Nat.cast_lt.mpr hr_lt)

/-- Cancellativity of both monoids is required in `pullback_pow`: for the cyclic group
$H = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and the $2$-element idempotent monoid
$K = \mathrm{WithZero}(\mathrm{Unit})$, there is an isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ and an element
$x \in H$ with $\mathrm{pullback}(f)(x^2) \ne \mathrm{pullback}(f)(x)^2$. -/
theorem exists_noncancellative_pullback_pow_ne :
    ∃ (f : ReducedFinPowerMonoid (Multiplicative (ZMod 2)) ≃*
        ReducedFinPowerMonoid (WithZero Unit))
      (x : Multiplicative (ZMod 2)),
      pullback f (x ^ 2) ≠ (pullback f x) ^ 2 := by
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let y : WithZero Unit := 0
  have hx1 : x ≠ 1 := by decide
  have hy1 : y ≠ 1 := zero_ne_one
  have hH_cases : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = x := by
    intro a
    change a.toAdd = 0 ∨ a.toAdd = 1
    fin_cases a <;> decide
  have hK_cases : ∀ b : WithZero Unit, b = 1 ∨ b = y := by
    intro b
    cases b with
    | zero => exact Or.inr rfl
    | coe u => cases u; exact Or.inl rfl
  have hPH : ∀ X : ReducedFinPowerMonoid (Multiplicative (ZMod 2)), X = 1 ∨ X = pair x := by
    intro X
    by_cases hmem : x ∈ X
    · refine Or.inr (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro a _
        rw [coe_pair]
        rcases hH_cases a with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rw [coe_pair]
        rintro a (rfl | rfl)
        exacts [X.one_mem, hmem]
    · refine Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro a ha
        rw [coe_one, Set.mem_singleton_iff]
        rcases hH_cases a with rfl | rfl
        · rfl
        · exact False.elim (hmem ha)
      · rw [coe_one, Set.singleton_subset_iff]
        exact X.one_mem
  have hPK : ∀ Y : ReducedFinPowerMonoid (WithZero Unit), Y = 1 ∨ Y = pair y := by
    intro Y
    by_cases hmem : y ∈ Y
    · refine Or.inr (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro b _
        rw [coe_pair]
        rcases hK_cases b with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
      · rw [coe_pair]
        rintro b (rfl | rfl)
        exacts [Y.one_mem, hmem]
    · refine Or.inl (SetLike.coe_injective (Set.Subset.antisymm ?_ ?_))
      · intro b hb
        rw [coe_one, Set.mem_singleton_iff]
        rcases hK_cases b with rfl | rfl
        · rfl
        · exact False.elim (hmem hb)
      · rw [coe_one, Set.singleton_subset_iff]
        exact Y.one_mem
  have hpx_ne : pair x ≠ 1 := mt pair_eq_one_iff.mp hx1
  have hpy_ne : pair y ≠ 1 := mt pair_eq_one_iff.mp hy1
  have hpx_mul : pair x * pair x = pair x := by
    rcases hPH (pair x * pair x) with h | h
    · exfalso
      have hx_in : x ∈ (pair x * pair x : ReducedFinPowerMonoid (Multiplicative (ZMod 2))) :=
        mem_mul.mpr ⟨x, mem_pair_iff.mpr (Or.inr rfl), 1, mem_pair_iff.mpr (Or.inl rfl), mul_one x⟩
      rw [h, mem_one_iff] at hx_in
      exact hx1 hx_in
    · exact h
  have hpy_mul : pair y * pair y = pair y := by
    rcases hPK (pair y * pair y) with h | h
    · exfalso
      have hy_in : y ∈ (pair y * pair y : ReducedFinPowerMonoid (WithZero Unit)) :=
        mem_mul.mpr ⟨y, mem_pair_iff.mpr (Or.inr rfl), 1, mem_pair_iff.mpr (Or.inl rfl), mul_one y⟩
      rw [h, mem_one_iff] at hy_in
      exact hy1 hy_in
    · exact h
  classical
  let f : ReducedFinPowerMonoid (Multiplicative (ZMod 2)) ≃*
      ReducedFinPowerMonoid (WithZero Unit) :=
    { toFun := fun X ↦ if X = 1 then 1 else pair y
      invFun := fun Y ↦ if Y = 1 then 1 else pair x
      left_inv := fun X ↦ by
        rcases hPH X with rfl | rfl
        · simp
        · simp [hpx_ne, hpy_ne]
      right_inv := fun Y ↦ by
        rcases hPK Y with rfl | rfl
        · simp
        · simp [hpx_ne, hpy_ne]
      map_mul' := fun X₁ X₂ ↦ by
        rcases hPH X₁ with rfl | rfl <;> rcases hPH X₂ with rfl | rfl <;>
          simp [hpx_ne, hpx_mul, hpy_mul] }
  have hgx : pullback f x = y := by
    apply pair_inj.mp
    rw [← map_pair_eq_pair_pullback]
    change (if pair x = 1 then (1 : ReducedFinPowerMonoid (WithZero Unit)) else pair y) = pair y
    simp [hpx_ne]
  have hx2 : x ^ 2 = 1 := by decide
  refine ⟨f, x, ?_⟩
  rw [hx2, pullback_one, hgx]
  change (1 : WithZero Unit) ≠ (0 : WithZero Unit) ^ 2
  simp

end OrderAndPowers

end Papers.arxiv_2601_19592
