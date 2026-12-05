module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08365.ExplicitGeneratingFunctions
public import Papers.arxiv_2601_08365.IdealTypes
public import Papers.arxiv_2601_08365.UnitFiltration

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Order Zeta Polynomials and Theorem 2

Formalizes Theorem 2, the explicit `principalOrderZetaSeries`
numerator identities, and the analytic `ℂ` evaluations (`0 < s.re`) of `ζ_{𝒪_n}(s)` and
`ζ_{𝒪_n}^P(s)` of Malors Espinosa and Zander Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$*
(`arXiv:2601.08365v1`), under standard Lean axioms:

1. **Subgroup index alignment** (`range_unitIncl_eq_orderUnits`, `nonsplitTypeFiber_high_card`,
   `nonsplitTypeFiber_low_card`, `splitTypeFiber_high_card`, `splitTypeFiber_low_card`):
   identifies `MonoidHom.range (Units.map ...)` in `IdealTypes` with `orderUnits` in
   `UnitFiltration` and transfers Proposition 7 to type fiber cardinalities.
2. **Principal zeta series numerators** (`ramified_principalOrderZetaSeries_zero`,
   `ramified_principalOrderZetaSeries_of_pos`, `unramified_principalOrderZetaSeries`,
   `split_principalOrderZetaSeries_zero`, `split_principalOrderZetaSeries_of_pos`): formal
   `PowerSeries ℚ` numerator identities matching the layer numerators of Section 3.
3. **Formal Theorem 2** (`ramified_orderZetaSeries`, `unramified_orderZetaSeries`,
   `split_orderZetaSeries`): `PowerSeries ℚ` identities via `orderZetaSeries_succ` (Theorem 4).
4. **Analytic Theorem 2 (`0 < s.re`)** (`orderZeta_eq_tsum_coeff`, `ramified_orderZeta`,
   `unramified_orderZeta`, `split_orderZeta`, and corresponding `principalOrderZeta` formulas).
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField

namespace Papers.arxiv_2601_08365

/-! ### 1. Subgroup index alignment between `IdealTypes` and `UnitFiltration` -/

section IndexAlignment

/-- The unit inclusion image from `IdealTypes` equals `UnitFiltration.orderUnits`. -/
theorem range_unitIncl_eq_orderUnits {K L : Type*} [Field K] [ValuativeRel K]
    [CommRing L] [Algebra K L] (p : 𝒪[K]) (m : ℕ) :
    MonoidHom.range (Units.map (Subalgebra.inclusion
        (mainOrder_le_integralClosure (K := K) (L := L) p m)).toRingHom.toMonoidHom) =
      orderUnits K L p m := by
  ext u
  rw [MonoidHom.mem_range, mem_orderUnits_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hu ↦ ⟨orderUnitsEquiv K L p m ⟨u, mem_orderUnits_iff.mpr hu⟩, ?_⟩⟩
  · have hv1 : (u.1 : L) = (v.1 : L) :=
      congrArg (fun t : (integralClosure 𝒪[K] L)ˣ ↦ (t.1 : L)) hv.symm
    have hinv : (u⁻¹ : (integralClosure 𝒪[K] L)ˣ) =
        Units.map (Subalgebra.inclusion (mainOrder_le_integralClosure p m)).toRingHom.toMonoidHom
          (v⁻¹) := by
      rw [← hv, map_inv]
    have hv2 : ((u⁻¹ : (integralClosure 𝒪[K] L)ˣ).1 : L) =
        ((v⁻¹ : (mainOrder K L p m)ˣ).1 : L) :=
      congrArg (fun t : (integralClosure 𝒪[K] L)ˣ ↦ (t.1 : L)) hinv
    exact ⟨hv1 ▸ v.1.2, hv2 ▸ (v⁻¹).1.2⟩
  · exact Units.ext (Subtype.ext (coe_orderUnitsEquiv_apply p m ⟨u, mem_orderUnits_iff.mpr hu⟩))

theorem range_unitIncl_index_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] (p : 𝒪[K]) (m : ℕ) :
    (MonoidHom.range (Units.map (Subalgebra.inclusion
        (mainOrder_le_integralClosure (K := K) (L := L) p m)).toRingHom.toMonoidHom)).index =
      (orderUnits K L p m).index := by
  rw [range_unitIncl_eq_orderUnits]

theorem range_unitIncl_relIndex_eq {K L : Type*} [Field K] [ValuativeRel K] [CommRing L]
    [Algebra K L] (p : 𝒪[K]) (m k : ℕ) :
    (MonoidHom.range (Units.map (Subalgebra.inclusion
        (mainOrder_le_integralClosure (K := K) (L := L) p m)).toRingHom.toMonoidHom)).relIndex
        (MonoidHom.range (Units.map (Subalgebra.inclusion
          (mainOrder_le_integralClosure (K := K) (L := L) p k)).toRingHom.toMonoidHom)) =
      (orderUnits K L p m).relIndex (orderUnits K L p k) := by
  rw [range_unitIncl_eq_orderUnits, range_unitIncl_eq_orderUnits]

theorem nonsplitTypeFiber_high_card {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n ω : ℕ}
    (hω : (QuadType.nonsplit ω).IsHigh (TauCeti.ramificationIndex K L) n) :
    Nat.card (nonsplitTypeFiber (K := K) (L := L) p n ω) = (orderUnits K L p n).index := by
  rw [(nonsplitTypeFiber_high hdim hp hω).2, range_unitIncl_index_eq]

theorem nonsplitTypeFiber_low_card {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) {n d : ℕ} (hd : d < n) :
    Nat.card (nonsplitTypeFiber (K := K) (L := L) p n (d * TauCeti.ramificationIndex K L)) =
      Nat.card 𝓀[K] ^ d := by
  rw [(nonsplitTypeFiber_low_of_eq_mul hdim hp hd).2, range_unitIncl_relIndex_eq,
    relIndex_orderUnits_sub_of_lt hdim hp hd]

private lemma split_algebra_props {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (e : L ≃ₐ[K] K × K) : IsReduced L ∧ Module.Finite K L ∧ Module.finrank K L = 2 :=
  ⟨⟨fun _ ⟨m, hm⟩ ↦ e.injective (by
      rw [map_zero]; exact IsNilpotent.eq_zero ⟨m, by rw [← map_pow, hm, map_zero]⟩)⟩,
    Module.Finite.equiv e.symm.toLinearEquiv,
    by rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]⟩

theorem splitTypeFiber_high_card {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} {ω : ℕ × ℕ} (hω : (QuadType.split ω.1 ω.2).IsHigh 1 n) :
    Nat.card (splitTypeFiber e p n ω) = (orderUnits K L p n).index := by
  rw [(splitTypeFiber_high e hp hω).2, range_unitIncl_index_eq]

theorem splitTypeFiber_low_card {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n d : ℕ} (hd : d < n) :
    Nat.card (splitTypeFiber e p n (d, d)) = Nat.card 𝓀[K] ^ d := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  rw [(splitTypeFiber_low_of_eq e hp hd).2, range_unitIncl_relIndex_eq,
    relIndex_orderUnits_sub_of_lt hdim hp hd]

end IndexAlignment

/-! ### 2. Coefficient helpers and `principalOrderZetaSeries` numerator identities -/

section PrincipalZetaSeries

private lemma ps_coeff_X_mul_zero (φ : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * φ) = 0 := by simp

private lemma ps_coeff_X_mul_succ (φ : PowerSeries ℚ) (d : ℕ) :
    PowerSeries.coeff (d + 1) (PowerSeries.X * φ) = PowerSeries.coeff d φ := by simp

private lemma coeff_two_mul_X (d : ℕ) :
    (2 * Polynomial.X : Polynomial ℚ).coeff d = if d = 1 then 2 else 0 := by
  rw [two_mul, Polynomial.coeff_add, Polynomial.coeff_X]; split_ifs <;> first | omega | norm_num

private lemma coeff_C_mul_X_pow_nat (c : ℚ) (k d : ℕ) :
    (Polynomial.C c * Polynomial.X ^ k).coeff d = if d = k then c else 0 :=
  Polynomial.coeff_C_mul_X_pow c k d

private lemma coeff_sum_C_mul_X_pow_even (s : Finset ℕ) (f : ℕ → ℚ) (d : ℕ) :
    (∑ k ∈ s, Polynomial.C (f k) * Polynomial.X ^ (2 * k)).coeff d =
      if d % 2 = 0 ∧ d / 2 ∈ s then f (d / 2) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ s, (Polynomial.C (f k) * Polynomial.X ^ (2 * k)).coeff d =
      if k = d / 2 then (if d % 2 = 0 then f (d / 2) else 0) else 0 := fun k _ ↦ by
    rw [coeff_C_mul_X_pow_nat]; split_ifs with h1 h2 h3 <;> try first | omega | rfl
    subst h1; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs <;> simp_all

private lemma coeff_sum_C_mul_X_pow_odd (s : Finset ℕ) (f : ℕ → ℚ) (d : ℕ) :
    (∑ k ∈ s, Polynomial.C (f k) * Polynomial.X ^ (2 * k + 1)).coeff d =
      if d % 2 = 1 ∧ d / 2 ∈ s then f (d / 2) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ s, (Polynomial.C (f k) * Polynomial.X ^ (2 * k + 1)).coeff d =
      if k = d / 2 then (if d % 2 = 1 then f (d / 2) else 0) else 0 := fun k _ ↦ by
    rw [coeff_C_mul_X_pow_nat]; split_ifs with h1 h2 h3 <;> try first | omega | rfl
    subst h1; simp [show (2 * k + 1) / 2 = k by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hs : d / 2 ∈ s <;> by_cases hodd : d % 2 = 1 <;> simp [hs, hodd]

section RamifiedPrincipal

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

theorem ramified_coeff_principalOrderZetaSeries_zero (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p 0) = 1 := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have hf : TauCeti.inertiaDegree K L = 1 := hram.inertiaDegree_eq_one
  rw [coeff_principalOrderZetaSeries_nonsplit_ite hdim hp 0 k, hf,
    ite_eq_left_iff.mpr (fun h ↦ absurd (one_dvd k) h), Nat.div_one,
    nonsplitTypeFiber_high_card hdim hp (by simp [QuadType.isHigh_nonsplit_iff]),
    orderUnits_zero_index, Nat.cast_one]

theorem ramified_coeff_principalOrderZetaSeries_of_pos (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      if k < 2 * n then (if k % 2 = 0 then (Nat.card 𝓀[K] : ℚ) ^ (k / 2) else 0)
      else (Nat.card 𝓀[K] : ℚ) ^ n := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have he : TauCeti.ramificationIndex K L = 2 :=
    ((TauCeti.isTotallyRamified_iff_ramificationIndex_eq_finrank K L).mp hram).trans hdim
  have hf : TauCeti.inertiaDegree K L = 1 := hram.inertiaDegree_eq_one
  rw [coeff_principalOrderZetaSeries_nonsplit_ite hdim hp n k, hf,
    ite_eq_left_iff.mpr (fun h ↦ absurd (one_dvd k) h), Nat.div_one]
  by_cases hk : k < 2 * n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hlow : (QuadType.nonsplit k).IsLow (TauCeti.ramificationIndex K L) n := by
      rw [QuadType.isLow_nonsplit_iff, he]; omega
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      have hd : k / 2 < n := by omega
      have hke : k = (k / 2) * TauCeti.ramificationIndex K L := by rw [he]; omega
      conv_lhs => rw [hke]
      rw [nonsplitTypeFiber_low_card hdim hp hd, Nat.cast_pow]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      have hndvd : ¬ TauCeti.ramificationIndex K L ∣ k := by rw [he]; omega
      rw [nonsplitTypeFiber_low_eq_empty hdim hp hlow hndvd]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    have hhigh : (QuadType.nonsplit k).IsHigh (TauCeti.ramificationIndex K L) n := by
      rw [QuadType.isHigh_nonsplit_iff, he]; omega
    rw [nonsplitTypeFiber_high_card hdim hp hhigh,
      orderUnits_index_of_isTotallyRamified hdim hram hp hn, Nat.cast_pow]

theorem ramified_principalOrderZetaSeries_zero (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) :
    (1 - PowerSeries.X) * principalOrderZetaSeries K L p 0 = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub]
  rcases d with _ | d
  · simp [ps_coeff_X_mul_zero, ramified_coeff_principalOrderZetaSeries_zero hdim hram hp]
  · simp [ramified_coeff_principalOrderZetaSeries_zero hdim hram hp]

theorem ramified_principalOrderZetaSeries_of_pos (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 - PowerSeries.X) * principalOrderZetaSeries K L p n =
      (((1 - Polynomial.X) * orderPolyR (Nat.card 𝓀[K]) (n - 1) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n) : Polynomial ℚ) :
          PowerSeries ℚ) := by
  have hr := ramified_coeff_principalOrderZetaSeries_of_pos hdim hram hp hn
  ext d
  rw [sub_mul, one_mul, map_sub, Polynomial.coeff_coe, Polynomial.coeff_add, sub_mul, one_mul,
    Polynomial.coeff_sub, coeff_C_mul_X_pow_nat, coeff_orderPolyR]
  rcases d with _ | d
  · simp [ps_coeff_X_mul_zero, hr 0, show 0 < 2 * n by omega, show n ≠ 0 by omega]
  · rw [ps_coeff_X_mul_succ, Polynomial.coeff_X_mul, coeff_orderPolyR, hr (d + 1), hr d]
    by_cases h1 : d + 1 < 2 * n
    · by_cases hodd : (d + 1) % 2 = 1
      · simp [h1, show (d + 1) % 2 ≠ 0 by omega, show d < 2 * n by omega,
          show d % 2 = 0 by omega, show d ≤ 2 * (n - 1) by omega, show d + 1 ≠ 2 * n by omega]
      · simp [h1, show (d + 1) % 2 = 0 by omega, show d < 2 * n by omega,
          show d % 2 = 1 by omega, show d + 1 ≤ 2 * (n - 1) by omega, show d + 1 ≠ 2 * n by omega]
    · by_cases heq : d + 1 = 2 * n
      · simp [heq, show d < 2 * n by omega, show d % 2 = 1 by omega,
          show ¬ (2 * n ≤ 2 * (n - 1)) by omega]
      · simp [h1, heq, show ¬ d < 2 * n by omega, show ¬ (d + 1 ≤ 2 * (n - 1)) by omega,
          show ¬ (d ≤ 2 * (n - 1)) by omega]

end RamifiedPrincipal

section UnramifiedPrincipal

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

theorem unramified_coeff_principalOrderZetaSeries (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      if k % 2 = 0 then
        (if n = 0 then 1
         else if k / 2 < n then (Nat.card 𝓀[K] : ℚ) ^ (k / 2)
         else ((Nat.card 𝓀[K] : ℚ) + 1) * (Nat.card 𝓀[K] : ℚ) ^ (n - 1))
      else 0 := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have he : TauCeti.ramificationIndex K L = 1 := TauCeti.IsUnramified.ramificationIndex_eq_one
  have hf : TauCeti.inertiaDegree K L = 2 :=
    TauCeti.IsUnramified.inertiaDegree_eq_finrank.trans hdim
  rw [coeff_principalOrderZetaSeries_nonsplit_ite hdim hp n k, hf]
  by_cases hev : k % 2 = 0
  · have hdvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero hev
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        nonsplitTypeFiber_high_card hdim hp (by simp [QuadType.isHigh_nonsplit_iff]),
        orderUnits_zero_index, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hlt : k / 2 < n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        have hlow := nonsplitTypeFiber_low_card hdim hp hlt
        rw [he, mul_one] at hlow
        rw [hlow, Nat.cast_pow]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
        have hhigh : (QuadType.nonsplit (k / 2)).IsHigh (TauCeti.ramificationIndex K L) n := by
          rw [QuadType.isHigh_nonsplit_iff, he, mul_one]; omega
        rw [nonsplitTypeFiber_high_card hdim hp hhigh,
          orderUnits_index_of_isUnramified hdim hp hn]
        push_cast; rfl
  · have hndvd : ¬ 2 ∣ k := fun h ↦ hev (Nat.mod_eq_zero_of_dvd h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]

theorem unramified_principalOrderZetaSeries (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * principalOrderZetaSeries K L p n =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) - 1)) *
            Polynomial.X ^ (2 * k)) +
        (if n = 0 then 0
         else Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)) :
          Polynomial ℚ) : PowerSeries ℚ) := by
  have hu := unramified_coeff_principalOrderZetaSeries hdim hp n
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    coeff_sum_C_mul_X_pow_even]
  simp only [Finset.mem_Ico]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.coeff_zero, add_zero]
    rcases d with _ | _ | d
    · simp [hu 0]
    · simp [hu 1]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ d + 2) h),
        show d + 2 - 2 = d by omega, hu (d + 2), hu d]
      by_cases hev : d % 2 = 0
      · simp [hev, show (d + 2) % 2 = 0 by omega]
      · simp [hev, show (d + 2) % 2 ≠ 0 by omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0), coeff_C_mul_X_pow_nat]
    rcases d with _ | _ | d
    · simp [hu 0, hn0]
    · simp [hu 1, show 1 ≠ 2 * n by omega]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ d + 2) h),
        show d + 2 - 2 = d by omega, hu (d + 2), hu d]
      by_cases hev : d % 2 = 0
      · have hev2 : (d + 2) % 2 = 0 := by omega
        have hd1 : (d + 2) / 2 = d / 2 + 1 := by omega
        by_cases hlt : d + 2 < 2 * n
        · have h1 : d / 2 + 1 < n := by omega
          have h2 : d / 2 < n := by omega
          have h3 : 1 ≤ d / 2 + 1 := by omega
          simp [hev, hev2, hn0, hd1, h1, h2, h3, show d + 2 ≠ 2 * n by omega]; ring
        · by_cases heq : d + 2 = 2 * n
          · have hd2 : d / 2 = n - 1 := by omega
            have hpow : (Nat.card 𝓀[K] : ℚ) ^ n =
                (Nat.card 𝓀[K] : ℚ) * (Nat.card 𝓀[K] : ℚ) ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            simp [hev, hn0, heq, hd2, show 2 * n / 2 = n by omega,
              Nat.pos_of_ne_zero hn0, hpow]; ring
          · have h1 : ¬ (d / 2 + 1 < n) := by omega
            have h2 : ¬ (d / 2 < n) := by omega
            simp [hev, hev2, hn0, hd1, h1, h2, heq]
      · simp [hev, show (d + 2) % 2 ≠ 0 by omega, show d + 2 ≠ 2 * n by omega]

end UnramifiedPrincipal

section SplitPrincipal

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]

theorem split_coeff_principalOrderZetaSeries_zero (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p 0) = (k : ℚ) + 1 := by
  rw [coeff_principalOrderZetaSeries_split e hp 0 k]
  have hterm : ∀ ω ∈ Finset.antidiagonal k,
      (Nat.card (splitTypeFiber e p 0 ω) : ℚ) = 1 := fun ω _ ↦ by
    rw [splitTypeFiber_high_card e hp (by simp [QuadType.isHigh_split_iff]),
      orderUnits_zero_index, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one]

theorem split_coeff_principalOrderZetaSeries_of_pos (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    PowerSeries.coeff k (principalOrderZetaSeries K L p n) =
      if k < 2 * n then (if k % 2 = 0 then (Nat.card 𝓀[K] : ℚ) ^ (k / 2) else 0)
      else ((k + 1 - 2 * n : ℕ) : ℚ) *
        (((Nat.card 𝓀[K] : ℚ) - 1) * (Nat.card 𝓀[K] : ℚ) ^ (n - 1)) := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  rw [coeff_principalOrderZetaSeries_split e hp n k]
  by_cases hk : k < 2 * n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      refine (Finset.sum_eq_single (k / 2, k / 2) ?_ ?_).trans ?_
      · intro ω hω hne
        have hsum : ω.1 + ω.2 = k := Finset.mem_antidiagonal.mp hω
        have hlow : (QuadType.split ω.1 ω.2).IsLow 1 n := by
          rw [QuadType.isLow_split_iff]; omega
        have hneq : ω.1 ≠ ω.2 := fun h ↦ hne (Prod.ext (by omega) (by omega))
        rw [splitTypeFiber_low_eq_empty e hp hlow hneq]; simp
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      · rw [splitTypeFiber_low_card e hp (by omega), Nat.cast_pow]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      refine Finset.sum_eq_zero fun ω hω ↦ ?_
      have hsum : ω.1 + ω.2 = k := Finset.mem_antidiagonal.mp hω
      have hlow : (QuadType.split ω.1 ω.2).IsLow 1 n := by
        rw [QuadType.isLow_split_iff]; omega
      have hneq : ω.1 ≠ ω.2 := by omega
      rw [splitTypeFiber_low_eq_empty e hp hlow hneq]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    let S := (Finset.antidiagonal k).filter (fun ω : ℕ × ℕ ↦ n ≤ ω.1 ∧ n ≤ ω.2)
    have hfilt : ∑ ω ∈ Finset.antidiagonal k, (Nat.card (splitTypeFiber e p n ω) : ℚ) =
        ∑ ω ∈ S, (Nat.card (splitTypeFiber e p n ω) : ℚ) := by
      change _ = ∑ ω ∈ (Finset.antidiagonal k).filter (fun ω : ℕ × ℕ ↦ n ≤ ω.1 ∧ n ≤ ω.2), _
      rw [← Finset.sum_filter_of_ne (p := fun ω : ℕ × ℕ ↦ n ≤ ω.1 ∧ n ≤ ω.2)]
      intro ω hω hnot
      by_contra hhigh
      have hsum : ω.1 + ω.2 = k := Finset.mem_antidiagonal.mp hω
      have hlow : (QuadType.split ω.1 ω.2).IsLow 1 n := by
        rw [QuadType.isLow_split_iff]; omega
      have hneq : ω.1 ≠ ω.2 := by omega
      rw [splitTypeFiber_low_eq_empty e hp hlow hneq] at hnot
      simp at hnot
    have hterm : ∀ ω ∈ S, (Nat.card (splitTypeFiber e p n ω) : ℚ) =
        ((Nat.card 𝓀[K] : ℚ) - 1) * (Nat.card 𝓀[K] : ℚ) ^ (n - 1) := fun ω hω ↦ by
      have hhigh : (QuadType.split ω.1 ω.2).IsHigh 1 n := by
        rw [QuadType.isHigh_split_iff]; exact (Finset.mem_filter.mp hω).2
      rw [splitTypeFiber_high_card e hp hhigh, orderUnits_index_of_split hdim ⟨e⟩ hp hn]
      have hq1 : 1 ≤ Nat.card 𝓀[K] := Nat.succ_le_of_lt (natCard_residueField_pos K)
      simp [Nat.cast_sub hq1]
    have hcard : S.card = k + 1 - 2 * n := by
      have hbij : S.card = (Finset.Icc n (k - n)).card :=
        (Finset.card_bij (fun a _ ↦ (a, k - a))
          (fun a ha ↦ by
            rw [Finset.mem_Icc] at ha
            rw [Finset.mem_filter, Finset.mem_antidiagonal]
            exact ⟨by omega, ha.1, by omega⟩)
          (fun _ _ _ _ h ↦ congrArg Prod.fst h)
          (fun ω hω ↦ by
            rw [Finset.mem_filter, Finset.mem_antidiagonal] at hω
            exact ⟨ω.1, Finset.mem_Icc.mpr ⟨hω.2.1, by omega⟩,
              Prod.ext rfl (by omega)⟩)).symm
      rw [hbij, Nat.card_Icc]; omega
    rw [hfilt, Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]

theorem split_principalOrderZetaSeries_zero (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) :
    (1 - PowerSeries.X) ^ 2 * principalOrderZetaSeries K L p 0 = 1 := by
  have hs := split_coeff_principalOrderZetaSeries_zero e hp
  have hsq : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
      1 - 2 • PowerSeries.X + PowerSeries.X ^ 2 := by ring
  ext d
  rw [hsq, add_mul, sub_mul, one_mul, map_add, map_sub, smul_mul_assoc, map_nsmul, two_smul,
    PowerSeries.coeff_X_pow_mul']
  rcases d with _ | _ | d
  · simp [ps_coeff_X_mul_zero, hs 0]
  · simp [hs 0, hs 1]
  · rw [ps_coeff_X_mul_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ d + 2) h),
      show d + 2 - 2 = d by omega, hs (d + 2), hs (d + 1), hs d]
    push_cast; simp only [PowerSeries.coeff_one, show d + 2 ≠ 0 by omega, ↓reduceIte]; ring

theorem split_principalOrderZetaSeries_of_pos (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) ^ 2 * principalOrderZetaSeries K L p n =
      ((1 - 2 * Polynomial.X +
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) + 1)) *
            Polynomial.X ^ (2 * k)) -
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C (2 * (Nat.card 𝓀[K] : ℚ) ^ k) * Polynomial.X ^ (2 * k + 1)) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n) : Polynomial ℚ) :
          PowerSeries ℚ) := by
  have hs := split_coeff_principalOrderZetaSeries_of_pos e hp hn
  have hsq : (1 - PowerSeries.X : PowerSeries ℚ) ^ 2 =
      1 - 2 • PowerSeries.X + PowerSeries.X ^ 2 := by ring
  have hn0 : n ≠ 0 := by omega
  ext d
  rw [hsq, add_mul, sub_mul, one_mul, map_add, map_sub, smul_mul_assoc, map_nsmul, two_smul,
    PowerSeries.coeff_X_pow_mul', Polynomial.coeff_coe, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    coeff_two_mul_X, coeff_sum_C_mul_X_pow_even, coeff_sum_C_mul_X_pow_odd,
    coeff_C_mul_X_pow_nat]
  simp only [Finset.mem_Ico]
  rcases d with _ | _ | d
  · simp [ps_coeff_X_mul_zero, hs 0, show 0 < 2 * n by omega, hn0]
  · simp [hs 0, hs 1, show 0 < 2 * n by omega, show 1 < 2 * n by omega,
      show 1 ≠ 2 * n by omega]
    ring
  · rw [ps_coeff_X_mul_succ, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ d + 2) h),
      show d + 2 - 2 = d by omega, hs (d + 2), hs (d + 1), hs d]
    by_cases hlt : d + 2 < 2 * n
    · by_cases hev : (d + 2) % 2 = 0
      · have h1 : 1 ≤ d / 2 + 1 := by omega
        have h2 : d / 2 + 1 < n := by omega
        have hp : (d + 2) / 2 = d / 2 + 1 := by omega
        have hpow : (Nat.card 𝓀[K] : ℚ) ^ (d / 2 + 1) =
            (Nat.card 𝓀[K] : ℚ) * (Nat.card 𝓀[K] : ℚ) ^ (d / 2) := pow_succ' _ _
        simp [hlt, hev, hp, show d + 1 < 2 * n by omega, show (d + 1) % 2 = 1 by omega,
          show d < 2 * n by omega, show d % 2 = 0 by omega, h1, h2, show d + 2 ≠ 2 * n by omega,
          hpow]
        ring
      · have h1 : 1 ≤ d / 2 + 1 := by omega
        have h2 : d / 2 + 1 < n := by omega
        have hp1 : (d + 1) / 2 = d / 2 + 1 := by omega
        have hp2 : (d + 2) / 2 = d / 2 + 1 := by omega
        simp [hlt, show (d + 2) % 2 = 1 by omega, show d + 1 < 2 * n by omega,
          show (d + 1) % 2 = 0 by omega, show d < 2 * n by omega, show d % 2 = 1 by omega,
          hp1, hp2, h1, h2, show d + 2 ≠ 2 * n by omega]
        ring
    · by_cases heq : d + 2 = 2 * n
      · have hpow : (Nat.card 𝓀[K] : ℚ) ^ n =
            (Nat.card 𝓀[K] : ℚ) * (Nat.card 𝓀[K] : ℚ) ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        simp [heq, hn0, show d + 1 < 2 * n by omega, show (d + 1) % 2 = 1 by omega,
          show d < 2 * n by omega, show d % 2 = 0 by omega, show d / 2 = n - 1 by omega, hpow]
        ring
      · by_cases heq1 : d + 2 = 2 * n + 1
        · simp [heq1, hn0, show ¬ (2 * n + 1) < 2 * n by omega,
            show ¬ (2 * n + 1) / 2 < n by omega, show ¬ d + 1 < 2 * n by omega,
            show d < 2 * n by omega, show d % 2 = 1 by omega,
            show (2 * n + 1 + 1 - 2 * n : ℕ) = 2 by omega]
          ring
        · have h5 : ¬ d + 1 < 2 * n := by omega
          have h6 : ¬ d < 2 * n := by omega
          have h7 : ¬ (d + 2) / 2 < n := by omega
          have h8 : ((d + 2 + 1 - 2 * n : ℕ) : ℚ) = ((d - 2 * n : ℕ) : ℚ) + 3 := by
            exact_mod_cast (by omega : d + 2 + 1 - 2 * n = (d - 2 * n) + 3)
          have h9 : ((d + 1 + 1 - 2 * n : ℕ) : ℚ) = ((d - 2 * n : ℕ) : ℚ) + 2 := by
            exact_mod_cast (by omega : d + 1 + 1 - 2 * n = (d - 2 * n) + 2)
          have h10 : ((d + 1 - 2 * n : ℕ) : ℚ) = ((d - 2 * n : ℕ) : ℚ) + 1 := by
            exact_mod_cast (by omega : d + 1 - 2 * n = (d - 2 * n) + 1)
          simp [hlt, heq, h5, h6, h7, h8, h9, h10]; ring

end SplitPrincipal

section IsFieldPrincipal

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] [Module.Finite K L]

theorem ramified_principalOrderZetaSeries_zero_of_isField (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) :
    (1 - PowerSeries.X) * principalOrderZetaSeries K L p 0 = 1 := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  exact ramified_principalOrderZetaSeries_zero hdim hram hp

theorem ramified_principalOrderZetaSeries_of_pos_of_isField (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X) * principalOrderZetaSeries K L p n =
      (((1 - Polynomial.X) * orderPolyR (Nat.card 𝓀[K]) (n - 1) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n) : Polynomial ℚ) :
          PowerSeries ℚ) := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  exact ramified_principalOrderZetaSeries_of_pos hdim hram hp hn

theorem unramified_principalOrderZetaSeries_of_isField (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hunr : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsUnramified K L) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * principalOrderZetaSeries K L p n =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) - 1)) *
            Polynomial.X ^ (2 * k)) +
        (if n = 0 then 0
         else Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)) :
          Polynomial ℚ) : PowerSeries ℚ) := by
  let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
  let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
  have _ := TauCeti.algebraicExtension_valuativeExtension K L
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
  have _ := hunr
  exact unramified_principalOrderZetaSeries hdim hp n

end IsFieldPrincipal

end PrincipalZetaSeries

/-! ### 3. Formal `PowerSeries ℚ` Theorem 2 -/

section FormalTheorem2

private lemma isPrincipal_mainOrder_zero {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (p : 𝒪[K])
    (I : Ideal (mainOrder K L p 0)) : I.IsPrincipal := by
  have : IsPrincipalIdealRing (integralClosure 𝒪[K] L) := by
    rcases isField_or_nonempty_algEquiv_prod (K := K) (L := L) hdim with hL | ⟨⟨e⟩⟩
    · let _ := hL.toField
      let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.algebraicExtension_valuativeExtension K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      exact IsPrincipalIdealRing.of_surjective
        (TauCeti.integerRingEquivIntegralClosure K L).toRingHom
        (TauCeti.integerRingEquivIntegralClosure K L).surjective
    · have : IsPrincipalIdealRing (𝒪[K] × 𝒪[K]) :=
        isPrincipalIdealRing_prod_iff.mpr ⟨inferInstance, inferInstance⟩
      let sp := ((e.restrictScalars 𝒪[K]).mapIntegralClosure).trans (integralClosureProdEquiv K)
      exact IsPrincipalIdealRing.of_surjective sp.symm.toRingHom sp.symm.surjective
  exact (IsPrincipalIdealRing.of_surjective
    (Subalgebra.equivOfEq (integralClosure 𝒪[K] L) (mainOrder K L p 0)
      (mainOrder_zero p).symm).toRingHom
    (Subalgebra.equivOfEq _ _ (mainOrder_zero p).symm).surjective).principal I

theorem orderZetaSeries_zero {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) (p : 𝒪[K]) :
    orderZetaSeries K L p 0 = principalOrderZetaSeries K L p 0 := by
  ext k
  rw [coeff_orderZetaSeries, coeff_principalOrderZetaSeries]
  have hset : {I : RankTwoIdeal K L p 0 | idealIndex I = Nat.card 𝓀[K] ^ k} =
      {I : RankTwoIdeal K L p 0 | I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k} := by
    ext I; exact ⟨fun h ↦ ⟨isPrincipal_mainOrder_zero hdim p I.ideal, h⟩, And.right⟩
  rw [hset]

private lemma ramified_orderZetaSeries_of_principal {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (h0 : (1 - PowerSeries.X) * principalOrderZetaSeries K L p 0 = 1)
    (hsuc : ∀ n : ℕ, (1 - PowerSeries.X) * principalOrderZetaSeries K L p (n + 1) =
      (((1 - Polynomial.X) * orderPolyR (Nat.card 𝓀[K]) n +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1)) :
          Polynomial ℚ) : PowerSeries ℚ)) (n : ℕ) :
    (1 - PowerSeries.X) * orderZetaSeries K L p n =
      (orderPolyR (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  induction n with
  | zero =>
    rw [orderZetaSeries_zero hdim p, h0, orderPolyR_zero, Polynomial.coe_one]
  | succ n ih =>
    have hcomm : (1 - PowerSeries.X) * (PowerSeries.X * orderZetaSeries K L p n) =
        PowerSeries.X * ((1 - PowerSeries.X) * orderZetaSeries K L p n) := by ring
    rw [orderZetaSeries_succ hdim hp n, mul_add, hcomm, ih, hsuc n,
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add, orderPolyR_succ]
    congr 1
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    ring

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, formal ramified case)**:
`(1 - X) ζ_{𝒪_n}(X) = R_n(X)`. -/
theorem ramified_orderZetaSeries {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdim : Module.finrank K L = 2) (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    (1 - PowerSeries.X) * orderZetaSeries K L p n =
      (orderPolyR (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  exact ramified_orderZetaSeries_of_principal hdim hp
    (ramified_principalOrderZetaSeries_zero hdim hram hp)
    (fun k ↦ by simpa using ramified_principalOrderZetaSeries_of_pos hdim hram hp (Nat.succ_pos k))
    n

theorem ramified_orderZetaSeries_of_isField {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hL : IsField L) {p : 𝒪[K]}
    (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) (n : ℕ) :
    (1 - PowerSeries.X) * orderZetaSeries K L p n =
      (orderPolyR (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  let _ := hL.toField
  exact ramified_orderZetaSeries_of_principal hdim hp
    (ramified_principalOrderZetaSeries_zero_of_isField hdim hL hp hram)
    (fun k ↦ by
      simpa using
        ramified_principalOrderZetaSeries_of_pos_of_isField hdim hL hp hram (Nat.succ_pos k))
    n

private lemma unramified_num_add_X_mul_orderPolyU (m n : ℕ) :
    (1 + (∑ k ∈ Finset.Ico 1 (n + 1),
        Polynomial.C ((m : ℚ) ^ (k - 1) * ((m : ℚ) - 1)) * Polynomial.X ^ (2 * k)) +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1))) +
      Polynomial.X * orderPolyU m n =
    orderPolyU m (n + 1) := by
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    coeff_sum_C_mul_X_pow_even, coeff_C_mul_X_pow_nat, coeff_orderPolyU]
  simp only [Finset.mem_Ico]
  rcases d with _ | d
  · simp
  · rw [Polynomial.coeff_X_mul, coeff_orderPolyU]
    by_cases hle : d + 1 ≤ 2 * (n + 1)
    · by_cases heq : d + 1 = 2 * (n + 1)
      · simp [heq, show ¬ d ≤ 2 * n by omega]
      · by_cases hev : (d + 1) % 2 = 0
        · have h1 : 1 ≤ d / 2 + 1 := by omega
          have h2 : d / 2 < n := by omega
          have h3 : d ≤ 2 * n := by omega
          have hp : (d + 1) / 2 = d / 2 + 1 := by omega
          have hpow : (m : ℚ) ^ (d / 2 + 1) = (m : ℚ) * (m : ℚ) ^ (d / 2) := pow_succ' _ _
          simp [hle, heq, hev, h1, h2, h3, hp, hpow]; ring
        · simp [hle, heq, hev, show d ≤ 2 * n by omega, show (d + 1) / 2 = d / 2 by omega]
    · simp [hle, show ¬ (d + 1) / 2 < n + 1 by omega, show d + 1 ≠ 2 * (n + 1) by omega,
        show ¬ d ≤ 2 * n by omega]

private lemma unramified_orderZetaSeries_of_principal {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p)
    (hP : ∀ n : ℕ, (1 - PowerSeries.X ^ 2) * principalOrderZetaSeries K L p n =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) - 1)) *
            Polynomial.X ^ (2 * k)) +
        (if n = 0 then 0
         else Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)) :
          Polynomial ℚ) : PowerSeries ℚ)) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * orderZetaSeries K L p n =
      (orderPolyU (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  induction n with
  | zero =>
    rw [orderZetaSeries_zero hdim p, hP 0, orderPolyU_zero]; simp
  | succ n ih =>
    have hcomm : (1 - PowerSeries.X ^ 2) * (PowerSeries.X * orderZetaSeries K L p n) =
        PowerSeries.X * ((1 - PowerSeries.X ^ 2) * orderZetaSeries K L p n) := by ring
    rw [orderZetaSeries_succ hdim hp n, mul_add, hcomm, ih, hP (n + 1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add,
      unramified_num_add_X_mul_orderPolyU]

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, formal unramified case)**:
`(1 - X^2) ζ_{𝒪_n}(X) = U_n(X)`. -/
theorem unramified_orderZetaSeries {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdim : Module.finrank K L = 2) [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p)
    (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * orderZetaSeries K L p n =
      (orderPolyU (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  exact unramified_orderZetaSeries_of_principal hdim hp
    (unramified_principalOrderZetaSeries hdim hp) n

theorem unramified_orderZetaSeries_of_isField {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]
    [Module.Finite K L] (hdim : Module.finrank K L = 2) (hL : IsField L) {p : 𝒪[K]}
    (hp : Irreducible p)
    (hunr : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsUnramified K L) (n : ℕ) :
    (1 - PowerSeries.X ^ 2) * orderZetaSeries K L p n =
      (orderPolyU (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  let _ := hL.toField
  exact unramified_orderZetaSeries_of_principal hdim hp
    (unramified_principalOrderZetaSeries_of_isField hdim hL hp hunr) n

private lemma split_num_add_X_mul_orderPolyS (m n : ℕ) :
    (1 - 2 * Polynomial.X +
      (∑ k ∈ Finset.Ico 1 (n + 1),
        Polynomial.C ((m : ℚ) ^ (k - 1) * ((m : ℚ) + 1)) * Polynomial.X ^ (2 * k)) -
      (∑ k ∈ Finset.Ico 1 (n + 1),
        Polynomial.C (2 * (m : ℚ) ^ k) * Polynomial.X ^ (2 * k + 1)) +
      Polynomial.C ((m : ℚ) ^ (n + 1)) * Polynomial.X ^ (2 * (n + 1))) +
      Polynomial.X * orderPolyS m n =
    orderPolyS m (n + 1) := by
  ext d
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_one, coeff_two_mul_X, coeff_sum_C_mul_X_pow_even,
    coeff_sum_C_mul_X_pow_odd, coeff_C_mul_X_pow_nat, coeff_orderPolyS]
  simp only [Finset.mem_Ico]
  rcases d with _ | _ | d
  · simp
  · simp [show (1 : ℕ) ≠ 2 * (n + 1) by omega, show 1 ≤ 2 * (n + 1) by omega]; norm_num
  · rw [Polynomial.coeff_X_mul, coeff_orderPolyS]
    by_cases hle : d + 2 ≤ 2 * (n + 1)
    · by_cases heq : d + 2 = 2 * (n + 1)
      · simp [heq, show ¬ d + 1 ≤ 2 * n by omega]
      · by_cases hev : (d + 2) % 2 = 0
        · have hneg2 : (-1 : ℚ) ^ (d + 2) = 1 := Even.neg_one_pow (Nat.even_iff.mpr hev)
          have hneg1 : (-1 : ℚ) ^ (d + 1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          have hp : (d + 2) / 2 = d / 2 + 1 := by omega
          have h1 : d / 2 < n := by omega
          have h2 : d + 1 ≤ 2 * n := by omega
          have h3 : (d + 1) / 2 = d / 2 := by omega
          simp [hle, heq, hev, hneg2, hneg1, hp, h1, h2, h3, pow_succ']; ring
        · have hneg2 : (-1 : ℚ) ^ (d + 2) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
          have hneg1 : (-1 : ℚ) ^ (d + 1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr (by omega))
          have h1 : (d + 2) % 2 = 1 := by omega
          have h2 : (d + 2) / 2 = d / 2 + 1 := by omega
          have h3 : 1 ≤ d / 2 + 1 := by omega
          have h4 : d / 2 < n := by omega
          have h5 : d + 1 ≤ 2 * n := by omega
          have h6 : (d + 1) / 2 = d / 2 + 1 := by omega
          simp [hle, heq, h1, hneg2, hneg1, h2, h3, h4, h5, h6]; ring
    · simp [hle, show ¬ (d + 2) / 2 < n + 1 by omega, show d + 2 ≠ 2 * (n + 1) by omega,
        show ¬ d + 1 ≤ 2 * n by omega]

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, formal split case)**:
`(1 - X)^2 ζ_{𝒪_n}(X) = S_n(X)`. -/
theorem split_orderZetaSeries {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] (e : L ≃ₐ[K] K × K) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) :
    (1 - PowerSeries.X) ^ 2 * orderZetaSeries K L p n =
      (orderPolyS (Nat.card 𝓀[K]) n : PowerSeries ℚ) := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  induction n with
  | zero =>
    rw [orderZetaSeries_zero hdim p, split_principalOrderZetaSeries_zero e hp, orderPolyS_zero,
      Polynomial.coe_one]
  | succ n ih =>
    have hcomm : (1 - PowerSeries.X) ^ 2 * (PowerSeries.X * orderZetaSeries K L p n) =
        PowerSeries.X * ((1 - PowerSeries.X) ^ 2 * orderZetaSeries K L p n) := by ring
    rw [orderZetaSeries_succ hdim hp n, mul_add, hcomm, ih,
      split_principalOrderZetaSeries_of_pos e hp (Nat.succ_pos n),
      ← Polynomial.coe_X, ← Polynomial.coe_mul, ← Polynomial.coe_add,
      split_num_add_X_mul_orderPolyS]

end FormalTheorem2

/-! ### 4. Analytic `ℂ` Theorem 2 (`0 < s.re`) -/

section AnalyticTheorem2

private def rankTwoSigmaAllEquiv {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]
    (hdim : Module.finrank K L = 2) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) :
    (Σ k : ℕ, {I : RankTwoIdeal K L p n | idealIndex I = Nat.card 𝓀[K] ^ k}) ≃
      RankTwoIdeal K L p n :=
  Equiv.ofBijective (fun x ↦ x.2.1)
    ⟨fun ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ hI ↦ by
      subst hI
      have hk := Nat.pow_right_injective (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
        ((h₁ : _ = _).symm.trans h₂)
      subst hk; rfl,
    fun I ↦ let ⟨k, hk⟩ := exists_idealIndex_eq_pow hdim hp I; ⟨⟨k, I, hk⟩, rfl⟩⟩

section ZetaSeriesEval

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [IsReduced L] [Algebra K L] [Module.Finite K L]

theorem orderZeta_zero (hdim : Module.finrank K L = 2) (p : 𝒪[K]) (s : ℂ) :
    orderZeta K L p 0 s = principalOrderZeta K L p 0 s := by
  let e : {I : RankTwoIdeal K L p 0 // I.ideal.IsPrincipal} ≃ RankTwoIdeal K L p 0 :=
    { toFun := Subtype.val
      invFun := fun I ↦ ⟨I, isPrincipal_mainOrder_zero hdim p I.ideal⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [orderZeta_def, principalOrderZeta_def, ← e.tsum_eq]
  rfl

theorem summable_orderZeta_coeff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun k : ℕ ↦
      ((PowerSeries.coeff k (orderZetaSeries K L p n) : ℚ) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  let e := rankTwoSigmaAllEquiv hdim hp n
  have hsum : Summable fun x : (Σ k : ℕ, {I : RankTwoIdeal K L p n |
      idealIndex I = Nat.card 𝓀[K] ^ k}) ↦ (idealIndex x.2.1 : ℂ) ^ (-s) :=
    e.summable_iff.mpr (summable_orderZeta hdim hp n hs)
  refine hsum.sigma.congr fun k ↦ ?_
  have hterm (I : {I : RankTwoIdeal K L p n | idealIndex I = Nat.card 𝓀[K] ^ k}) :
      (idealIndex I.1 : ℂ) ^ (-s) = ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
    rw [I.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [hterm, tsum_const, nsmul_eq_mul, coeff_orderZetaSeries, Rat.cast_natCast]

theorem summable_principalOrderZeta_coeff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable fun k : ℕ ↦
      ((PowerSeries.coeff k (principalOrderZetaSeries K L p n) : ℚ) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  let e : (Σ k : ℕ, {I : RankTwoIdeal K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k}) ≃
      {I : RankTwoIdeal K L p n // I.ideal.IsPrincipal} :=
    Equiv.ofBijective (fun x ↦ ⟨x.2.1, x.2.2.1⟩)
      ⟨fun ⟨_, I₁, h₁⟩ ⟨_, I₂, h₂⟩ hI ↦ by
        have hII : I₁ = I₂ := congrArg Subtype.val hI
        have hk := Nat.pow_right_injective (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
          ((h₁.2 : _ = _).symm.trans (hII ▸ h₂.2))
        subst hk; subst hII; rfl,
      fun ⟨I, hP⟩ ↦ let ⟨k, hk⟩ := exists_idealIndex_eq_pow hdim hp I; ⟨⟨k, I, hP, hk⟩, rfl⟩⟩
  have hsum : Summable fun x : (Σ k : ℕ, {I : RankTwoIdeal K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k}) ↦
      (idealIndex x.2.1 : ℂ) ^ (-s) :=
    e.summable_iff.mpr (summable_principalOrderZeta hdim hp n hs)
  refine hsum.sigma.congr fun k ↦ ?_
  have hterm (I : {I : RankTwoIdeal K L p n |
      I.ideal.IsPrincipal ∧ idealIndex I = Nat.card 𝓀[K] ^ k}) :
      (idealIndex I.1 : ℂ) ^ (-s) = ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
    rw [I.2.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [hterm, tsum_const, nsmul_eq_mul, coeff_principalOrderZetaSeries, Rat.cast_natCast]

/-- Expansion of `orderZeta K L p n s` as a `tsum` in `q^{-s}` matching `orderZetaSeries`. -/
theorem orderZeta_eq_tsum_coeff (hdim : Module.finrank K L = 2) {p : 𝒪[K]}
    (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    orderZeta K L p n s =
      ∑' k : ℕ, ((PowerSeries.coeff k (orderZetaSeries K L p n) : ℚ) : ℂ) *
        ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
  let e := rankTwoSigmaAllEquiv hdim hp n
  have hsum : Summable fun x : (Σ k : ℕ, {I : RankTwoIdeal K L p n |
      idealIndex I = Nat.card 𝓀[K] ^ k}) ↦ (idealIndex x.2.1 : ℂ) ^ (-s) :=
    e.summable_iff.mpr (summable_orderZeta hdim hp n hs)
  rw [orderZeta_def, ← e.tsum_eq]
  change ∑' x : (Σ k : ℕ, {I : RankTwoIdeal K L p n | idealIndex I = Nat.card 𝓀[K] ^ k}),
      (idealIndex x.2.1 : ℂ) ^ (-s) = _
  rw [hsum.tsum_sigma' (fun k ↦
    have _ := finite_setOf_idealIndex_eq hdim hp n k; Summable.of_finite)]
  refine tsum_congr fun k ↦ ?_
  have hterm (I : {I : RankTwoIdeal K L p n | idealIndex I = Nat.card 𝓀[K] ^ k}) :
      (idealIndex I.1 : ℂ) ^ (-s) = ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ k := by
    rw [I.2, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  simp_rw [hterm, tsum_const, nsmul_eq_mul, coeff_orderZetaSeries, Rat.cast_natCast]

end ZetaSeriesEval

private lemma summable_and_tsum_X_mul {ζ : PowerSeries ℚ} {x : ℂ}
    (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) :
    Summable (fun k : ℕ ↦ ((PowerSeries.coeff k (PowerSeries.X * ζ) : ℚ) : ℂ) * x ^ k) ∧
      (∑' k : ℕ, ((PowerSeries.coeff k (PowerSeries.X * ζ) : ℚ) : ℂ) * x ^ k) =
        x * ∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k := by
  let g : ℕ → ℂ := fun k ↦ ((PowerSeries.coeff k (PowerSeries.X * ζ) : ℚ) : ℂ) * x ^ k
  have hg_succ : (fun k : ℕ ↦ g (k + 1)) =
      fun k : ℕ ↦ x * (((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) := by
    ext k; dsimp [g]; rw [ps_coeff_X_mul_succ, pow_succ']; ring
  have hg : Summable g := (summable_nat_add_iff 1).mp (hg_succ ▸ hζ.mul_left x)
  refine ⟨hg, ?_⟩
  rw [hg.tsum_eq_zero_add]
  have hg0 : g 0 = 0 := by simp [g, ps_coeff_X_mul_zero]
  rw [hg0, zero_add, hg_succ, tsum_mul_left]

private lemma summable_and_tsum_X_pow_mul {ζ : PowerSeries ℚ} {x : ℂ}
    (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) :
    ∀ m : ℕ,
      Summable (fun k : ℕ ↦ ((PowerSeries.coeff k (PowerSeries.X ^ m * ζ) : ℚ) : ℂ) * x ^ k) ∧
        (∑' k : ℕ, ((PowerSeries.coeff k (PowerSeries.X ^ m * ζ) : ℚ) : ℂ) * x ^ k) =
          x ^ m * ∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k
  | 0 => by simpa using hζ
  | m + 1 => by
    obtain ⟨hm, htsum⟩ := summable_and_tsum_X_pow_mul hζ m
    have hmul : PowerSeries.X ^ (m + 1) * ζ = PowerSeries.X * (PowerSeries.X ^ m * ζ) := by
      rw [pow_succ', mul_assoc]
    obtain ⟨h1, h2⟩ := summable_and_tsum_X_mul hm
    refine ⟨hmul ▸ h1, ?_⟩
    rw [hmul, h2, htsum, pow_succ', mul_assoc]

private lemma eval_mul_tsum_eq_eval_of_powerSeries_eq (V P : Polynomial ℚ) {ζ : PowerSeries ℚ}
    {x : ℂ} (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k)
    (heq : (V : PowerSeries ℚ) * ζ = (P : PowerSeries ℚ)) :
    (V.map (algebraMap ℚ ℂ)).eval x *
        (∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) =
      (P.map (algebraMap ℚ ℂ)).eval x := by
  let T (φ : PowerSeries ℚ) : ℂ := ∑' k : ℕ, ((PowerSeries.coeff k φ : ℚ) : ℂ) * x ^ k
  have hLHS : T ((V : PowerSeries ℚ) * ζ) = (V.map (algebraMap ℚ ℂ)).eval x * T ζ := by
    have hV : (V : PowerSeries ℚ) * ζ = ∑ i ∈ Finset.range (V.natDegree + 1),
        PowerSeries.C (V.coeff i) * (PowerSeries.X ^ i * ζ) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow V,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, mul_assoc]
    have hterm_sum : ∀ i ∈ Finset.range (V.natDegree + 1),
        Summable fun k : ℕ ↦
          ((PowerSeries.coeff k (PowerSeries.C (V.coeff i) * (PowerSeries.X ^ i * ζ)) : ℚ) : ℂ) *
            x ^ k := fun i _ ↦ by
      have hi := (summable_and_tsum_X_pow_mul hζ i).1
      simpa only [PowerSeries.coeff_C_mul, Rat.cast_mul, mul_assoc] using
        hi.mul_left ((V.coeff i : ℚ) : ℂ)
    have hcoeff_sum (k : ℕ) :
        ((PowerSeries.coeff k (∑ i ∈ Finset.range (V.natDegree + 1),
            PowerSeries.C (V.coeff i) * (PowerSeries.X ^ i * ζ)) : ℚ) : ℂ) * x ^ k =
          ∑ i ∈ Finset.range (V.natDegree + 1),
            ((PowerSeries.coeff k (PowerSeries.C (V.coeff i) *
              (PowerSeries.X ^ i * ζ)) : ℚ) : ℂ) * x ^ k := by
      rw [map_sum, Rat.cast_sum, Finset.sum_mul]
    rw [hV]
    change ∑' k : ℕ, ((PowerSeries.coeff k (∑ i ∈ Finset.range (V.natDegree + 1),
        PowerSeries.C (V.coeff i) * (PowerSeries.X ^ i * ζ)) : ℚ) : ℂ) * x ^ k = _
    simp_rw [hcoeff_sum]
    rw [Summable.tsum_finsetSum hterm_sum]
    have hterm_val : ∀ i ∈ Finset.range (V.natDegree + 1),
        (∑' k : ℕ, ((PowerSeries.coeff k (PowerSeries.C (V.coeff i) *
            (PowerSeries.X ^ i * ζ)) : ℚ) : ℂ) * x ^ k) =
          ((V.coeff i : ℚ) : ℂ) * x ^ i * T ζ := fun i _ ↦ by
      simp_rw [PowerSeries.coeff_C_mul, Rat.cast_mul, mul_assoc]
      rw [tsum_mul_left, (summable_and_tsum_X_pow_mul hζ i).2, ← mul_assoc]
    rw [Finset.sum_congr rfl hterm_val, ← Finset.sum_mul, Polynomial.eval_eq_sum_range]
    congr 1
    refine Finset.sum_congr (by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)])
      fun i _ ↦ ?_
    simp
  have hRHS : T (P : PowerSeries ℚ) = (P.map (algebraMap ℚ ℂ)).eval x := by
    have hfin : ∑' k : ℕ, ((PowerSeries.coeff k (P : PowerSeries ℚ) : ℚ) : ℂ) * x ^ k =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          ((PowerSeries.coeff k (P : PowerSeries ℚ) : ℚ) : ℂ) * x ^ k := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simpa [Finset.mem_range, not_lt] using hk)]
      simp
    change ∑' k : ℕ, ((PowerSeries.coeff k (P : PowerSeries ℚ) : ℚ) : ℂ) * x ^ k = _
    rw [hfin, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr (by rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)])
      fun k _ ↦ ?_
    simp
  rw [← hLHS, heq, hRHS]

private lemma eval_one_sub_X_mul_tsum (P : Polynomial ℚ) {ζ : PowerSeries ℚ} {x : ℂ}
    (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k)
    (heq : (1 - PowerSeries.X) * ζ = (P : PowerSeries ℚ)) :
    (1 - x) * (∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) =
      (P.map (algebraMap ℚ ℂ)).eval x := by
  have h := eval_mul_tsum_eq_eval_of_powerSeries_eq (1 - Polynomial.X) P hζ
    (by rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]; exact heq)
  simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] using h

private lemma eval_one_sub_X_sq_mul_tsum (P : Polynomial ℚ) {ζ : PowerSeries ℚ} {x : ℂ}
    (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k)
    (heq : (1 - PowerSeries.X ^ 2) * ζ = (P : PowerSeries ℚ)) :
    (1 - x ^ 2) * (∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) =
      (P.map (algebraMap ℚ ℂ)).eval x := by
  have h := eval_mul_tsum_eq_eval_of_powerSeries_eq (1 - Polynomial.X ^ 2) P hζ
    (by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      exact heq)
  simpa only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] using h

private lemma eval_one_sub_X_pow_two_mul_tsum (P : Polynomial ℚ) {ζ : PowerSeries ℚ} {x : ℂ}
    (hζ : Summable fun k : ℕ ↦ ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k)
    (heq : (1 - PowerSeries.X) ^ 2 * ζ = (P : PowerSeries ℚ)) :
    (1 - x) ^ 2 * (∑' k : ℕ, ((PowerSeries.coeff k ζ : ℚ) : ℂ) * x ^ k) =
      (P.map (algebraMap ℚ ℂ)).eval x := by
  have h := eval_mul_tsum_eq_eval_of_powerSeries_eq ((1 - Polynomial.X) ^ 2) P hζ
    (by
      rw [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      exact heq)
  simpa only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] using h

private lemma cpow_neg_two_mul {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (s : ℂ) :
    ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 = (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s)) := by
  have hq : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_residueField_pos K).ne'
  rw [sq, ← Complex.cpow_add _ _ hq, show -s + -s = -(2 * s) by ring]

section AnalyticCases

section FieldAnalytic

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

theorem ramified_principalOrderZeta_zero (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {s : ℂ}
    (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * principalOrderZeta K L p 0 s = 1 := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have h := eval_one_sub_X_mul_tsum 1 (summable_principalOrderZeta_coeff hdim hp 0 hs)
    (by simpa using ramified_principalOrderZetaSeries_zero hdim hram hp)
  rw [← principalOrderZeta_eq_tsum_coeff hdim hp 0 hs] at h
  simpa using h

theorem ramified_principalOrderZeta_of_pos (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * principalOrderZeta K L p n s =
      (((1 - Polynomial.X) * orderPolyR (Nat.card 𝓀[K]) (n - 1) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)).map
          (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have h := eval_one_sub_X_mul_tsum _ (summable_principalOrderZeta_coeff hdim hp n hs)
    (ramified_principalOrderZetaSeries_of_pos hdim hram hp hn)
  rwa [← principalOrderZeta_eq_tsum_coeff hdim hp n hs] at h

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, analytic ramified case)**:
for all `s : ℂ` with `0 < s.re`, `(1 - q^{-s}) ζ_{𝒪_n}(s) = R_n(q^{-s})`. -/
theorem ramified_orderZeta (hdim : Module.finrank K L = 2)
    (hram : TauCeti.IsTotallyRamified K L) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * orderZeta K L p n s =
      ((orderPolyR (Nat.card 𝓀[K]) n).map (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have h := eval_one_sub_X_mul_tsum (orderPolyR (Nat.card 𝓀[K]) n)
    (summable_orderZeta_coeff hdim hp n hs) (ramified_orderZetaSeries hdim hram hp n)
  rwa [← orderZeta_eq_tsum_coeff hdim hp n hs] at h

theorem unramified_principalOrderZeta (hdim : Module.finrank K L = 2)
    [TauCeti.IsUnramified K L] {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))) * principalOrderZeta K L p n s =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) - 1)) *
            Polynomial.X ^ (2 * k)) +
        (if n = 0 then 0
         else Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n))).map
          (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have h := eval_one_sub_X_sq_mul_tsum _ (summable_principalOrderZeta_coeff hdim hp n hs)
    (unramified_principalOrderZetaSeries hdim hp n)
  rwa [← principalOrderZeta_eq_tsum_coeff hdim hp n hs, cpow_neg_two_mul] at h

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, analytic unramified case)**:
for all `s : ℂ` with `0 < s.re`, `(1 - q^{-2s}) ζ_{𝒪_n}(s) = U_n(q^{-s})`. -/
theorem unramified_orderZeta (hdim : Module.finrank K L = 2) [TauCeti.IsUnramified K L]
    {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))) * orderZeta K L p n s =
      ((orderPolyU (Nat.card 𝓀[K]) n).map (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have : Module.Finite K L := TauCeti.finite_of_valuativeExtension K L
  have h := eval_one_sub_X_sq_mul_tsum (orderPolyU (Nat.card 𝓀[K]) n)
    (summable_orderZeta_coeff hdim hp n hs) (unramified_orderZetaSeries hdim hp n)
  rwa [← orderZeta_eq_tsum_coeff hdim hp n hs, cpow_neg_two_mul] at h

end FieldAnalytic

section IsFieldAnalytic

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L] [Module.Finite K L]

theorem ramified_principalOrderZeta_zero_of_isField (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * principalOrderZeta K L p 0 s = 1 := by
  let _ := hL.toField
  have h := eval_one_sub_X_mul_tsum 1 (summable_principalOrderZeta_coeff hdim hp 0 hs)
    (by simpa using ramified_principalOrderZetaSeries_zero_of_isField hdim hL hp hram)
  rw [← principalOrderZeta_eq_tsum_coeff hdim hp 0 hs] at h
  simpa using h

theorem ramified_principalOrderZeta_of_pos_of_isField (hdim : Module.finrank K L = 2)
    (hL : IsField L) {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * principalOrderZeta K L p n s =
      (((1 - Polynomial.X) * orderPolyR (Nat.card 𝓀[K]) (n - 1) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)).map
          (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  let _ := hL.toField
  have h := eval_one_sub_X_mul_tsum _ (summable_principalOrderZeta_coeff hdim hp n hs)
    (ramified_principalOrderZetaSeries_of_pos_of_isField hdim hL hp hram hn)
  rwa [← principalOrderZeta_eq_tsum_coeff hdim hp n hs] at h

theorem ramified_orderZeta_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L)
    {p : 𝒪[K]} (hp : Irreducible p)
    (hram : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsTotallyRamified K L) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * orderZeta K L p n s =
      ((orderPolyR (Nat.card 𝓀[K]) n).map (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  let _ := hL.toField
  have h := eval_one_sub_X_mul_tsum (orderPolyR (Nat.card 𝓀[K]) n)
    (summable_orderZeta_coeff hdim hp n hs) (ramified_orderZetaSeries_of_isField hdim hL hp hram n)
  rwa [← orderZeta_eq_tsum_coeff hdim hp n hs] at h

theorem unramified_principalOrderZeta_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L)
    {p : 𝒪[K]} (hp : Irreducible p)
    (hunr : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsUnramified K L) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))) * principalOrderZeta K L p n s =
      ((1 + (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) - 1)) *
            Polynomial.X ^ (2 * k)) +
        (if n = 0 then 0
         else Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n))).map
          (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  let _ := hL.toField
  have h := eval_one_sub_X_sq_mul_tsum _ (summable_principalOrderZeta_coeff hdim hp n hs)
    (unramified_principalOrderZetaSeries_of_isField hdim hL hp hunr n)
  rwa [← principalOrderZeta_eq_tsum_coeff hdim hp n hs, cpow_neg_two_mul] at h

theorem unramified_orderZeta_of_isField (hdim : Module.finrank K L = 2) (hL : IsField L)
    {p : 𝒪[K]} (hp : Irreducible p)
    (hunr : let _ := hL.toField; let _ := TauCeti.algebraicExtensionValuativeRel K L
      let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
      have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
      TauCeti.IsUnramified K L) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 * s))) * orderZeta K L p n s =
      ((orderPolyU (Nat.card 𝓀[K]) n).map (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  let _ := hL.toField
  have h := eval_one_sub_X_sq_mul_tsum (orderPolyU (Nat.card 𝓀[K]) n)
    (summable_orderZeta_coeff hdim hp n hs)
    (unramified_orderZetaSeries_of_isField hdim hL hp hunr n)
  rwa [← orderZeta_eq_tsum_coeff hdim hp n hs, cpow_neg_two_mul] at h

end IsFieldAnalytic

section SplitAnalytic

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CommRing L] [Algebra K L]

theorem split_principalOrderZeta_zero (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 * principalOrderZeta K L p 0 s = 1 := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  have h := eval_one_sub_X_pow_two_mul_tsum 1 (summable_principalOrderZeta_coeff hdim hp 0 hs)
    (by simpa using split_principalOrderZetaSeries_zero e hp)
  rw [← principalOrderZeta_eq_tsum_coeff hdim hp 0 hs] at h
  simpa using h

theorem split_principalOrderZeta_of_pos (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p)
    {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 * principalOrderZeta K L p n s =
      ((1 - 2 * Polynomial.X +
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ (k - 1) * ((Nat.card 𝓀[K] : ℚ) + 1)) *
            Polynomial.X ^ (2 * k)) -
        (∑ k ∈ Finset.Ico 1 n,
          Polynomial.C (2 * (Nat.card 𝓀[K] : ℚ) ^ k) * Polynomial.X ^ (2 * k + 1)) +
        Polynomial.C ((Nat.card 𝓀[K] : ℚ) ^ n) * Polynomial.X ^ (2 * n)).map
          (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  have h := eval_one_sub_X_pow_two_mul_tsum _ (summable_principalOrderZeta_coeff hdim hp n hs)
    (split_principalOrderZetaSeries_of_pos e hp hn)
  rwa [← principalOrderZeta_eq_tsum_coeff hdim hp n hs] at h

/-- **Theorem 2 (`\label{thm: polynomialvalues}`, analytic split case)**:
for all `s : ℂ` with `0 < s.re`, `(1 - q^{-s})^2 ζ_{𝒪_n}(s) = S_n(q^{-s})`. -/
theorem split_orderZeta (e : L ≃ₐ[K] K × K) {p : 𝒪[K]} (hp : Irreducible p) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 * orderZeta K L p n s =
      ((orderPolyS (Nat.card 𝓀[K]) n).map (algebraMap ℚ ℂ)).eval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  obtain ⟨_, _, hdim⟩ := split_algebra_props e
  have h := eval_one_sub_X_pow_two_mul_tsum (orderPolyS (Nat.card 𝓀[K]) n)
    (summable_orderZeta_coeff hdim hp n hs) (split_orderZetaSeries e hp n)
  rwa [← orderZeta_eq_tsum_coeff hdim hp n hs] at h

end SplitAnalytic

end AnalyticCases

end AnalyticTheorem2

end Papers.arxiv_2601_08365
