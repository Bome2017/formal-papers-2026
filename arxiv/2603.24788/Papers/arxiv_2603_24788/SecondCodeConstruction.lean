module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.BaseDegree
public import Papers.arxiv_2603_24788.PolytopeVolume
public import Papers.arxiv_2603_24788.AffineGroup
public import Papers.arxiv_2603_24788.AffineOrbitCode
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Second Algebraic Expander Code Instantiation

This module formalizes Section 5 (*Second Code Instantiation*) of Swastik Kopparty and Itzhak
Tamo, *Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Gauss-sum character estimate on multiplicative subgroups** (Lemma 5.7):
  `norm_sum_addChar_subgroup_le`, proving `‖∑ h : H, ψ (h.1 : K)‖ ≤ Real.sqrt (Fintype.card K)`
  for any subgroup `H ≤ Kˣ` and nontrivial additive character `ψ : AddChar K ℂ`.
- **Dirichlet primes and explicit ambient field** (`exists_infinite_primes_congr_one`,
  `SecondField p m := GaloisField p (2 * m * (m + 1))`, `secondSubfieldG`,
  `secondSubfieldBase`, `secondSubfieldS`, `secondSubgroupG`, `secondSubgroupH`):
  proving `annihilatorPoly (secondSubgroupG p m) = X ^ (p ^ m) - X`,
  `subfieldClosure_secondSubgroupH`, and Lemma 5.1 (`span_secondSubgroupG_eq`).

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open scoped BigOperators ENNReal
open Polynomial MeasureTheory

/-! ### 1. Gauss-Sum Bound for Multiplicative Subgroups (Lemma 5.7) -/

section GaussSubgroup

private lemma units_pow_eq_units_pow_of_modEq {M : Type*} [Monoid M] {u : M} {s a b : ℕ}
    (hus : u ^ s = 1) (hab : a ≡ b [MOD s]) : u ^ a = u ^ b := by
  have hmod : ∀ n : ℕ, u ^ n = u ^ (n % s) := fun n ↦ by
    calc u ^ n = u ^ (s * (n / s) + n % s) := by rw [Nat.div_add_mod]
      _ = (u ^ s) ^ (n / s) * u ^ (n % s) := by rw [pow_add, pow_mul]
      _ = u ^ (n % s) := by rw [hus, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

private lemma exists_mulChar_ker_eq_subgroup {K : Type*} [Field K] [Finite K]
    (H : Subgroup Kˣ) :
    ∃ χ : MulChar K ℂ,
      (∀ u : Kˣ, χ (u : K) = 1 ↔ u ∈ H) ∧
      (∀ u : Kˣ, (χ (u : K)) ^ Nat.card (Kˣ ⧸ H) = 1) ∧
      ∀ j : ℕ, 1 ≤ j → j < Nat.card (Kˣ ⧸ H) → χ ^ j ≠ 1 := by
  classical
  let Q := Kˣ ⧸ H
  let s : ℕ := Nat.card Q
  have hs_pos : 0 < s := Nat.card_pos
  have hs_ne : s ≠ 0 := Nat.ne_of_gt hs_pos
  have : IsCyclic Q := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective H)
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := Q)
  have hord : orderOf g₀ = s := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have hg₀s : g₀ ^ s = 1 := hord ▸ pow_orderOf_eq_one g₀
  have h_ex : ∀ q : Q, ∃ n : ℕ, g₀ ^ n = q := fun q ↦ by
    obtain ⟨m, rfl⟩ := hg₀ q
    dsimp only
    refine ⟨(m % (s : ℤ)).toNat, ?_⟩
    have hm_nonneg : 0 ≤ m % (s : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hs_ne)
    calc g₀ ^ (m % (s : ℤ)).toNat = g₀ ^ ((m % (s : ℤ)).toNat : ℤ) := (zpow_natCast _ _).symm
      _ = g₀ ^ (m % (s : ℤ)) := by rw [Int.toNat_of_nonneg hm_nonneg]
      _ = g₀ ^ (m - (s : ℤ) * (m / (s : ℤ))) := by rw [Int.emod_def]
      _ = g₀ ^ m * ((g₀ ^ s) ^ (m / (s : ℤ)))⁻¹ := by rw [zpow_sub, zpow_mul, zpow_natCast]
      _ = g₀ ^ m := by rw [hg₀s, one_zpow, inv_one, mul_one]
  let idx : Q → ℕ := fun q ↦ Nat.find (h_ex q)
  have hidx_spec : ∀ q : Q, g₀ ^ idx q = q := fun q ↦ Nat.find_spec (h_ex q)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / s)
  have hζ : IsPrimitiveRoot ζ s := Complex.isPrimitiveRoot_exp s hs_ne
  let uζ : ℂˣ := Units.mk0 ζ (hζ.ne_zero hs_ne)
  have huζs : uζ ^ s = 1 := Units.ext hζ.pow_eq_one
  let φQ : Q →* ℂˣ :=
    { toFun := fun q ↦ uζ ^ idx q
      map_one' := by
        have hmod : idx 1 ≡ 0 [MOD s] := by
          rw [← hord, ← pow_eq_pow_iff_modEq, hidx_spec 1, pow_zero]
        exact units_pow_eq_units_pow_of_modEq huζs hmod
      map_mul' := fun q₁ q₂ ↦ by
        have hmod : idx (q₁ * q₂) ≡ idx q₁ + idx q₂ [MOD s] := by
          rw [← hord, ← pow_eq_pow_iff_modEq, pow_add, hidx_spec, hidx_spec, hidx_spec]
        rw [← pow_add]
        exact units_pow_eq_units_pow_of_modEq huζs hmod }
  let φ : Kˣ →* ℂˣ := φQ.comp (QuotientGroup.mk' H)
  let χ : MulChar K ℂ := MulChar.equivToUnitHom.symm φ
  have hχ_coe : ∀ u : Kˣ, χ (u : K) = ζ ^ idx (QuotientGroup.mk' H u) := fun u ↦ by
    rw [MulChar.equivToUnitHom_symm_coe]; rfl
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro u
    rw [hχ_coe, hζ.pow_eq_one_iff_dvd]
    refine ⟨fun hdvd ↦ ?_, fun huH ↦ ?_⟩
    · have hq1 : QuotientGroup.mk' H u = 1 := by
        obtain ⟨k, hk⟩ := hdvd
        rw [← hidx_spec (QuotientGroup.mk' H u), hk, pow_mul, hg₀s, one_pow]
      exact (QuotientGroup.eq_one_iff u).mp hq1
    · have hq1 : QuotientGroup.mk' H u = 1 := (QuotientGroup.eq_one_iff u).mpr huH
      rw [← hord, ← Nat.modEq_zero_iff_dvd, ← pow_eq_pow_iff_modEq, hidx_spec, hq1, pow_zero]
  · intro u
    rw [hχ_coe, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro j hj1 hjs hχj
    obtain ⟨u₀, hu₀⟩ := QuotientGroup.mk'_surjective H g₀
    have h1 : (χ ^ j) (u₀ : K) = (1 : MulChar K ℂ) (u₀ : K) := by rw [hχj]
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hχ_coe, hu₀] at h1
    have hmod : idx g₀ ≡ 1 [MOD s] := by
      rw [← hord, ← pow_eq_pow_iff_modEq, hidx_spec g₀, pow_one]
    have hpow1 : (ζ ^ idx g₀) ^ j = ζ ^ j := by
      rw [← pow_mul]
      exact units_pow_eq_units_pow_of_modEq hζ.pow_eq_one (by simpa using hmod.mul_right j)
    rw [hpow1, hζ.pow_eq_one_iff_dvd] at h1
    exact Nat.not_dvd_of_pos_of_lt hj1 hjs h1

/-- Lemma 5.7: for any finite field `K`, any multiplicative subgroup `H ≤ Kˣ`,
and any nontrivial additive character `ψ : AddChar K ℂ` (`ψ ≠ 1`),
`‖∑ h : H, ψ (h.1 : K)‖ ≤ Real.sqrt (Fintype.card K)`. -/
theorem norm_sum_addChar_subgroup_le {K : Type*} [Field K] [Fintype K]
    (H : Subgroup Kˣ) [Fintype H] {ψ : AddChar K ℂ} (hψ : ψ ≠ 1) :
    ‖∑ h : H, ψ (h.1 : K)‖ ≤ Real.sqrt (Fintype.card K) := by
  classical
  let s : ℕ := Nat.card (Kˣ ⧸ H)
  have hs_pos : 0 < s := Nat.card_pos
  have hs_real_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  obtain ⟨χ, hχ_ker, hχ_pow, hχ_prim⟩ := exists_mulChar_ker_eq_subgroup H
  have hind : ∀ u : Kˣ,
      (∑ j ∈ Finset.range s, (χ ^ j) (u : K)) = if u ∈ H then (s : ℂ) else 0 := fun u ↦ by
    simp_rw [MulChar.pow_apply_coe]
    by_cases hu : u ∈ H
    · simp [hu, (hχ_ker u).mpr hu]
    · have hne1 : χ (u : K) ≠ 1 := fun h1 ↦ hu ((hχ_ker u).mp h1)
      rw [ite_eq_right (fun h ↦ (hu h).elim), geom_sum_eq hne1, hχ_pow u, sub_self, zero_div]
  have hsum_eq : (s : ℂ) * ∑ h : H, ψ (h.1 : K) = ∑ j ∈ Finset.range s, gaussSum (χ ^ j) ψ := by
    calc (s : ℂ) * ∑ h : H, ψ (h.1 : K)
        = ∑ u : Kˣ, (if u ∈ H then (s : ℂ) else 0) * ψ (u : K) := by
          rw [Finset.mul_sum]
          have hsub : ∑ h : H, (s : ℂ) * ψ (h.1 : K) =
              ∑ u ∈ Finset.univ.filter (· ∈ H), (s : ℂ) * ψ (u : K) :=
            (Finset.sum_subtype (Finset.univ.filter (· ∈ H)) (fun _ ↦ by simp)
              (fun u ↦ (s : ℂ) * ψ (u : K))).symm
          rw [hsub, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> ring
      _ = ∑ u : Kˣ, (∑ j ∈ Finset.range s, (χ ^ j) (u : K)) * ψ (u : K) :=
          Finset.sum_congr rfl fun u _ ↦ by rw [hind u]
      _ = ∑ j ∈ Finset.range s, ∑ u : Kˣ, (χ ^ j) (u : K) * ψ (u : K) := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range s, gaussSum (χ ^ j) ψ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gaussSum, Fintype.sum_eq_add_sum_compl (0 : K), (χ ^ j).map_zero, zero_mul,
            zero_add]
          exact Finset.sum_bij (s := Finset.univ) (t := ({0} : Finset K)ᶜ)
            (f := fun (u : Kˣ) ↦ (χ ^ j) (u : K) * ψ (u : K))
            (g := fun x : K ↦ (χ ^ j) x * ψ x)
            (fun (u : Kˣ) _ ↦ (u : K))
            (fun u _ ↦ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr u.ne_zero))
            (fun _ _ _ _ h ↦ Units.ext h)
            (fun x hx ↦ ⟨Units.mk0 x (Finset.notMem_singleton.mp (Finset.mem_compl.mp hx)),
              Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
  have hgauss_norm : ∀ j ∈ Finset.range (s - 1),
      ‖gaussSum (χ ^ (j + 1)) ψ‖ = Real.sqrt (Fintype.card K) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hχj : χ ^ (j + 1) ≠ 1 := hχ_prim (j + 1) (Nat.succ_pos j) (by omega)
    have hmul : gaussSum (χ ^ (j + 1)) ψ * star (gaussSum (χ ^ (j + 1)) ψ) =
        (Fintype.card K : ℂ) := by
      rw [star_gaussSum_eq]
      exact gaussSum_mul_gaussSum_eq_card hχj (AddChar.IsPrimitive.of_ne_one hψ)
    have hsq : ‖gaussSum (χ ^ (j + 1)) ψ‖ ^ 2 = (Fintype.card K : ℝ) := by
      have hn := congrArg norm hmul
      rw [norm_mul, norm_star, ← sq, Complex.norm_natCast] at hn; exact hn
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hq1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr Fintype.card_pos)
  have hbound : (s : ℝ) * ‖∑ h : H, ψ (h.1 : K)‖ ≤ (s : ℝ) * Real.sqrt (Fintype.card K) := by
    calc (s : ℝ) * ‖∑ h : H, ψ (h.1 : K)‖
        = ‖(s : ℂ) * ∑ h : H, ψ (h.1 : K)‖ := by rw [norm_mul, Complex.norm_natCast]
      _ = ‖∑ j ∈ Finset.range s, gaussSum (χ ^ j) ψ‖ := by rw [hsum_eq]
      _ = ‖gaussSum 1 ψ + ∑ j ∈ Finset.range (s - 1), gaussSum (χ ^ (j + 1)) ψ‖ := by
          have hs_eq : s = (s - 1) + 1 := by omega
          conv_lhs => rw [hs_eq, Finset.sum_range_succ', pow_zero, add_comm]
      _ ≤ ‖gaussSum 1 ψ‖ + ∑ j ∈ Finset.range (s - 1), ‖gaussSum (χ ^ (j + 1)) ψ‖ :=
          le_trans (norm_add_le _ _) (add_le_add_right (norm_sum_le _ _) _)
      _ = 1 + ((s - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
          rw [gaussSum_one_left hψ, norm_neg, norm_one, Finset.sum_congr rfl hgauss_norm,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ Real.sqrt (Fintype.card K) + ((s - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card K) := by
          linarith
      _ = (s : ℝ) * Real.sqrt (Fintype.card K) := by
          rw [Nat.cast_sub (Nat.one_le_of_lt hs_pos), Nat.cast_one]; ring
  exact (mul_le_mul_iff_of_pos_left hs_real_pos).mp hbound

end GaussSubgroup

/-! ### 2. Dirichlet Primes, Subfields, and Subgroups (Lemma 5.1) -/

section SecondInstantiationSubgroups

/-- Dirichlet's theorem specialization: for every integer `a ≥ 1`, there exist infinitely many
primes `p` with `a ∣ p - 1` (`p ≡ 1 [MOD a]`). -/
theorem exists_infinite_primes_congr_one {a : ℕ} (ha : 1 ≤ a) :
    {p : ℕ | p.Prime ∧ a ∣ p - 1}.Infinite := by
  refine (Nat.infinite_setOf_prime_add_mul ha (Nat.coprime_one_left a)).mono ?_
  rintro p ⟨hp, k, _, rfl⟩; exact ⟨hp, ⟨k, by omega⟩⟩

/-- The explicit ambient finite field `𝔽 = 𝔽_{p^{2m(m+1)}}` of Remark 5.2 (`GaloisField`). -/
def SecondField (p m : ℕ) [Fact p.Prime] : Type :=
  GaloisField p (2 * m * (m + 1))

noncomputable instance instFieldSecondField (p m : ℕ) [Fact p.Prime] :
    Field (SecondField p m) :=
  inferInstanceAs (Field (GaloisField p (2 * m * (m + 1))))

instance instFiniteSecondField (p m : ℕ) [Fact p.Prime] : Finite (SecondField p m) :=
  inferInstanceAs (Finite (GaloisField p (2 * m * (m + 1))))

noncomputable instance instFintypeSecondField (p m : ℕ) [Fact p.Prime] :
    Fintype (SecondField p m) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqSecondField (p m : ℕ) [Fact p.Prime] :
    DecidableEq (SecondField p m) :=
  Classical.decEq _

instance instCharPSecondField (p m : ℕ) [Fact p.Prime] : CharP (SecondField p m) p :=
  inferInstanceAs (CharP (GaloisField p (2 * m * (m + 1))) p)

noncomputable instance instAlgebraZModSecondField (p m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (SecondField p m) :=
  inferInstanceAs (Algebra (ZMod p) (GaloisField p (2 * m * (m + 1))))

/-- The subfield `𝔽_{p^m}` inside `SecondField p m = 𝔽_{p^{2m(m+1)}}`. -/
noncomputable def secondSubfieldG (p m : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (SecondField p m) :=
  IntermediateField.frobeniusPow (ZMod p) (SecondField p m) m

/-- Definitional unfolding of `secondSubfieldG`. -/
theorem secondSubfieldG_def (p m : ℕ) [Fact p.Prime] :
    secondSubfieldG p m = IntermediateField.frobeniusPow (ZMod p) (SecondField p m) m := (rfl)

/-- Membership characterization for `secondSubfieldG`. -/
@[simp]
theorem mem_secondSubfieldG {p m : ℕ} [Fact p.Prime] {x : SecondField p m} :
    x ∈ secondSubfieldG p m ↔ x ^ p ^ m = x := by
  rw [secondSubfieldG_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- The base subfield `𝔽_{p^{m+1}}` inside `SecondField p m = 𝔽_{p^{2m(m+1)}}`. -/
noncomputable def secondSubfieldBase (p m : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (SecondField p m) :=
  IntermediateField.frobeniusPow (ZMod p) (SecondField p m) (m + 1)

/-- Definitional unfolding of `secondSubfieldBase`. -/
theorem secondSubfieldBase_def (p m : ℕ) [Fact p.Prime] :
    secondSubfieldBase p m = IntermediateField.frobeniusPow (ZMod p) (SecondField p m) (m + 1) :=
  (rfl)

/-- Membership characterization for `secondSubfieldBase`. -/
@[simp]
theorem mem_secondSubfieldBase {p m : ℕ} [Fact p.Prime] {x : SecondField p m} :
    x ∈ secondSubfieldBase p m ↔ x ^ p ^ (m + 1) = x := by
  rw [secondSubfieldBase_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- The composite subfield `S = 𝔽_{p^{m(m+1)}}` inside `SecondField p m = 𝔽_{p^{2m(m+1)}}`. -/
noncomputable def secondSubfieldS (p m : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (SecondField p m) :=
  IntermediateField.frobeniusPow (ZMod p) (SecondField p m) (m * (m + 1))

/-- Definitional unfolding of `secondSubfieldS`. -/
theorem secondSubfieldS_def (p m : ℕ) [Fact p.Prime] :
    secondSubfieldS p m =
      IntermediateField.frobeniusPow (ZMod p) (SecondField p m) (m * (m + 1)) := (rfl)

/-- Membership characterization for `secondSubfieldS`. -/
@[simp]
theorem mem_secondSubfieldS {p m : ℕ} [Fact p.Prime] {x : SecondField p m} :
    x ∈ secondSubfieldS p m ↔ x ^ p ^ (m * (m + 1)) = x := by
  rw [secondSubfieldS_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- The additive subgroup `G = 𝔽_{p^m} ≤ (SecondField p m, +)`. -/
noncomputable def secondSubgroupG (p m : ℕ) [Fact p.Prime] :
    AddSubgroup (SecondField p m) :=
  (secondSubfieldG p m).toSubfield.toAddSubgroup

/-- Definitional unfolding of `secondSubgroupG`. -/
theorem secondSubgroupG_def (p m : ℕ) [Fact p.Prime] :
    secondSubgroupG p m = (secondSubfieldG p m).toSubfield.toAddSubgroup := (rfl)

/-- Membership characterization for `secondSubgroupG`. -/
@[simp]
theorem mem_secondSubgroupG {p m : ℕ} [Fact p.Prime] {x : SecondField p m} :
    x ∈ secondSubgroupG p m ↔ x ^ p ^ m = x :=
  mem_secondSubfieldG

/-- The multiplicative subgroup `H ≤ (SecondField p m)ˣ` of order `(p ^ (m + 1) - 1) / a`
inside `(𝔽_{p^{m+1}})ˣ`. -/
noncomputable def secondSubgroupH (p m a : ℕ) [Fact p.Prime] :
    Subgroup (SecondField p m)ˣ where
  carrier := { u | (u : SecondField p m) ∈ secondSubfieldBase p m ∧
    u ^ ((p ^ (m + 1) - 1) / a) = 1 }
  mul_mem' {u v} hu hv :=
    ⟨(secondSubfieldBase p m).mul_mem hu.1 hv.1, by rw [mul_pow, hu.2, hv.2, mul_one]⟩
  one_mem' := ⟨(secondSubfieldBase p m).one_mem, one_pow _⟩
  inv_mem' {u} hu :=
    ⟨by rw [Units.val_inv_eq_inv_val]; exact (secondSubfieldBase p m).inv_mem hu.1,
      by rw [inv_pow, hu.2, inv_one]⟩

/-- Membership characterization for `secondSubgroupH`. -/
@[simp]
theorem mem_secondSubgroupH {p m a : ℕ} [Fact p.Prime] {u : (SecondField p m)ˣ} :
    u ∈ secondSubgroupH p m a ↔
      (u : SecondField p m) ∈ secondSubfieldBase p m ∧ u ^ ((p ^ (m + 1) - 1) / a) = 1 :=
  Iff.rfl

/-- Extension degree `[SecondField p m : ZMod p] = 2 * m * (m + 1)`. -/
theorem finrank_secondField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Module.finrank (ZMod p) (SecondField p m) = 2 * m * (m + 1) := by
  have hpow : p ^ Module.finrank (ZMod p) (SecondField p m) = p ^ (2 * m * (m + 1)) := by
    rw [FiniteField.pow_finrank_eq_natCard p (SecondField p m)]
    change Nat.card (GaloisField p (2 * m * (m + 1))) = _
    exact GaloisField.card p (2 * m * (m + 1)) (by positivity)
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow

/-- Cardinality of `SecondField p m` is `p ^ (2 * m * (m + 1))`. -/
theorem card_secondField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (SecondField p m) = p ^ (2 * m * (m + 1)) := by
  change Nat.card (GaloisField p (2 * m * (m + 1))) = p ^ (2 * m * (m + 1))
  exact GaloisField.card p (2 * m * (m + 1)) (by positivity)

/-- Cardinality of `secondSubgroupG p m` is `p ^ m`. -/
theorem card_secondSubgroupG (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (secondSubgroupG p m) = p ^ m := by
  have hdvd : m ∣ Module.finrank (ZMod p) (SecondField p m) := by
    rw [finrank_secondField p m hm]; exact ⟨2 * (m + 1), by ring⟩
  let e : secondSubgroupG p m ≃ secondSubfieldG p m :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, secondSubfieldG_def,
    IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- Cardinality of `secondSubfieldBase p m` is `p ^ (m + 1)`. -/
theorem card_secondSubfieldBase (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (secondSubfieldBase p m) = p ^ (m + 1) := by
  have hdvd : m + 1 ∣ Module.finrank (ZMod p) (SecondField p m) := by
    rw [finrank_secondField p m hm]; exact ⟨2 * m, by ring⟩
  rw [secondSubfieldBase_def, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- Cardinality of `secondSubfieldS p m` is `p ^ (m * (m + 1))`. -/
theorem card_secondSubfieldS (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (secondSubfieldS p m) = p ^ (m * (m + 1)) := by
  have hdvd : m * (m + 1) ∣ Module.finrank (ZMod p) (SecondField p m) := by
    rw [finrank_secondField p m hm]; exact ⟨2, by ring⟩
  rw [secondSubfieldS_def, IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]

/-- The annihilator polynomial of `G = 𝔽_{p^m}` (`1 ≤ m`) is `X ^ (p ^ m) - X`. -/
theorem annihilatorPoly_secondSubgroupG (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    annihilatorPoly (secondSubgroupG p m) = X ^ (p ^ m) - X := by
  classical
  have hp : p.Prime := Fact.out
  have hpm_gt : 1 < p ^ m := Nat.one_lt_pow (Nat.ne_of_gt hm) hp.one_lt
  have hdegX : (X : (SecondField p m)[X]).degree <
      (X ^ (p ^ m) : (SecondField p m)[X]).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hpm_gt
  have hmon_rhs : (X ^ (p ^ m) - X : (SecondField p m)[X]).Monic :=
    (Polynomial.monic_X_pow (p ^ m)).sub_of_left hdegX
  have hdvd : annihilatorPoly (secondSubgroupG p m) ∣ X ^ (p ^ m) - X := by
    rw [annihilatorPoly_def]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro u _ v _ huv
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id huv
    · intro u hu
      rw [Set.mem_toFinset, SetLike.mem_coe, mem_secondSubgroupG] at hu
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, hu, sub_self]
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (monic_annihilatorPoly _) hmon_rhs hdvd ?_).symm
  rw [natDegree_annihilatorPoly, ← Nat.card_eq_fintype_card, card_secondSubgroupG p m hm,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hpm_gt),
    Polynomial.natDegree_X_pow]

private lemma card_torsion_eq_of_isCyclic {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    {d : ℕ} (hd : d ∣ Fintype.card C) :
    Nat.card { v : C // v ^ d = 1 } = d := by
  let N := Fintype.card C
  have hN_pos : 0 < N := Fintype.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN_pos
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := C)
  have hord : orderOf g₀ = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, Nat.card_eq_fintype_card]
  have hg₀N : g₀ ^ N = 1 := hord ▸ pow_orderOf_eq_one g₀
  let q := N / d
  have hqd : q * d = N := Nat.div_mul_cancel hd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hN_pos hd) hd_pos
  let g₁ := g₀ ^ q
  have hord₁ : orderOf g₁ = d := by
    rw [orderOf_pow g₀, hord, Nat.gcd_eq_right ⟨d, hqd.symm⟩, ← hqd,
      Nat.mul_div_cancel_left d hq_pos]
  have hmem : ∀ v : C, v ^ d = 1 ↔ v ∈ Subgroup.zpowers g₁ := fun v ↦ by
    refine ⟨fun hvd ↦ ?_, fun hv ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := hg₀ v
      dsimp only at hvd ⊢
      let k := (m % (N : ℤ)).toNat
      have hm_nonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hN_pos.ne')
      have hv_eq : g₀ ^ m = g₀ ^ k := by
        calc g₀ ^ m = g₀ ^ (m - (N : ℤ) * (m / (N : ℤ))) * (g₀ ^ N) ^ (m / (N : ℤ)) := by
              rw [← zpow_natCast, ← zpow_mul, ← zpow_add, sub_add_cancel]
          _ = g₀ ^ (m % (N : ℤ)) := by rw [hg₀N, one_zpow, mul_one, ← Int.emod_def]
          _ = g₀ ^ (k : ℤ) := by rw [Int.toNat_of_nonneg hm_nonneg]
          _ = g₀ ^ k := zpow_natCast g₀ k
      rw [hv_eq, ← pow_mul] at hvd
      have hNdvd : N ∣ k * d := by rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hvd
      rw [← hqd] at hNdvd
      obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right hd_pos hNdvd
      refine ⟨(r : ℤ), ?_⟩
      dsimp only; rw [zpow_natCast, ← pow_mul, ← hr, ← hv_eq]
    · obtain ⟨r, rfl⟩ := hv
      dsimp only
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, hqd, hg₀N,
        one_zpow]
  have heq : (Subgroup.zpowers g₁ : Set C) = { v : C | v ^ d = 1 } := by
    ext v; exact (hmem v).symm
  have hcard_eq : Nat.card (Subgroup.zpowers g₁) = Nat.card { v : C // v ^ d = 1 } :=
    congrArg (fun S : Set C ↦ Nat.card S) heq
  rw [← hcard_eq, Nat.card_zpowers, hord₁]

/-- Cardinality of `secondSubgroupH p m a` equals `(p ^ (m + 1) - 1) / a` when `1 ≤ m` and
`a ∣ p - 1`. -/
theorem card_secondSubgroupH (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1) :
    Nat.card (secondSubgroupH p m a) = (p ^ (m + 1) - 1) / a := by
  classical
  let _ : Fintype (secondSubfieldBase p m) := Fintype.ofFinite (secondSubfieldBase p m)
  have hdvd_N : a ∣ p ^ (m + 1) - 1 := dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1))
  have hdvd_d : (p ^ (m + 1) - 1) / a ∣ Fintype.card (secondSubfieldBase p m)ˣ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, card_secondSubfieldBase p m hm]
    exact Nat.div_dvd_of_dvd hdvd_N
  let d := (p ^ (m + 1) - 1) / a
  let e : secondSubgroupH p m a ≃ { v : (secondSubfieldBase p m)ˣ // v ^ d = 1 } :=
    { toFun := fun u ↦
        ⟨Units.mk0 ⟨(u.1 : SecondField p m), u.2.1⟩
          (Subtype.ext_iff.not.mpr u.1.ne_zero), by ext; exact congrArg Units.val u.2.2⟩
      invFun := fun v ↦
        ⟨Units.map (secondSubfieldBase p m).subtype.toMonoidHom v.1, v.1.1.2, by
          ext; exact congrArg (fun w : (secondSubfieldBase p m)ˣ ↦ (w.1 : SecondField p m)) v.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Nat.card_congr e, card_torsion_eq_of_isCyclic hdvd_d]

/-- `Nat.card (secondSubgroupH p m a) * a = p ^ (m + 1) - 1` when `1 ≤ m` and `a ∣ p - 1`. -/
theorem card_secondSubgroupH_mul (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1) :
    Nat.card (secondSubgroupH p m a) * a = p ^ (m + 1) - 1 := by
  rw [card_secondSubgroupH p m a hm hap]
  exact Nat.div_mul_cancel (dvd_trans hap (Nat.sub_one_dvd_pow_sub_one p (m + 1)))

/-- For `1 ≤ m`, `0 < a`, and `a ∣ p - 1`, `p ^ m < Nat.card (secondSubgroupH p m a)`. -/
theorem pow_lt_card_secondSubgroupH (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (ha : 0 < a)
    (hap : a ∣ p - 1) :
    p ^ m < Nat.card (secondSubgroupH p m a) := by
  have hp : p.Prime := Fact.out
  have ha_le : a ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hap
  have hgeom : (∑ j ∈ Finset.range (m + 1), p ^ j) * (p - 1) = p ^ (m + 1) - 1 := by
    have h := geom_sum_mul_add (p - 1) (m + 1)
    have hsub1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
    rw [hsub1] at h; omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hsum_gt : p ^ (k + 1) < ∑ j ∈ Finset.range (k + 1 + 1), p ^ j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : 1 ≤ p ^ 0 + ∑ x ∈ Finset.range k, p ^ (x + 1) := by simp
    omega
  have hmul_lt : (p ^ (k + 1) + 1) * a ≤ Nat.card (secondSubgroupH p (k + 1) a) * a := by
    calc (p ^ (k + 1) + 1) * a ≤ (∑ j ∈ Finset.range (k + 1 + 1), p ^ j) * (p - 1) :=
          Nat.mul_le_mul hsum_gt ha_le
      _ = p ^ (k + 1 + 1) - 1 := hgeom
      _ = Nat.card (secondSubgroupH p (k + 1) a) * a :=
          (card_secondSubgroupH_mul p (k + 1) a hm hap).symm
  have hlt := Nat.le_of_mul_le_mul_right hmul_lt ha
  omega

/-- The subfield generated over `𝔽_p` by `H = secondSubgroupH p m a` equals `𝔽_{p^{m+1}}`. -/
theorem subfieldClosure_secondSubgroupH (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (ha : 0 < a)
    (hap : a ∣ p - 1) :
    Subfield.closure (Set.image Units.val (secondSubgroupH p m a : Set (SecondField p m)ˣ)) =
      (secondSubfieldBase p m).toSubfield := by
  classical
  have hp : p.Prime := Fact.out
  let S_H : Set (SecondField p m) :=
    Set.image Units.val (secondSubgroupH p m a : Set (SecondField p m)ˣ)
  let E : IntermediateField (ZMod p) (SecondField p m) := IntermediateField.adjoin (ZMod p) S_H
  have hE_le : E ≤ secondSubfieldBase p m :=
    IntermediateField.adjoin_le_iff.mpr fun x ⟨u, hu, hux⟩ ↦ hux ▸ hu.1
  have hcard_le : Nat.card (secondSubgroupH p m a) ≤ Nat.card E := by
    let f : secondSubgroupH p m a → E := fun u ↦
      ⟨(u.1 : SecondField p m), IntermediateField.subset_adjoin (ZMod p) S_H ⟨u.1, u.2, rfl⟩⟩
    exact Nat.card_le_card_of_injective f fun u₁ u₂ h ↦
      Subtype.ext (Units.ext (congrArg Subtype.val h))
  have hcard_E : Nat.card E = p ^ Module.finrank (ZMod p) E := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hfin_lt : m < Module.finrank (ZMod p) E := by
    have hpow_lt : p ^ m < p ^ Module.finrank (ZMod p) E := by
      rw [← hcard_E]
      exact lt_of_lt_of_le (pow_lt_card_secondSubgroupH p m a hm ha hap) hcard_le
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow_lt
  have hdvd_base : m + 1 ∣ Module.finrank (ZMod p) (SecondField p m) := by
    rw [finrank_secondField p m hm]; exact ⟨2 * m, by ring⟩
  have hfinB : Module.finrank (ZMod p) (secondSubfieldBase p m) = m + 1 := by
    rw [secondSubfieldBase_def, IntermediateField.finrank_frobeniusPow_of_dvd hdvd_base]
  have hfin_dvd : Module.finrank (ZMod p) E ∣ m + 1 := by
    have hd := (IntermediateField.le_iff_finrank_dvd E (secondSubfieldBase p m)).mp hE_le
    rwa [hfinB] at hd
  have hfin_eq : Module.finrank (ZMod p) E = Module.finrank (ZMod p) (secondSubfieldBase p m) := by
    rw [hfinB]
    have hle : Module.finrank (ZMod p) E ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hfin_dvd
    omega
  have hE_eq : E = secondSubfieldBase p m :=
    (IntermediateField.eq_iff_finrank_eq E (secondSubfieldBase p m)).mpr hfin_eq
  let F_H : IntermediateField (ZMod p) (SecondField p m) :=
    { carrier := (Subfield.closure S_H : Set (SecondField p m))
      mul_mem' := fun hx hy ↦ (Subfield.closure S_H).mul_mem hx hy
      one_mem' := (Subfield.closure S_H).one_mem
      add_mem' := fun hx hy ↦ (Subfield.closure S_H).add_mem hx hy
      zero_mem' := (Subfield.closure S_H).zero_mem
      inv_mem' := fun {x} hx ↦ (Subfield.closure S_H).inv_mem hx
      algebraMap_mem' := fun z ↦ by
        have hz : algebraMap (ZMod p) (SecondField p m) z =
            ((ZMod.val z : ℕ) : SecondField p m) := by
          rw [← map_natCast (algebraMap (ZMod p) (SecondField p m)), ZMod.natCast_zmod_val]
        rw [hz]; exact natCast_mem (Subfield.closure S_H) (ZMod.val z) }
  refine Subfield.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxE : x ∈ E :=
      (Subfield.closure_le.mpr fun y hy ↦ IntermediateField.subset_adjoin (ZMod p) S_H hy) hx
    rwa [hE_eq] at hxE
  · rw [← hE_eq] at hx
    exact (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ Subfield.subset_closure hy : E ≤ F_H) hx

/-- Lemma 5.1: for `1 ≤ m`, the `𝔽_{p^{m+1}}`-linear span of `G = 𝔽_{p^m}` inside
`SecondField p m = 𝔽_{p^{2m(m+1)}}` equals `S = 𝔽_{p^{m(m+1)}}`. -/
theorem span_secondSubgroupG_eq (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    (Submodule.span (secondSubfieldBase p m).toSubfield
      (secondSubgroupG p m : Set (SecondField p m)) : Set (SecondField p m)) =
      (secondSubfieldS p m : Set (SecondField p m)) := by
  let K₀ := (secondSubfieldBase p m).toSubfield
  let W : Submodule K₀ (SecondField p m) :=
    Submodule.span K₀ (secondSubgroupG p m : Set (SecondField p m))
  have hG_le_S : secondSubfieldG p m ≤ secondSubfieldS p m :=
    IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_right m (m + 1))
  have hB_le_S : secondSubfieldBase p m ≤ secondSubfieldS p m :=
    IntermediateField.frobeniusPow_le_of_dvd (dvd_mul_left (m + 1) m)
  have hW_sub_S :
      (W : Set (SecondField p m)) ⊆ (secondSubfieldS p m : Set (SecondField p m)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hG_le_S hy
    | zero => exact (secondSubfieldS p m).zero_mem
    | add y z _ _ hy hz => exact (secondSubfieldS p m).add_mem hy hz
    | smul b y _ hy => exact (secondSubfieldS p m).mul_mem (hB_le_S b.2) hy
  have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    have hG_mul : ∀ g ∈ secondSubgroupG p m, ∀ y ∈ W, g * y ∈ W := fun g hg y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem g' hg' =>
        exact Submodule.subset_span
          (show g * g' ∈ (secondSubgroupG p m : Set _) from (secondSubfieldG p m).mul_mem hg hg')
      | zero => have h0 : g * (0 : SecondField p m) = 0 := mul_zero g; rw [h0]; exact W.zero_mem
      | add y₁ y₂ _ _ hy₁ hy₂ =>
        have hadd : g * (y₁ + y₂) = g * y₁ + g * y₂ := mul_add g y₁ y₂
        rw [hadd]; exact W.add_mem hy₁ hy₂
      | smul b y₁ _ hy₁ =>
        have hsmul : g * (b • y₁) = b • (g * y₁) := by
          change g * ((b : SecondField p m) * y₁) = (b : SecondField p m) * (g * y₁); ring
        rw [hsmul]; exact W.smul_mem b hy₁
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem g hg => exact hG_mul g hg y hy
    | zero => have h0 : (0 : SecondField p m) * y = 0 := zero_mul y; rw [h0]; exact W.zero_mem
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      have hadd : (x₁ + x₂) * y = x₁ * y + x₂ * y := add_mul x₁ x₂ y
      rw [hadd]; exact W.add_mem hx₁ hx₂
    | smul b x₁ _ hx₁ =>
      have hsmul : (b • x₁) * y = b • (x₁ * y) := by
        change ((b : SecondField p m) * x₁) * y = (b : SecondField p m) * (x₁ * y); ring
      rw [hsmul]; exact W.smul_mem b hx₁
  have hW_one : (1 : SecondField p m) ∈ W :=
    Submodule.subset_span
      (show (1 : SecondField p m) ∈ (secondSubgroupG p m : Set _) from
        (secondSubfieldG p m).one_mem)
  have hW_pow : ∀ x ∈ W, ∀ n : ℕ, x ^ n ∈ W := fun x hx n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact hW_one
    | succ n ih => rw [pow_succ]; exact hW_mul _ ih x hx
  have hW_inv : ∀ x ∈ W, x⁻¹ ∈ W := fun x hx ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact W.zero_mem
    · let q := Fintype.card (SecondField p m)
      have hq2 : 2 ≤ q := by have := Fintype.one_lt_card (α := SecondField p m); omega
      have hq_sub : q - 2 + 1 = q - 1 := by omega
      have hpow : x ^ (q - 2) = x⁻¹ := by
        rw [← mul_left_inj' hx0, ← pow_succ, hq_sub,
          FiniteField.pow_card_sub_one_eq_one x hx0, inv_mul_cancel₀ hx0]
      rw [← hpow]; exact hW_pow x hx (q - 2)
  let E_W : IntermediateField (ZMod p) (SecondField p m) :=
    { carrier := (W : Set (SecondField p m))
      mul_mem' := fun {x y} hx hy ↦ hW_mul x hx y hy
      one_mem' := hW_one
      add_mem' := fun {x y} hx hy ↦ W.add_mem hx hy
      zero_mem' := W.zero_mem
      inv_mem' := fun {x} hx ↦ hW_inv x hx
      algebraMap_mem' := fun z ↦ by
        have hz : algebraMap (ZMod p) (SecondField p m) z = (z.val : SecondField p m) := by
          rw [← map_natCast (algebraMap (ZMod p) (SecondField p m)), ZMod.natCast_zmod_val]
        rw [hz]
        have hnat : ∀ n : ℕ, (n : SecondField p m) ∈ W := fun n ↦ by
          induction n with
          | zero => simp [W.zero_mem]
          | succ n ih => push_cast; exact W.add_mem ih hW_one
        exact hnat z.val }
  have hG_le_EW : secondSubfieldG p m ≤ E_W := fun g hg ↦
    Submodule.subset_span (show g ∈ (secondSubgroupG p m : Set _) from hg)
  have hB_le_EW : secondSubfieldBase p m ≤ E_W := fun b hb ↦ by
    change b ∈ W
    have hb1 : (⟨b, hb⟩ : K₀) • (1 : SecondField p m) ∈ W := W.smul_mem ⟨b, hb⟩ hW_one
    change b * (1 : SecondField p m) ∈ W at hb1
    rwa [mul_one] at hb1
  have hsup_eq_S : secondSubfieldG p m ⊔ secondSubfieldBase p m = secondSubfieldS p m := by
    rw [IntermediateField.eq_iff_finrank_eq, IntermediateField.finrank_sup_eq_lcm]
    have hdvdG : m ∣ Module.finrank (ZMod p) (SecondField p m) := by
      rw [finrank_secondField p m hm]; exact ⟨2 * (m + 1), by ring⟩
    have hdvdB : m + 1 ∣ Module.finrank (ZMod p) (SecondField p m) := by
      rw [finrank_secondField p m hm]; exact ⟨2 * m, by ring⟩
    have hdvdS : m * (m + 1) ∣ Module.finrank (ZMod p) (SecondField p m) := by
      rw [finrank_secondField p m hm]; exact ⟨2, by ring⟩
    rw [secondSubfieldG_def, secondSubfieldBase_def, secondSubfieldS_def,
      IntermediateField.finrank_frobeniusPow_of_dvd hdvdG,
      IntermediateField.finrank_frobeniusPow_of_dvd hdvdB,
      IntermediateField.finrank_frobeniusPow_of_dvd hdvdS,
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)).lcm_eq_mul]
  refine Set.Subset.antisymm hW_sub_S ?_
  rw [← hsup_eq_S]; exact sup_le hG_le_EW hB_le_EW

/-- `|S| * |H| ≤ |SecondField p m|` when `1 ≤ m` and `a ∣ p - 1`. -/
theorem card_secondField_ge (p m a : ℕ) [Fact p.Prime] (hm : 1 ≤ m) (hap : a ∣ p - 1) :
    Nat.card (secondSubfieldS p m) * Nat.card (secondSubgroupH p m a) ≤
      Nat.card (SecondField p m) := by
  have hp : p.Prime := Fact.out
  rw [card_secondSubfieldS p m hm, card_secondSubgroupH p m a hm hap, card_secondField p m hm]
  have hH_le : (p ^ (m + 1) - 1) / a ≤ p ^ (m + 1) :=
    le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
  have hexp : m * (m + 1) + (m + 1) ≤ 2 * m * (m + 1) := by nlinarith
  calc p ^ (m * (m + 1)) * ((p ^ (m + 1) - 1) / a)
      ≤ p ^ (m * (m + 1)) * p ^ (m + 1) := Nat.mul_le_mul_left _ hH_le
    _ = p ^ (m * (m + 1) + (m + 1)) := (pow_add _ _ _).symm
    _ ≤ p ^ (2 * m * (m + 1)) := Nat.pow_le_pow_right hp.pos hexp

end SecondInstantiationSubgroups


end Papers.arxiv_2603_24788

end
