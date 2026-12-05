module

/- Source paper attribution (adapted work):
Mabud Ali Sarkar, "On the Image of the p-adic Logarithm on Annuli of Principal Units",
arXiv:2601.18187v1 (2026-01-26), https://arxiv.org/abs/2601.18187.
Copyright (c) 2026 Mabud Ali Sarkar (retained under CC BY 4.0).
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Source material is provided without warranties (CC BY 4.0 Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint.
Distributed without endorsement by the original creator. -/

public import PaperLib.NumberTheory.LocalField.CyclotomicRamification
public import PaperLib.NumberTheory.LocalField.PrincipalLogarithm
public import Papers.arxiv_2601_18187.DeepUnitLog
public import Papers.arxiv_2601_18187.QuadraticLogExpansion

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Inductive $\pi$-adic Digit Determination for Principal-Unit Logarithm Preimages

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
the convergent $\pi$-adic digit-series principal-unit builders and Appendix Lemma  from
Mabud Ali Sarkar, *On the Image of the $p$-adic Logarithm on Annuli of Principal Units*
(`main.tex`, lines 237–325, `arXiv:2601.18187v1`).

Let $p$ be a prime, $K = \mathbb{Q}_p(\zeta_p)$ with ring of integers $\mathcal{O}_K$, maximal
ideal $\mathfrak{m}_K$, and uniformizer $\pi \in \mathcal{O}_K$. Every digit sequence
$a : \mathbb{N} \to \mathrm{Fin}\, p$ with $a_0 = 1$ yields a convergent series
$1 + \sum_{n \ge 1} a_n \pi^n$ defining a principal unit `principalUnitOfDigits` in $U(K, 1)$
whose $\pi$-adic digits recover $a_n$. Given $y \in \mathfrak{m}_K^2$ and a prescribed first digit
$d_1 \in \mathrm{Fin}\, p$, the partial sums $S_N = 1 + \sum_{n=1}^N a_n \pi^n$ ($N \ge 2$) satisfy
$\log_p(S_{N+1}) \equiv \log_p(S_N) + a_{N+1} \pi^{N+1} \pmod{\mathfrak{m}_K^{N+2}}$, uniquely
determining each successive digit $a_{N+1}$ so that $\log_p(S_{N+1}) \equiv y
\pmod{\mathfrak{m}_K^{N+2}}$.
Passing to the limit $N \to \infty$ by continuity of $\log_p$ yields a unique digit sequence $a$
with $a_0 = 1$, $a_1 = d_1$, and $\log_p(1 + \sum_{n \ge 1} a_n \pi^n) = y$; taking $d_1 = 1$ gives
a preimage in $U(K, 1) \setminus U(K, 2)$.

## Main declarations

* `Papers.arxiv_2601_18187.coe_tsum_natCast_mul_pow`,
  `Papers.arxiv_2601_18187.principalUnitOfDigits`,
  `Papers.arxiv_2601_18187.coe_principalUnitOfDigits`,
  `Papers.arxiv_2601_18187.padicDigit_principalUnitOfDigits`: convergent $\pi$-adic digit-series
  coercion to $K$, principal-unit builder into $U(K, 1)$, evaluation in $K$, and digit extraction.
* `Papers.arxiv_2601_18187.log_partialSum_succ_sub_mem_maximalIdeal_pow`,
  `Papers.arxiv_2601_18187.existsUnique_next_digit_partialSum_log_congr`,
  `Papers.arxiv_2601_18187.existsUnique_padicDigits_log_eq_of_digit_one`,
  `Papers.arxiv_2601_18187.exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq`:
  partial-sum logarithm approximation, unique inductive digit step, unique convergent preimage
  series with prescribed $a_1$, and annulus preimage existence in $U(K, 1) \setminus U(K, 2)$
  (Appendix Lemma ).

## Source correspondence

* `main.tex` (`arXiv:2601.18187v1`, Appendix Lemma ,
  `L237–L325`):
  - `Papers.arxiv_2601_18187.coe_tsum_natCast_mul_pow`,
    `Papers.arxiv_2601_18187.principalUnitOfDigits`,
    `Papers.arxiv_2601_18187.coe_principalUnitOfDigits`,
    `Papers.arxiv_2601_18187.padicDigit_principalUnitOfDigits`,
    `Papers.arxiv_2601_18187.log_partialSum_succ_sub_mem_maximalIdeal_pow`,
    `Papers.arxiv_2601_18187.existsUnique_next_digit_partialSum_log_congr`,
    `Papers.arxiv_2601_18187.existsUnique_padicDigits_log_eq_of_digit_one`,
    `Papers.arxiv_2601_18187.exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace TauCeti
open scoped Nat

/-! ### 1. Convergent `π`-adic digit-series principal-unit builders -/

section DigitSeriesBuilders

/-- Coercion from `𝒪[K]` to `K` commutes with convergent `π`-adic digit series
`∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n`. -/
theorem coe_tsum_natCast_mul_pow {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} {π : 𝒪[K]}
    (hπ : Irreducible π) (c : ℕ → Fin p) :
    (∑' n, ((c n : ℕ) : K) * (π : K) ^ n) = ((∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) : K) := by
  have hs : HasSum (fun n ↦ ((c n : ℕ) : K) * (π : K) ^ n)
      ((∑' n, ((c n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) : K) := by
    simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow,
      Subring.coe_natCast] using (summable_natCast_mul_pow hπ c).hasSum.map
      (Subring.subtype 𝒪[K]) continuous_subtype_val
  exact hs.tsum_eq

private lemma residue_tsum_eq_one_of_zero_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] {π : 𝒪[K]}
    (hπ : Irreducible π) {a : ℕ → Fin p} (ha0 : a 0 = 1) :
    residue 𝒪[K] (∑' n, ((a n : ℕ) : 𝒪[K]) * π ^ n) = 1 := by
  rw [residue_tsum_natCast_mul_pow hπ a, ha0,
    show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt, Nat.cast_one]

private lemma unitFiltrationOne_of_residue_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {x : 𝒪[K]}
    (hx : residue 𝒪[K] x = 1) :
    IsUnit x ∧ ∃ u : unitFiltration K 1, ((u : Kˣ) : K) = (x : K) := by
  have hx_unit : IsUnit x :=
    (IsLocalRing.residue_ne_zero_iff_isUnit x).mp (by rw [hx]; exact one_ne_zero)
  let uK : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) hx_unit.unit
  have huK : uK ∈ unitFiltration K 1 :=
    (mem_unitFiltration_one_iff_residue_eq_one hx_unit.unit).mpr
      (by simpa [IsUnit.unit_spec] using hx)
  exact ⟨hx_unit, ⟨uK, huK⟩, by simp [uK, IsUnit.unit_spec]⟩

/-- The principal unit `1 + ∑_{n ≥ 1} a_n π^n ∈ U(K, 1)` determined by a digit sequence
`a : ℕ → Fin p` with `a 0 = 1`. -/
noncomputable def principalUnitOfDigits {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hcard : Nat.card 𝓀[K] = p) {π : 𝒪[K]} (hπ : Irreducible π) {a : ℕ → Fin p}
    (ha0 : a 0 = 1) : unitFiltration K 1 :=
  let hx := unitFiltrationOne_of_residue_eq_one
    (residue_tsum_eq_one_of_zero_eq_one hπ ha0)
  have _ : Nat.card 𝓀[K] = p := hcard
  hx.2.choose

/-- Coercion of `principalUnitOfDigits hcard hπ ha0` into `K` equals the convergent `π`-adic
digit series `∑' n, ((a n : ℕ) : K) * (π : K) ^ n`. -/
@[simp]
theorem coe_principalUnitOfDigits {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hcard : Nat.card 𝓀[K] = p) {π : 𝒪[K]} (hπ : Irreducible π) {a : ℕ → Fin p}
    (ha0 : a 0 = 1) :
    ((principalUnitOfDigits hcard hπ ha0 : Kˣ) : K) =
      ∑' n, ((a n : ℕ) : K) * (π : K) ^ n := by
  rw [principalUnitOfDigits, (unitFiltrationOne_of_residue_eq_one
    (residue_tsum_eq_one_of_zero_eq_one hπ ha0)).2.choose_spec, coe_tsum_natCast_mul_pow hπ]

/-- Extracting the `n`-th `π`-adic digit of `principalUnitOfDigits hcard hπ ha0` recovers
`a n`. -/
@[simp]
theorem padicDigit_principalUnitOfDigits {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hcard : Nat.card 𝓀[K] = p) {π : 𝒪[K]} (hπ : Irreducible π) {a : ℕ → Fin p}
    (ha0 : a 0 = 1) (n : ℕ) :
    padicDigit hcard hπ n
      ((unitFiltrationToIntegerUnits 1 (principalUnitOfDigits hcard hπ ha0) : 𝒪[K]ˣ) : 𝒪[K]) =
      a n := by
  have hO : ((unitFiltrationToIntegerUnits 1 (principalUnitOfDigits hcard hπ ha0) : 𝒪[K]ˣ) :
      𝒪[K]) = ∑' m, ((a m : ℕ) : 𝒪[K]) * π ^ m := Subtype.ext <| by
    rw [coe_unitFiltrationToIntegerUnits, coe_principalUnitOfDigits, coe_tsum_natCast_mul_pow hπ]
  rw [hO, padicDigit_tsum_natCast_mul_pow]

end DigitSeriesBuilders

/-! ### 2. Inductive determination of `π`-adic digits (Appendix Lemma `A1`) -/

section InductiveDigits

private lemma isUnit_partialSum_of_zero_eq_one {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]}
    (hπ : Irreducible π) (a : ℕ → Fin p) (ha0 : a 0 = 1) (M : ℕ) :
    let S : 𝒪[K] := ∑ n ∈ Finset.range (M + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n
    residue 𝒪[K] S = 1 ∧ IsUnit S ∧ ∃ u : unitFiltration K 1, ((u : Kˣ) : K) = (S : K) := by
  have hp : p.Prime := Fact.out
  let S : 𝒪[K] := ∑ n ∈ Finset.range (M + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n
  have hresπ : residue 𝒪[K] π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)
  have hresS : residue 𝒪[K] S = 1 := by
    have hsplit : S = ((a 0 : ℕ) : 𝒪[K]) +
        ∑ k ∈ Finset.range M, ((a (k + 1) : ℕ) : 𝒪[K]) * π ^ (k + 1) := by
      simp [S, Finset.sum_range_succ', add_comm]
    rw [hsplit, map_add, ha0, show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt hp.one_lt,
      Nat.cast_one, map_one, map_sum, Finset.sum_eq_zero (fun k _ ↦ by simp [hresπ]), add_zero]
  obtain ⟨hu, u, hu_coe⟩ := unitFiltrationOne_of_residue_eq_one hresS
  exact ⟨hresS, hu, u, hu_coe⟩

private lemma log_partialSum_succ_sub_mem_of_residue_eq_one {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {π : 𝒪[K]} (hπ : Irreducible π) {N : ℕ} (hN : 1 ≤ N) {S : 𝒪[K]}
    (hSres : residue 𝒪[K] S = 1) (d : Fin p) :
    let S' : 𝒪[K] := S + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1)
    residue 𝒪[K] S' = 1 ∧ IsUnit S' ∧
    ∃ z ∈ 𝓂[K] ^ (N + 2),
      (z : K) = NormedSpace.log (S' : K) -
        (NormedSpace.log (S : K) + ((d : ℕ) : K) * (π : K) ^ (N + 1)) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  have hp : p.Prime := Fact.out
  let S' : 𝒪[K] := S + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1)
  have hresπ : residue 𝒪[K] π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)
  have hS'res : residue 𝒪[K] S' = 1 := by simp [S', hresπ, hSres]
  obtain ⟨hS_unit, uS, huS⟩ := unitFiltrationOne_of_residue_eq_one hSres
  obtain ⟨hS'_unit, _, _⟩ := unitFiltrationOne_of_residue_eq_one hS'res
  let u₀ : 𝒪[K] := ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) * ((hS_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K])
  have hu₀_mem : u₀ ∈ 𝓂[K] ^ (N + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) (N + 1)))
  have hres_1u : residue 𝒪[K] (1 + u₀) = 1 := by
    rw [map_add, map_one, (IsLocalRing.residue_eq_zero_iff u₀).mpr
      (Ideal.pow_le_self (Nat.succ_ne_zero N) hu₀_mem), add_zero]
  obtain ⟨_, u1u, hu1u⟩ := unitFiltrationOne_of_residue_eq_one hres_1u
  have hS'_fac : S' = S * (1 + u₀) := by
    calc S' = S + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) * (S * ((hS_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) := by
          rw [inv_unit_mul_self_eq_one hS_unit, mul_one]
      _ = S * (1 + u₀) := by simp only [u₀]; ring
  have hlog_mul : NormedSpace.log (S' : K) = NormedSpace.log (S : K) +
      NormedSpace.log ((1 + u₀ : 𝒪[K]) : K) := by
    have hS'_coe : (S' : K) = ((uS : Kˣ) : K) * ((u1u : Kˣ) : K) := by
      rw [huS, hu1u, ← Subring.coe_mul, hS'_fac]
    rw [hS'_coe, log_mul_of_mem_unitFiltration_one p uS.2 u1u.2, huS, hu1u]
  let f : ℕ → K := fun k ↦ (-1 : K) ^ (k + 1) / (k : K) * (u₀ : K) ^ k
  have hf : HasSum f (NormedSpace.log ((1 + u₀ : 𝒪[K]) : K)) := by
    simpa [f, hu1u] using hasSum_log_of_mem_unitFiltration_one p u1u.2
  let g : ℕ → K := Function.update f 1 0
  have hg : HasSum g (NormedSpace.log ((1 + u₀ : 𝒪[K]) : K) - (u₀ : K)) := by
    have hf1 : f 1 = (u₀ : K) := by simp [f]
    simpa [hf1, sub_eq_add_neg, add_comm] using hf.update 1 0
  have hu₀_val : valuation K (u₀ : K) ≤ valuation K (π : K) ^ (N + 1) :=
    (Set.ext_iff.mp (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) (N + 1)) u₀).mp
      hu₀_mem
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  obtain ⟨z1, hz1, hz1_eq⟩ := exists_mem_maximalIdeal_pow_of_hasSum hπ (k := N + 2) (by omega)
    hg fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [g, f]
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp [g]
        · dsimp only [g]
          rw [Function.update_of_ne hk1]
          have := FinitePadicExtension.charZero K p
          have hkK : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk0
          have hcancel : f k * (k : K) = (-1 : K) ^ (k + 1) * (u₀ : K) ^ k := by
            dsimp only [f]; field_simp
          have hv1 : (p - 1) * padicValNat p k + 1 ≤ k := by
            have hm : p * padicValNat p k ≤ k := by
              simpa only [Nat.padicValNat_def] using mul_multiplicity_le (p := p) (n := k)
            rw [Nat.sub_one_mul]
            rcases Nat.eq_zero_or_pos (padicValNat p k) with h0 | h0
            · simp [h0]; omega
            · omega
          have hexp : absoluteRamificationIndex K p * padicValNat p k + (N + 2) ≤
              k * (N + 1) := by
            rw [absoluteRamificationIndex_cyclotomic_prime p K]
            have : 2 ≤ k := by omega
            nlinarith
          rw [← mul_le_mul_iff_left₀
              (pow_pos hγ0 (absoluteRamificationIndex K p * padicValNat p k))]
          nth_rw 1 [← valuation_natCast_eq_pow_mul_padicValNat p hπ hk0]
          rw [← map_mul, hcancel, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
            map_pow, ← pow_add, add_comm (N + 2)]
          calc valuation K (u₀ : K) ^ k
              ≤ (valuation K (π : K) ^ (N + 1)) ^ k := pow_le_pow_left₀ zero_le hu₀_val k
            _ = valuation K (π : K) ^ (k * (N + 1)) := by rw [← pow_mul, mul_comm]
            _ ≤ valuation K (π : K) ^ (absoluteRamificationIndex K p * padicValNat p k +
                  (N + 2)) :=
                pow_le_pow_right_of_le_one' hγ1.le hexp
  have hSinv_mem : ((hS_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1 ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one]
    have hres_mul := congrArg (residue 𝒪[K]) (inv_unit_mul_self_eq_one hS_unit)
    rw [map_mul, hSres, one_mul, map_one] at hres_mul
    rw [hres_mul, sub_self]
  let z2 : 𝒪[K] := ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) * (((hS_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) - 1)
  have hz2_mem : z2 ∈ 𝓂[K] ^ (N + 2) := by
    simpa [z2, pow_succ] using Ideal.mul_mem_mul (Ideal.mul_mem_left (𝓂[K] ^ (N + 1))
      ((d : ℕ) : 𝒪[K]) (Ideal.pow_mem_pow
        (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) (N + 1))) hSinv_mem
  refine ⟨hS'res, hS'_unit, z1 + z2, (𝓂[K] ^ (N + 2)).add_mem hz1 hz2_mem, ?_⟩
  have hS'_coe : ((S : K) + ((d : ℕ) : K) * (π : K) ^ (N + 1)) = (S' : K) := by
    push_cast [S']; rfl
  change ((z1 + z2 : 𝒪[K]) : K) =
    NormedSpace.log ((S : K) + ((d : ℕ) : K) * (π : K) ^ (N + 1)) -
      (NormedSpace.log (S : K) + ((d : ℕ) : K) * (π : K) ^ (N + 1))
  rw [hS'_coe, hlog_mul]
  have hz1' : (z1 : K) = NormedSpace.log ((1 + u₀ : 𝒪[K]) : K) - (u₀ : K) := hz1_eq
  push_cast [z2]
  rw [hz1']
  push_cast [u₀]
  ring

/-- **Partial-sum approximation step:** for `a : ℕ → Fin p` with `a 0 = 1` and `N ≥ 2`, the
partial sums `S N` and `S (N + 1)` are units in `𝒪[K]` and
`log (S (N + 1)) ≡ log (S N) + a (N + 1) * π ^ (N + 1) (mod 𝓂[K] ^ (N + 2))`. -/
theorem log_partialSum_succ_sub_mem_maximalIdeal_pow (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]}
    (hπ : Irreducible π) (a : ℕ → Fin p) (ha0 : a 0 = 1) {N : ℕ} (hN : 2 ≤ N) :
    let S : ℕ → 𝒪[K] := fun M ↦ ∑ n ∈ Finset.range (M + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n
    IsUnit (S N) ∧ IsUnit (S (N + 1)) ∧
    ∃ z ∈ 𝓂[K] ^ (N + 2),
      (z : K) = NormedSpace.log (S (N + 1) : K) -
        (NormedSpace.log (S N : K) + ((a (N + 1) : ℕ) : K) * (π : K) ^ (N + 1)) := by
  let S : ℕ → 𝒪[K] := fun M ↦ ∑ n ∈ Finset.range (M + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n
  have hSN := isUnit_partialSum_of_zero_eq_one hπ a ha0 N
  have hSsucc := log_partialSum_succ_sub_mem_of_residue_eq_one hπ (by omega : 1 ≤ N) hSN.1
    (a (N + 1))
  have hS_eq : S (N + 1) = S N + ((a (N + 1) : ℕ) : 𝒪[K]) * π ^ (N + 1) :=
    Finset.sum_range_succ _ (N + 1)
  rw [← hS_eq] at hSsucc
  exact ⟨hSN.2.1, hSsucc.2.1, hSsucc.2.2⟩

private lemma existsUnique_next_digit_of_residue_eq_one {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {π : 𝒪[K]} (hπ : Irreducible π) {y : 𝒪[K]} {N : ℕ} (hN : 1 ≤ N) {S : 𝒪[K]}
    (hSres : residue 𝒪[K] S = 1)
    (hmatch : ∃ z ∈ 𝓂[K] ^ (N + 1), (z : K) = NormedSpace.log (S : K) - (y : K)) :
    ∃! d : Fin p, ∃ z ∈ 𝓂[K] ^ (N + 2),
      (z : K) = NormedSpace.log ((S : K) + ((d : ℕ) : K) * (π : K) ^ (N + 1)) - (y : K) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hcard := natCard_residueField_cyclotomic_prime p K
  obtain ⟨z0, hz0, hz0_eq⟩ := hmatch
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp
    (Ideal.span_singleton_pow π (N + 1) ▸ hπ.maximalIdeal_eq ▸ hz0)
  let c : Fin p := padicDigitZero hcard w
  let d : Fin p := -c
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero (by
    have : ((d + c : Fin p) : ℕ) = 0 := by simp [d]
    simpa [Fin.val_add] using this)
  have hdc_mem : ((d : ℕ) : 𝒪[K]) + ((c : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    have heq : ((d : ℕ) : 𝒪[K]) + ((c : ℕ) : 𝒪[K]) = (p : 𝒪[K]) * (m : 𝒪[K]) := by
      simpa using congrArg (Nat.cast : ℕ → 𝒪[K]) hm
    rw [heq]; exact Ideal.mul_mem_right _ _ (residuePrime_mem_maximalIdeal K p)
  have hwd_mem : w + ((d : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    rw [show w + ((d : ℕ) : 𝒪[K]) = (w - ((c : ℕ) : 𝒪[K])) +
      (((d : ℕ) : 𝒪[K]) + ((c : ℕ) : 𝒪[K])) from by ring]
    exact 𝓂[K].add_mem (sub_padicDigitZero_mem_maximalIdeal hcard w) hdc_mem
  have hz0_d_mem : z0 + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) ∈ 𝓂[K] ^ (N + 2) := by
    rw [show z0 + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) = π ^ (N + 1) * (w + ((d : ℕ) : 𝒪[K])) from by
      rw [hw]; ring, show N + 2 = (N + 1) + 1 from rfl, pow_succ]
    exact Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) (N + 1)) hwd_mem
  obtain ⟨zstep, hzstep, hzstep_eq⟩ :=
    (log_partialSum_succ_sub_mem_of_residue_eq_one hπ hN hSres d).2.2
  refine ⟨d, ⟨zstep + (z0 + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1)),
    (𝓂[K] ^ (N + 2)).add_mem hzstep hz0_d_mem, ?_⟩, fun d' hd' ↦ ?_⟩
  · push_cast at hzstep_eq ⊢; rw [hzstep_eq, hz0_eq]; ring
  · obtain ⟨z', hz', hz'_eq⟩ := hd'
    obtain ⟨zstep', hzstep', hzstep'_eq⟩ :=
      (log_partialSum_succ_sub_mem_of_residue_eq_one hπ hN hSres d').2.2
    have hdiff_eq : ((((d : ℕ) : 𝒪[K]) - ((d' : ℕ) : 𝒪[K])) * π ^ (N + 1) : K) =
        (((z0 + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) + zstep' - z') : 𝒪[K]) : K) := by
      push_cast; rw [hz0_eq, hzstep'_eq, hz'_eq]; push_cast; ring
    have hO : (((d : ℕ) : 𝒪[K]) - ((d' : ℕ) : 𝒪[K])) * π ^ (N + 1) =
        z0 + ((d : ℕ) : 𝒪[K]) * π ^ (N + 1) + zstep' - z' :=
      Subtype.coe_injective (by simpa using hdiff_eq)
    have hdiff_mem : (((d : ℕ) : 𝒪[K]) - ((d' : ℕ) : 𝒪[K])) * π ^ (N + 1) ∈ 𝓂[K] ^ (N + 2) := by
      rw [hO]
      exact (𝓂[K] ^ (N + 2)).sub_mem ((𝓂[K] ^ (N + 2)).add_mem hz0_d_mem hzstep') hz'
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      show N + 2 = (N + 1) + 1 from rfl, pow_succ] at hdiff_mem
    have hdiff_m : ((d : ℕ) : 𝒪[K]) - ((d' : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
      exact (mul_dvd_mul_iff_right (pow_ne_zero (N + 1) hπ.ne_zero)).mp
        (by simpa [mul_comm] using hdiff_mem)
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_natCast, map_natCast, sub_eq_zero]
      at hdiff_m
    rw [← map_natCast (zmodEquivResidueField hcard),
      ← map_natCast (zmodEquivResidueField hcard)] at hdiff_m
    have hval := congrArg ZMod.val ((zmodEquivResidueField hcard).injective hdiff_m.symm)
    rw [ZMod.val_natCast_of_lt d'.isLt, ZMod.val_natCast_of_lt d.isLt] at hval
    exact Fin.ext hval

/-- **Unique inductive digit step:** for `N ≥ 2`, given partial digits `a 0, ..., a N` with
`a 0 = 1` matching `y` modulo `𝓂[K] ^ (N + 1)`, there exists a unique `d : Fin p` making the
`(N + 1)`-st partial sum satisfy `log (S (N + 1)) - y ∈ 𝓂[K] ^ (N + 2)`. -/
theorem existsUnique_next_digit_partialSum_log_congr (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]}
    (hπ : Irreducible π) {y : 𝒪[K]} {N : ℕ} (hN : 2 ≤ N)
    (a : ℕ → Fin p) (ha0 : a 0 = 1)
    (hmatch : ∃ z ∈ 𝓂[K] ^ (N + 1),
      (z : K) = NormedSpace.log ((∑ n ∈ Finset.range (N + 1),
        ((a n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) : K) - (y : K)) :
    ∃! d : Fin p, ∃ z ∈ 𝓂[K] ^ (N + 2),
      (z : K) = NormedSpace.log ((∑ n ∈ Finset.range (N + 2),
        ((Function.update a (N + 1) d n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) : K) - (y : K) := by
  have hSN := isUnit_partialSum_of_zero_eq_one hπ a ha0 N
  obtain ⟨d, hd, huniq⟩ := existsUnique_next_digit_of_residue_eq_one (p := p) hπ (by omega : 1 ≤ N)
    hSN.1 hmatch
  have hsum (d' : Fin p) : (∑ n ∈ Finset.range (N + 2),
      ((Function.update a (N + 1) d' n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) =
      (∑ n ∈ Finset.range (N + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n) +
        ((d' : ℕ) : 𝒪[K]) * π ^ (N + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun n hn ↦ by
        rw [Function.update_of_ne (Finset.mem_range.mp hn).ne]
    · simp
  refine ⟨d, ?_, fun d' hd' ↦ huniq d' ?_⟩
  · simpa [hsum d] using hd
  · simpa [hsum d'] using hd'

private noncomputable def digitPartialSeq (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]}
    (hπ : Irreducible π) (y : 𝒪[K]) (d₁ : Fin p) : ℕ → Fin p × 𝒪[K]
  | 0 => (1, 1)
  | 1 => (d₁, 1 + ((d₁ : ℕ) : 𝒪[K]) * π)
  | N + 2 =>
      let S := (digitPartialSeq p hπ y d₁ (N + 1)).2
      let d : Fin p := by
        classical
        exact if h : residue 𝒪[K] S = 1 ∧
            ∃ z ∈ 𝓂[K] ^ (N + 2), (z : K) = NormedSpace.log (S : K) - (y : K) then
          (existsUnique_next_digit_of_residue_eq_one (p := p) hπ (by omega : 1 ≤ N + 1)
            h.1 h.2).choose
        else 0
      (d, S + ((d : ℕ) : 𝒪[K]) * π ^ (N + 2))

private lemma digitPartialSeq_spec {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]}
    (hπ : Irreducible π) {y : 𝒪[K]} (hy : y ∈ 𝓂[K] ^ 2) (d₁ : Fin p) (N : ℕ) :
    let a : ℕ → Fin p := fun n ↦ (digitPartialSeq p hπ y d₁ n).1
    (digitPartialSeq p hπ y d₁ N).2 = ∑ n ∈ Finset.range (N + 1), ((a n : ℕ) : 𝒪[K]) * π ^ n ∧
    residue 𝒪[K] (digitPartialSeq p hπ y d₁ N).2 = 1 ∧
    (1 ≤ N → ∃ z ∈ 𝓂[K] ^ (N + 1),
      (z : K) = NormedSpace.log ((digitPartialSeq p hπ y d₁ N).2 : K) - (y : K)) := by
  have hp : p.Prime := Fact.out
  induction N with
  | zero =>
    exact ⟨by simp [digitPartialSeq, Nat.mod_eq_of_lt hp.one_lt], by simp [digitPartialSeq],
      fun h ↦ absurd h (by omega)⟩
  | succ N ih =>
    rcases eq_or_ne N 0 with rfl | hN0
    · refine ⟨by simp [digitPartialSeq, Finset.sum_range_succ, Nat.mod_eq_of_lt hp.one_lt],
          ?_, fun _ ↦ ?_⟩
      · have hresπ : residue 𝒪[K] π = 0 :=
          (IsLocalRing.residue_eq_zero_iff π).mpr
            ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)
        simp [digitPartialSeq, hresπ]
      · let b : ℕ → Fin p := fun n ↦ if n = 0 then 1 else d₁
        have hb1 : ((1 + ((d₁ : ℕ) : 𝒪[K]) * π : 𝒪[K]) : K) =
            ((∑ n ∈ Finset.range 2, ((b n : ℕ) : 𝒪[K]) * π ^ n : 𝒪[K]) : K) := by
          simp [b, Finset.sum_range_succ, Nat.mod_eq_of_lt hp.one_lt]
        obtain ⟨u1, hu1_coe⟩ := (isUnit_partialSum_of_zero_eq_one hπ b rfl 1).2.2
        obtain ⟨z1, hz1, hz1_eq⟩ := log_unitFiltration_one_mem_maximalIdeal_sq p K u1.2
        refine ⟨z1 - y, (𝓂[K] ^ 2).sub_mem hz1 hy, ?_⟩
        dsimp only [digitPartialSeq]
        push_cast
        rw [hz1_eq, hu1_coe, ← hb1]
        push_cast; rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      obtain ⟨ih_sum, ih_res, ih_match⟩ := ih
      have hchoose : (digitPartialSeq p hπ y d₁ (k + 2)).2 =
          (digitPartialSeq p hπ y d₁ (k + 1)).2 +
            (((digitPartialSeq p hπ y d₁ (k + 2)).1 : ℕ) : 𝒪[K]) * π ^ (k + 2) := rfl
      have hresπ : residue 𝒪[K] π = 0 :=
        (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit)
      have hSres : residue 𝒪[K] (digitPartialSeq p hπ y d₁ (k + 2)).2 = 1 := by
        rw [hchoose, map_add, ih_res, map_mul, map_pow, hresπ, zero_pow (by omega), mul_zero,
          add_zero]
      have hd_spec : ∃ z ∈ 𝓂[K] ^ (k + 3),
          (z : K) = NormedSpace.log ((digitPartialSeq p hπ y d₁ (k + 2)).2 : K) - (y : K) := by
        classical
        have hcond : residue 𝒪[K] (digitPartialSeq p hπ y d₁ (k + 1)).2 = 1 ∧
            ∃ z ∈ 𝓂[K] ^ (k + 2),
              (z : K) = NormedSpace.log ((digitPartialSeq p hπ y d₁ (k + 1)).2 : K) - (y : K) :=
          ⟨ih_res, ih_match (by omega)⟩
        have hd_eq : (digitPartialSeq p hπ y d₁ (k + 2)).1 =
            (existsUnique_next_digit_of_residue_eq_one (p := p) hπ (by omega : 1 ≤ k + 1)
              hcond.1 hcond.2).choose := by simp [digitPartialSeq, hcond]
        have hchosen := (existsUnique_next_digit_of_residue_eq_one (p := p) hπ
          (by omega : 1 ≤ k + 1) hcond.1 hcond.2).choose_spec.1
        rw [← hd_eq] at hchosen
        exact hchosen
      refine ⟨?_, hSres, fun _ ↦ hd_spec⟩
      rw [hchoose, ih_sum, show k.succ + 1 + 1 = (k + 2) + 1 from by omega,
        Finset.sum_range_succ _ (k + 2)]

/-- **Unique `π`-adic series with prescribed `a₁`:** for every prime `p`, every uniformizer `π`
of `K = ℚ_[p](ζ_p)`, every `y ∈ 𝓂[K] ^ 2`, and every `d₁ : Fin p`, there is a unique digit
sequence `a : ℕ → Fin p` with `a 0 = 1`, `a 1 = d₁`, and
`NormedSpace.log (∑' n, ((a n : ℕ) : K) * (π : K) ^ n) = (y : K)`. -/
theorem existsUnique_padicDigits_log_eq_of_digit_one (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]}
    (hπ : Irreducible π) {y : 𝒪[K]} (hy : y ∈ 𝓂[K] ^ 2) (d₁ : Fin p) :
    ∃! a : ℕ → Fin p, a 0 = 1 ∧ a 1 = d₁ ∧
      NormedSpace.log (∑' n, ((a n : ℕ) : K) * (π : K) ^ n) = (y : K) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  have hcard := natCard_residueField_cyclotomic_prime p K
  let a : ℕ → Fin p := fun n ↦ (digitPartialSeq p hπ y d₁ n).1
  have ha0 : a 0 = 1 := rfl
  let uA := principalUnitOfDigits hcard hπ ha0
  let S : ℕ → 𝒪[K] := fun N ↦ (digitPartialSeq p hπ y d₁ N).2
  let uS : ℕ → unitFiltration K 1 := fun N ↦
    (isUnit_partialSum_of_zero_eq_one hπ a ha0 N).2.2.choose
  have huS_coe (N : ℕ) : ((uS N : Kˣ) : K) = (S N : K) := by
    rw [(isUnit_partialSum_of_zero_eq_one hπ a ha0 N).2.2.choose_spec]
    exact congrArg (Subtype.val : 𝒪[K] → K) (digitPartialSeq_spec hπ hy d₁ N).1.symm
  have htend_K : Tendsto (fun N ↦ (S N : K)) atTop
      (𝓝 (∑' n, ((a n : ℕ) : K) * (π : K) ^ n)) := by
    refine ((summable_coe_natCast_mul_pow hπ a).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    have hsum := congrArg (Subtype.val : 𝒪[K] → K) (digitPartialSeq_spec hπ hy d₁ N).1.symm
    push_cast at hsum
    exact hsum
  have htend_U : Tendsto uS atTop (𝓝 uA) := by
    rw [tendsto_subtype_rng, Units.isEmbedding_val₀.tendsto_nhds_iff]
    simpa [Function.comp_def, huS_coe, uA] using htend_K
  have htend_log : Tendsto (fun N ↦ NormedSpace.log (S N : K)) atTop
      (𝓝 (NormedSpace.log (∑' n, ((a n : ℕ) : K) * (π : K) ^ n))) := by
    have hc := (continuous_log_unitFiltration p (le_refl 1)).continuousAt.tendsto.comp htend_U
    rw [coe_principalUnitOfDigits] at hc
    exact hc.congr fun N ↦ by simp [huS_coe]
  have htend_y : Tendsto (fun N ↦ NormedSpace.log (S N : K)) atTop (𝓝 (y : K)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (hasBasis_nhds_zero_maximalIdeal_pow K).tendsto_right_iff.mpr fun M _ ↦
      eventually_atTop.mpr ⟨M + 1, fun N hNM ↦ ?_⟩
    obtain ⟨z, hz, hz_eq⟩ := (digitPartialSeq_spec hπ hy d₁ N).2.2 (by omega)
    exact ⟨z, Ideal.pow_le_pow_right (by omega : M ≤ N + 1) hz, hz_eq⟩
  refine ⟨a, ⟨ha0, rfl, tendsto_nhds_unique htend_log htend_y⟩, fun b ⟨hb0, hb1, hb_log⟩ ↦ ?_⟩
  let xB : 𝒪[K] := ∑' n, ((b n : ℕ) : 𝒪[K]) * π ^ n
  have hb_tail (N : ℕ) (hN : 1 ≤ N) :
      let SB : 𝒪[K] := ∑ n ∈ Finset.range (N + 1), ((b n : ℕ) : 𝒪[K]) * π ^ n
      ∃ z ∈ 𝓂[K] ^ (N + 1), (z : K) = NormedSpace.log (SB : K) - (y : K) := by
    intro SB
    obtain ⟨hSB_unit, uSB, huSB⟩ := (isUnit_partialSum_of_zero_eq_one hπ b hb0 N).2
    have hdiff_mem : xB - SB ∈ 𝓂[K] ^ (N + 1) := by
      have htsum_tail : HasSum (fun m ↦ ((b (m + (N + 1)) : ℕ) : K) * (π : K) ^ (m + (N + 1)))
          ((xB : K) - (SB : K)) := by
        have hs := (hasSum_nat_add_iff' (N + 1)).mpr (summable_coe_natCast_mul_pow hπ b).hasSum
        dsimp only [xB]
        rw [← coe_tsum_natCast_mul_pow hπ b]
        convert hs using 1
        push_cast [SB]
        ring
      have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
      obtain ⟨zdiff, hzdiff, hzdiff_eq⟩ := exists_mem_maximalIdeal_pow_of_hasSum hπ (k := N + 1)
        (by omega) htsum_tail fun m ↦ by
          rw [map_mul, map_pow]
          have hnat : valuation K ((b (m + (N + 1)) : ℕ) : K) ≤ 1 :=
            (Valuation.mem_integer_iff _ _).mp ((b (m + (N + 1)) : ℕ) : 𝒪[K]).2
          calc valuation K ((b (m + (N + 1)) : ℕ) : K) * valuation K (π : K) ^ (m + (N + 1))
              ≤ 1 * valuation K (π : K) ^ (N + 1) :=
                mul_le_mul hnat (pow_le_pow_right_of_le_one' hγ1.le (by omega)) zero_le zero_le_one
            _ = valuation K (π : K) ^ (N + 1) := one_mul _
      have hEq : xB - SB = zdiff := Subtype.coe_injective (by simpa using hzdiff_eq.symm)
      rw [hEq]
      exact hzdiff
    let q₀ : 𝒪[K] := (xB - SB) * ((hSB_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K])
    have hq₀_mem : q₀ ∈ 𝓂[K] ^ (N + 1) := Ideal.mul_mem_right _ _ hdiff_mem
    have h1q_res : residue 𝒪[K] (1 + q₀) = 1 := by
      rw [map_add, map_one, (IsLocalRing.residue_eq_zero_iff q₀).mpr
        (Ideal.pow_le_self (Nat.succ_ne_zero N) hq₀_mem), add_zero]
    obtain ⟨_, u1q, hu1q⟩ := unitFiltrationOne_of_residue_eq_one h1q_res
    have hu1q_deep : (u1q : Kˣ) ∈ unitFiltration K (N + 1) := by
      rw [mem_unitFiltration_iff_valuation_sub_one_le (Nat.succ_ne_zero N) hπ, hu1q]
      simpa using (Set.ext_iff.mp
        (hπ.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (valuation K) (N + 1)) q₀).mp hq₀_mem
    have hi_deep : absoluteRamificationIndex K p < (p - 1) * (N + 1) := by
      rw [absoluteRamificationIndex_cyclotomic_prime p K]
      have hp1 : 1 ≤ p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
      nlinarith
    obtain ⟨z, hz, hzq⟩ := exists_mem_maximalIdeal_pow_eq_log hi_deep hu1q_deep
    have hxB_fac : xB = SB * (1 + q₀) := by
      calc xB = SB + (xB - SB) * (SB * ((hSB_unit.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K])) := by
            rw [inv_unit_mul_self_eq_one hSB_unit, mul_one, add_sub_cancel]
        _ = SB * (1 + q₀) := by simp only [q₀]; ring
    have hlog_eq' : NormedSpace.log (xB : K) = NormedSpace.log (SB : K) + (z : K) := by
      have hxB_coe : (xB : K) = ((uSB : Kˣ) : K) * ((u1q : Kˣ) : K) := by
        rw [huSB, hu1q, ← Subring.coe_mul, hxB_fac]
      rw [hxB_coe, log_mul_of_mem_unitFiltration_one p uSB.2 u1q.2, huSB, hzq]
    refine ⟨-z, (𝓂[K] ^ (N + 1)).neg_mem hz, ?_⟩
    push_cast
    rw [← coe_tsum_natCast_mul_pow hπ b] at *
    linear_combination hlog_eq' - hb_log
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact hb0.trans ha0.symm
    · exact hb1
    · have hpref : ∑ m ∈ Finset.range (k + 2), ((b m : ℕ) : 𝒪[K]) * π ^ m = S (k + 1) := by
        dsimp only [S]
        rw [(digitPartialSeq_spec hπ hy d₁ (k + 1)).1]
        exact Finset.sum_congr rfl fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm)]
      have huniq := existsUnique_next_digit_of_residue_eq_one (p := p) hπ (by omega : 1 ≤ k + 1)
        (digitPartialSeq_spec hπ hy d₁ (k + 1)).2.1
        ((digitPartialSeq_spec hπ hy d₁ (k + 1)).2.2 (by omega))
      have hb_step : ∃ z ∈ 𝓂[K] ^ (k + 3),
          (z : K) = NormedSpace.log ((S (k + 1) : K) + ((b (k + 2) : ℕ) : K) * (π : K) ^ (k + 2)) -
            (y : K) := by
        have hS' : (∑ m ∈ Finset.range (k + 3), ((b m : ℕ) : 𝒪[K]) * π ^ m : 𝒪[K]) =
            S (k + 1) + ((b (k + 2) : ℕ) : 𝒪[K]) * π ^ (k + 2) := by
          rw [Finset.sum_range_succ, hpref]
        have h := hb_tail (k + 2) (by omega)
        dsimp only at h
        rw [hS'] at h
        simpa using h
      have ha_step : ∃ z ∈ 𝓂[K] ^ (k + 3),
          (z : K) = NormedSpace.log ((S (k + 1) : K) + ((a (k + 2) : ℕ) : K) * (π : K) ^ (k + 2)) -
            (y : K) := by
        have hS'' : (digitPartialSeq p hπ y d₁ (k + 2)).2 =
            S (k + 1) + ((a (k + 2) : ℕ) : 𝒪[K]) * π ^ (k + 2) := rfl
        have h := (digitPartialSeq_spec hπ hy d₁ (k + 2)).2.2 (by omega)
        rw [hS''] at h
        simpa using h
      exact huniq.unique hb_step ha_step

/-- **Principal-unit annulus preimage existence:** for every prime `p` and every
`y ∈ 𝓂[K] ^ 2` in `K = ℚ_[p](ζ_p)`, there exists `u ∈ U(K, 1) \ U(K, 2)` such that
`NormedSpace.log (u : K) = (y : K)`. -/
theorem exists_unitFiltration_one_not_two_log_eq_of_mem_maximalIdeal_sq (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {y : 𝒪[K]} (hy : y ∈ 𝓂[K] ^ 2) :
    ∃ u ∈ unitFiltration K 1, u ∉ unitFiltration K 2 ∧ NormedSpace.log (u : K) = (y : K) := by
  have hp : p.Prime := Fact.out
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hd1_ne : (1 : Fin p) ≠ 0 := by
    intro h
    have hval := congrArg Fin.val h
    rw [Fin.val_zero, show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt hp.one_lt] at hval
    exact one_ne_zero hval
  obtain ⟨a, ⟨ha0, ha1, halog⟩, _⟩ :=
    existsUnique_padicDigits_log_eq_of_digit_one p K hπ hy 1
  let hcard := natCard_residueField_cyclotomic_prime p K
  let u := principalUnitOfDigits hcard hπ ha0
  have hu2 : (u : Kˣ) ∉ unitFiltration K 2 :=
    (mem_unitFiltration_one_not_two_iff_padicDigit hcard hπ u).mpr
      (by rw [padicDigit_principalUnitOfDigits, ha1]; exact hd1_ne)
  exact ⟨(u : Kˣ), u.2, hu2, by rw [coe_principalUnitOfDigits, halog]⟩

end InductiveDigits

end Papers.arxiv_2601_18187
