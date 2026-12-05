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
public import TauCeti.NumberTheory.LocalField.DeepUnits.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.Padics.PadicValNat
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
import TauCeti.Topology.Algebra.ValuativeRel.HasSum

/-!
# Explicit Quadratic $\pi$-adic Expansion of the Principal-Unit Logarithm

Let $K = \mathbb{Q}_p(\zeta_p)$ be the prime-level $p$-adic cyclotomic extension with ring of
integers $\mathcal{O}_K$ and maximal ideal $\mathfrak{m}_K$. For an odd prime $p \ge 3$ and a Dwork
uniformizer $\pi \in \mathcal{O}_K$ satisfying $\pi^{p - 1} = -p$, expanding $\log_p(u)$ for
$u = 1 + a_1 \pi + a_2 \pi^2 + \cdots \in U(K, 1)$ modulo $\mathfrak{m}_K^3$ cancels the linear
$a_1 \pi$ term against the $p$-th term $a_1^p \pi^p / p = -a_1^p \pi$ via Fermat's little theorem
$a_1^p \equiv a_1 \pmod{p}$, leaving
$\log_p(u) = (a_2 - a_1^2 / 2)\pi^2 + \beta \pi^3$ for some $\beta \in \mathcal{O}_K$.

Consequently, $\log_p(U(K, 1)) \subseteq \mathfrak{m}_K^2$ for every prime $p$ (including
$p = 2$, proved via the index-2 quotient $U(K, 1) / U(K, 2)$ and $\log_2(-1) = 0$), so $\log_p$
fails to map $U(K, 1)$ surjectively or bijectively onto $\mathfrak{m}_K$. Modulo $p$, for each
$y_2 \in \mathbb{F}_p$, there are $(p - 1)/2$ choices of $a_2 \in \mathbb{F}_p$ making
$-2 y_2 + 2 a_2$ a nonzero quadratic residue, each admitting exactly $2$ nonzero choices
$\pm a_1 \in \mathbb{F}_p^\times$ (totaling $p - 1$ pairs $(a_1, a_2)$).

## Main declarations

* `Papers.arxiv_2601_18187.log_unitFiltration_one_sub_quadratic_mem_maximalIdeal_cube`,
  `Papers.arxiv_2601_18187.log_unitFiltration_one_eq_quadratic_add_mul_cube`: explicit
  $\pi$-adic expansion of $\log_p(u)$ modulo $\mathfrak{m}_K^3$ and in the form
  $(a_2 - a_1^2 / 2)\pi^2 + \beta \pi^3$ for $p \ge 3$.
* In `Papers.arxiv_2601_18187`: `log_unitFiltration_one_mem_maximalIdeal_sq`,
  `not_surjective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime`,
  `not_bijective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime`,
  `not_surjective_log_unitFiltration_one_to_maximalIdeal_set`: containment
  $\log_p(U(K, 1)) \subseteq \mathfrak{m}_K^2$ for all primes $p$ and failure of
  surjectivity/bijectivity onto $\mathfrak{m}_K$.
* `Papers.arxiv_2601_18187.card_nonzero_squares_zmod`,
  `Papers.arxiv_2601_18187.card_quadratic_preimage_pairs_zmod`,
  `Papers.arxiv_2601_18187.card_quadratic_first_digit_preimages_zmod`: quadratic-residue
  preimage counts modulo $p$ for $a_2$ and $a_1 \neq 0$.

## Source correspondence

* `arXiv:2601.18187v1` (Mabud Ali Sarkar, "On the Image of the $p$-adic Logarithm on Annuli of
  Principal Units"):
  - Section 1 (`main.tex` line 119):
    `not_surjective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime`,
    `not_bijective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime`,
    `not_surjective_log_unitFiltration_one_to_maximalIdeal_set` (in `Papers.arxiv_2601_18187`).
  - Section 2 (, `main.tex` lines 140–162):
    `log_unitFiltration_one_sub_quadratic_mem_maximalIdeal_cube`,
    `log_unitFiltration_one_eq_quadratic_add_mul_cube`,
    `log_unitFiltration_one_mem_maximalIdeal_sq`, `card_nonzero_squares_zmod`,
    `card_quadratic_preimage_pairs_zmod`, `card_quadratic_first_digit_preimages_zmod` (in
    `Papers.arxiv_2601_18187`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_18187

open Filter Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField NormedSpace TauCeti
open scoped Nat

section ExplicitExpansion

/-- If every term of a convergent series `HasSum f s` in a non-Archimedean local field `K` has
valuation at most that of `π ^ k` (for `k ≥ 1` and a uniformizer `π`), then the sum `s` lies in
`𝓂[K] ^ k`. -/
theorem exists_mem_maximalIdeal_pow_of_hasSum {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π)
    {k : ℕ} (hk : 1 ≤ k) {f : ℕ → K} {s : K} (hf : HasSum f s)
    (hle : ∀ n, valuation K (f n) ≤ valuation K (π : K) ^ k) :
    ∃ z ∈ 𝓂[K] ^ k, (z : K) = s := by
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  have hπne : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have hpow0 : valuation K (π : K) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by simpa using hπ.ne_zero)
  have hs := valuation_lt_of_hasSum hf (Units.mk0 _ hpow0) fun n ↦
    (hle n).trans_lt (by
      calc valuation K (π : K) ^ k
          = valuation K (π : K) ^ (k - 1) * valuation K (π : K) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
        _ < valuation K (π : K) ^ (k - 1) := mul_lt_of_lt_one_right (pow_pos hγ0 _) hγ1)
  have hquot_lt : valuation K (s / (π : K) ^ (k - 1)) < 1 := by
    rwa [map_div₀, map_pow, div_lt_one₀ (pow_pos hγ0 _)]
  have hquot_mem : (⟨s / (π : K) ^ (k - 1), (Valuation.mem_integer_iff _ _).mpr hquot_lt.le⟩ :
      𝒪[K]) ∈ 𝓂[K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact hquot_lt
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hπ.maximalIdeal_eq ▸ hquot_mem)
  refine ⟨π ^ k * w, Ideal.mul_mem_right w _ (Ideal.pow_mem_pow
    (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) k), ?_⟩
  have hwK : s / (π : K) ^ (k - 1) = (π : K) * (w : K) := by
    simpa [Subring.coe_mul] using congrArg (Subtype.val : 𝒪[K] → K) hw
  calc ((π ^ k * w : 𝒪[K]) : K)
      = (π : K) ^ (k - 1) * ((π : K) * (w : K)) := by
          push_cast; rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    _ = s := by rw [← hwK, mul_div_cancel₀ s (pow_ne_zero _ hπne)]

/-- Right-inverse identity in `𝒪[K]`: multiplying a unit `x : 𝒪[K]` by the underlying ring element
of `hx.unit⁻¹` equals `1`. -/
theorem inv_unit_mul_self_eq_one {K : Type*} [Field K] [ValuativeRel K] {x : 𝒪[K]}
    (hx : IsUnit x) : x * ((hx.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by
  have h := congrArg (Units.val : 𝒪[K]ˣ → 𝒪[K]) (mul_inv_cancel hx.unit)
  simpa only [Units.val_mul, IsUnit.unit_spec, Units.val_one] using h

private lemma valuation_logSeries_term_le {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
    [FinitePadicExtension K p] {π : 𝒪[K]} (hπ : Irreducible π) {x : K}
    (hx : valuation K x ≤ valuation K (π : K)) {n k : ℕ} (hn : n ≠ 0)
    (hexp : absoluteRamificationIndex K p * padicValNat p n + k ≤ n) :
    valuation K ((-1 : K) ^ (n + 1) / (n : K) * x ^ n) ≤ valuation K (π : K) ^ k := by
  have := FinitePadicExtension.charZero K p
  have hγ1 : valuation K (π : K) < 1 := Valuation.integer.v_irreducible_lt_one hπ
  have hγ0 : 0 < valuation K (π : K) := Valuation.integer.v_irreducible_pos hπ
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcancel : (-1 : K) ^ (n + 1) / (n : K) * x ^ n * (n : K) =
      (-1 : K) ^ (n + 1) * x ^ n := by
    field_simp
  rw [← mul_le_mul_iff_left₀ (pow_pos hγ0 (absoluteRamificationIndex K p * padicValNat p n))]
  nth_rw 1 [← valuation_natCast_eq_pow_mul_padicValNat p hπ hn]
  rw [← map_mul, hcancel, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul,
    map_pow, ← pow_add, add_comm k]
  exact (pow_le_pow_left₀ zero_le hx n).trans (pow_le_pow_right_of_le_one' hγ1.le hexp)

private lemma padicValNat_exp_bound_odd {p n : ℕ} (hp3 : 3 ≤ p) (hn3 : 3 ≤ n) (hnp : n ≠ p) :
    (p - 1) * padicValNat p n + 3 ≤ n := by
  set k := padicValNat p n
  rcases eq_or_ne k 0 with hk0 | hk0
  · simp [hk0, hn3]
  · rcases eq_or_ne k 1 with hk1 | hk1
    · have hdvd : p ∣ n := by
        have h := pow_multiplicity_dvd p n
        rw [← Nat.padicValNat_def, show padicValNat p n = 1 from hk1, pow_one] at h
        exact h
      obtain ⟨m, rfl⟩ := hdvd
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hn3
        · exact absurd (mul_one p) hnp
        · omega
      have h2p : 2 * p ≤ p * m := by
        rw [mul_comm p m]
        exact Nat.mul_le_mul_right p hm2
      rw [hk1, mul_one]; omega
    · have hk2 : 2 ≤ k := by omega
      have hle : p ^ k ≤ n :=
        Nat.le_of_dvd (by omega) (by simp [k, Nat.padicValNat_def, pow_multiplicity_dvd])
      suffices hpow : ∀ m : ℕ, 2 ≤ m → (p - 1) * m + 3 ≤ p ^ m from (hpow k hk2).trans hle
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_ne m 1 with rfl | hm1
        · have h1 : (p - 1) * 2 + 3 = 2 * p + 1 := by omega
          simp only [Nat.reduceAdd, pow_two]
          rw [h1]
          nlinarith
        · have ih' := ih (by omega)
          have hmul : (p - 1) * (m + 1) + 3 ≤ 3 * ((p - 1) * m + 3) := by
            have : 2 ≤ p - 1 := by omega
            nlinarith
          calc (p - 1) * (m + 1) + 3 ≤ 3 * ((p - 1) * m + 3) := hmul
            _ ≤ 3 * p ^ m := Nat.mul_le_mul_left 3 ih'
            _ ≤ p * p ^ m := Nat.mul_le_mul_right (p ^ m) hp3
            _ = p ^ (m + 1) := (pow_succ' p m).symm

private lemma digit_zero_eq_one_of_mem_unitFiltration_one {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K]
    {π : 𝒪[K]} (hπ : Irreducible π) {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    padicDigit (natCard_residueField_cyclotomic_prime p K) hπ 0
      ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by
  have hres : residue 𝒪[K] ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K]) = 1 := by
    refine (mem_unitFiltration_one_iff_residue_eq_one _).mp ?_
    rw [unitsMap_subtype_unitFiltrationToIntegerUnits]
    exact hu
  rw [padicDigit_zero, eq_padicDigitZero_iff,
    show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
    Nat.cast_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, hres, sub_self]

private lemma inv_two_cyclotomic_prime {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p)
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    ∃ inv2 : 𝒪[K], (inv2 : K) = (2 : K)⁻¹ := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  let _ : CharP 𝓀[K] p := charP_residueField K p
  have hu2 : IsUnit (2 : 𝒪[K]) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, show (2 : 𝒪[K]) = ((2 : ℕ) : 𝒪[K]) from rfl,
      map_natCast, Ne, CharP.cast_eq_zero_iff 𝓀[K] p 2]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_two (by omega)
  refine ⟨((hu2.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K]), eq_inv_of_mul_eq_one_left ?_⟩
  have hmul : (((hu2.unit⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) : K) * (2 : K) = 1 := by
    have h := congrArg (Subtype.val : 𝒪[K] → K) (inv_unit_mul_self_eq_one hu2)
    push_cast at h
    rw [mul_comm] at h
    exact h
  exact hmul

/-- **Explicit $\pi$-adic expansion ($p \ge 3$):** for a Dwork uniformizer $\pi$ with
$\pi^{p - 1} = -p$ and any $u \in U(K, 1)$ with $\pi$-adic digits $a_n$,
$\log_p(u) \equiv (a_2 - a_1^2 / 2)\pi^2 \pmod{\mathfrak{m}_K^3}$ (`arXiv:2601.18187v1`,
Section 2, , `main.tex` line 153). -/
theorem log_unitFiltration_one_sub_quadratic_mem_maximalIdeal_cube (p : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]} (hπ : Irreducible π)
    (hpow : π ^ (p - 1) = -(p : 𝒪[K])) {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    let a := fun n ↦ padicDigit (natCard_residueField_cyclotomic_prime p K) hπ n
      ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K])
    ∃ z ∈ 𝓂[K] ^ 3,
      (z : K) = NormedSpace.log (u : K) -
        (((a 2 : ℕ) : K) - ((a 1 : ℕ) : K) ^ 2 / 2) * (π : K) ^ 2 := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard := natCard_residueField_cyclotomic_prime p K
  let x₀ : 𝒪[K] := ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K])
  let a : ℕ → Fin p := fun n ↦ padicDigit hcard hπ n x₀
  have ha0 : a 0 = 1 := digit_zero_eq_one_of_mem_unitFiltration_one hπ hu
  have ha0_nat : ((a 0 : ℕ) : 𝒪[K]) = 1 := by
    rw [ha0, show ((1 : Fin p) : ℕ) = 1 from Nat.mod_eq_of_lt hp.one_lt, Nat.cast_one]
  let r₃ : 𝒪[K] := padicDigitRem hcard hπ 3 x₀
  have hx₀_exp : x₀ - 1 = ((a 1 : ℕ) : 𝒪[K]) * π + ((a 2 : ℕ) : 𝒪[K]) * π ^ 2 + π ^ 3 * r₃ := by
    have htrunc := eq_sum_natCast_mul_pow_add_pow_mul_padicDigitRem hcard hπ x₀ 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, pow_zero, mul_one, pow_one, ha0_nat] at htrunc
    linear_combination htrunc
  have hX_coe : ((x₀ - 1 : 𝒪[K]) : K) = (u : K) - 1 := by
    push_cast; rw [coe_unitFiltrationToIntegerUnits]
  -- Isolate `n = 1, 2, p` in `hasSum_log_of_mem_unitFiltration_one`.
  let f : ℕ → K := fun n ↦ (-1 : K) ^ (n + 1) / (n : K) * ((u : K) - 1) ^ n
  have hf : HasSum f (NormedSpace.log (u : K)) := hasSum_log_of_mem_unitFiltration_one p hu
  let g : ℕ → K := Function.update (Function.update (Function.update f 1 0) 2 0) p 0
  have hg : HasSum g (NormedSpace.log (u : K) - f 1 - f 2 - f p) := by
    have h12 : (1 : ℕ) ≠ 2 := by omega
    have h1p : (1 : ℕ) ≠ p := by omega
    have h2p : (2 : ℕ) ≠ p := by omega
    convert ((hf.update 1 0).update 2 0).update p 0 using 1
    rw [Function.update_of_ne h2p.symm, Function.update_of_ne h1p.symm,
      Function.update_of_ne h12.symm]
    ring
  have hx_val : valuation K ((u : K) - 1) ≤ valuation K (π : K) := by
    simpa using (mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero hπ).mp hu
  obtain ⟨z_tail, hz_tail, hz_tail_eq⟩ := exists_mem_maximalIdeal_pow_of_hasSum hπ
    (k := 3) (by omega) hg fun n ↦ by
      rcases eq_or_ne n 0 with rfl | h0
      · dsimp only [g]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        simp [f]
      · rcases eq_or_ne n 1 with rfl | h1
        · dsimp only [g]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
          simp
        · rcases eq_or_ne n 2 with rfl | h2
          · dsimp only [g]
            rw [Function.update_of_ne (by omega), Function.update_self]
            simp
          · rcases eq_or_ne n p with rfl | hnp
            · simp [g]
            · rw [show g n = f n by simp [g, Function.update_of_ne hnp,
                Function.update_of_ne h2, Function.update_of_ne h1]]
              refine valuation_logSeries_term_le (p := p) hπ hx_val h0 ?_
              rw [absoluteRamificationIndex_cyclotomic_prime p K]
              exact padicValNat_exp_bound_odd hp3 (by omega) hnp
  -- Evaluate `f 2` and `f p` modulo `𝓂[K] ^ 3`.
  obtain ⟨inv2, hinv2_coe⟩ := inv_two_cyclotomic_prime hp3 K
  let y₁ : 𝒪[K] := ((a 2 : ℕ) : 𝒪[K]) + π * r₃
  have hX_split : x₀ - 1 = ((a 1 : ℕ) : 𝒪[K]) * π + π ^ 2 * y₁ := by
    rw [hx₀_exp]; simp only [y₁]; ring
  let z2_rem : 𝒪[K] := -(inv2 * (2 * ((a 1 : ℕ) : 𝒪[K]) * y₁ + π * y₁ ^ 2))
  have hf2_eq :
      f 2 = -(((a 1 : ℕ) : K) ^ 2 / 2) * (π : K) ^ 2 + ((π ^ 3 * z2_rem : 𝒪[K]) : K) := by
    have hf2_base : f 2 = -((u : K) - 1) ^ 2 / 2 := by simp only [f]; ring
    have h2K : ((2 : 𝒪[K]) : K) = 2 := rfl
    rw [hf2_base, ← hX_coe, hX_split]
    push_cast [z2_rem]; rw [h2K, hinv2_coe]; ring
  let A : 𝒪[K] := ((a 1 : ℕ) : 𝒪[K]) * π
  let B : 𝒪[K] := π ^ 2 * y₁
  have hpow_diff : (x₀ - 1) ^ p - A ^ p =
      ∑ k ∈ Finset.range p, A ^ k * B ^ (p - k) * ((p.choose k : ℕ) : 𝒪[K]) := by
    rw [hX_split, show ((a 1 : ℕ) : 𝒪[K]) * π + π ^ 2 * y₁ = A + B from rfl, add_pow,
      Finset.sum_range_succ]
    simp [Nat.choose_self]
  have hdvd_term : ∀ k ∈ Finset.range p,
      ((p : 𝒪[K]) * π ^ 3) ∣ (A ^ k * B ^ (p - k) * ((p.choose k : ℕ) : 𝒪[K])) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hB : B ^ p = π ^ (2 * p) * y₁ ^ p := by simp only [B, mul_pow, ← pow_mul]
      rw [hB, show 2 * p = (p - 1) + 3 + (p - 2) from by omega, pow_add, pow_add, hpow]
      exact ⟨-(π ^ (p - 2) * y₁ ^ p), by ring⟩
    · obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp hk0 hk
      have hchoose : ((p.choose k : ℕ) : 𝒪[K]) = (p : 𝒪[K]) * (m : 𝒪[K]) := by
        simpa using congrArg (Nat.cast : ℕ → 𝒪[K]) hm
      have hAB : A ^ k * B ^ (p - k) =
          ((a 1 : ℕ) : 𝒪[K]) ^ k * y₁ ^ (p - k) * π ^ (k + 2 * (p - k)) := by
        simp only [A, B, mul_pow, ← pow_mul]; ring
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ k + 2 * (p - k))
      rw [hAB, ht, pow_add, hchoose]
      exact ⟨((a 1 : ℕ) : 𝒪[K]) ^ k * y₁ ^ (p - k) * π ^ t * (m : 𝒪[K]), by ring⟩
  obtain ⟨zp_rem, hzp_rem⟩ := Finset.dvd_sum hdvd_term
  rw [← hpow_diff] at hzp_rem
  have hp_neK : (p : K) ≠ 0 := by
    have := FinitePadicExtension.charZero K p
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨_, hdiv_p⟩ := coe_pow_div_prime_eq_neg_of_pow_pred_eq_neg_prime hπ hpow
  have hfp_eq : f p = -(((a 1 : ℕ) : K) ^ p * (π : K)) + ((π ^ 3 * zp_rem : 𝒪[K]) : K) := by
    have hsign : (-1 : K) ^ (p + 1) = 1 := (hp_odd.add_one).neg_one_pow
    have hfp_base : f p = ((u : K) - 1) ^ p / (p : K) := by simp only [f, hsign, one_div]; ring
    have hremK : ((x₀ - 1 : 𝒪[K]) : K) ^ p =
        (A : K) ^ p + (p : K) * (π : K) ^ 3 * (zp_rem : K) := by
      have hc := congrArg (Subtype.val : 𝒪[K] → K) hzp_rem
      push_cast at hc ⊢
      linear_combination hc
    rw [hfp_base, ← hX_coe, hremK, add_div, mul_assoc (p : K), mul_div_cancel_left₀ _ hp_neK]
    have hAp : (A : K) ^ p / (p : K) = ((a 1 : ℕ) : K) ^ p * ((π : K) ^ p / (p : K)) := by
      simp only [A, Subring.coe_mul, Subring.coe_natCast, mul_pow]; ring
    rw [hAp, hdiv_p]; push_cast; ring
  have hflt : (p : ℤ) ∣ (((a 1 : ℕ) : ℤ) - ((a 1 : ℕ) : ℤ) ^ p) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.pow_card, sub_self]
  obtain ⟨k_flt, hk_flt⟩ := hflt
  have hflt_O :
      (((a 1 : ℕ) : 𝒪[K]) - ((a 1 : ℕ) : 𝒪[K]) ^ p) * π = (k_flt : 𝒪[K]) * (-π ^ p) := by
    have hk_O : ((a 1 : ℕ) : 𝒪[K]) - ((a 1 : ℕ) : 𝒪[K]) ^ p = (p : 𝒪[K]) * (k_flt : 𝒪[K]) := by
      simpa using congrArg (Int.castRingHom 𝒪[K]) hk_flt
    have hp_neg : (p : 𝒪[K]) = -π ^ (p - 1) := by rw [hpow, neg_neg]
    rw [hk_O, hp_neg]
    calc (-π ^ (p - 1) * (k_flt : 𝒪[K])) * π
        = (k_flt : 𝒪[K]) * -(π ^ (p - 1) * π) := by ring
      _ = (k_flt : 𝒪[K]) * -π ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
  have hflt_mem : (((a 1 : ℕ) : 𝒪[K]) - ((a 1 : ℕ) : 𝒪[K]) ^ p) * π ∈ 𝓂[K] ^ 3 := by
    rw [hflt_O]
    exact Ideal.mul_mem_left _ _ ((𝓂[K] ^ 3).neg_mem (Ideal.pow_le_pow_right hp3
      (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) p)))
  have hmul3 (w : 𝒪[K]) : π ^ 3 * w ∈ 𝓂[K] ^ 3 :=
    Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) 3)
  let z_flt : 𝒪[K] := (((a 1 : ℕ) : 𝒪[K]) - ((a 1 : ℕ) : 𝒪[K]) ^ p) * π
  refine ⟨z_tail + (π ^ 3 * r₃ + π ^ 3 * z2_rem + π ^ 3 * zp_rem + z_flt),
    (𝓂[K] ^ 3).add_mem hz_tail ((𝓂[K] ^ 3).add_mem ((𝓂[K] ^ 3).add_mem ((𝓂[K] ^ 3).add_mem
      (hmul3 r₃) (hmul3 z2_rem)) (hmul3 zp_rem)) hflt_mem), ?_⟩
  have hf1_eq : f 1 = ((a 1 : ℕ) : K) * (π : K) + ((a 2 : ℕ) : K) * (π : K) ^ 2 +
      ((π ^ 3 * r₃ : 𝒪[K]) : K) := by
    rw [show f 1 = (u : K) - 1 from by simp [f], ← hX_coe, hx₀_exp]
    push_cast; ring
  push_cast [z_flt]
  rw [hz_tail_eq, hf1_eq, hf2_eq, hfp_eq]
  push_cast
  change _ = NormedSpace.log (u : K) -
      (((a 2 : ℕ) : K) - ((a 1 : ℕ) : K) ^ 2 / 2) * (π : K) ^ 2
  ring

/-- **Explicit $\pi$-adic expansion with integral remainder ($p \ge 3$):** for a Dwork
uniformizer $\pi$ with $\pi^{p - 1} = -p$ and any $u \in U(K, 1)$ with $\pi$-adic digits $a_n$,
$\log_p(u) = (a_2 - a_1^2 / 2)\pi^2 + \beta \pi^3$ for some $\beta \in \mathcal{O}_K$
(`arXiv:2601.18187v1`, Section 2, , `main.tex` line 153). -/
theorem log_unitFiltration_one_eq_quadratic_add_mul_cube (p : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]
    [IsCyclotomicExtension {p} ℚ_[p] K] {π : 𝒪[K]} (hπ : Irreducible π)
    (hpow : π ^ (p - 1) = -(p : 𝒪[K])) {u : Kˣ} (hu : u ∈ unitFiltration K 1) :
    let a := fun n ↦ padicDigit (natCard_residueField_cyclotomic_prime p K) hπ n
      ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K])
    ∃ β : 𝒪[K], NormedSpace.log (u : K) =
      (((a 2 : ℕ) : K) - ((a 1 : ℕ) : K) ^ 2 / 2) * (π : K) ^ 2 + (β : K) * (π : K) ^ 3 := by
  obtain ⟨z, hz, hz_eq⟩ :=
    log_unitFiltration_one_sub_quadratic_mem_maximalIdeal_cube p hp3 K hπ hpow hu
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
  obtain ⟨β, hβ⟩ := hz
  refine ⟨β, ?_⟩
  have hβK : (z : K) = (β : K) * (π : K) ^ 3 := by
    have hc := congrArg (Subtype.val : 𝒪[K] → K) hβ
    push_cast at hc
    rw [hc, mul_comm]
  linear_combination -hz_eq + hβK

/-- For every prime `p` (including `p = 2`) and `K = ℚ_[p](ζ_p)`, the logarithm of every
principal unit `u ∈ U(K, 1)` lies in `𝓂[K] ^ 2` (`arXiv:2601.18187v1`, Section 2,
). -/
theorem log_unitFiltration_one_mem_maximalIdeal_sq (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] {u : Kˣ}
    (hu : u ∈ unitFiltration K 1) :
    ∃ z ∈ 𝓂[K] ^ 2, (z : K) = NormedSpace.log (u : K) := by
  let _ : FinitePadicExtension K p := cyclotomicPrimeFinitePadicExtension p K
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · let _ : CharP 𝓀[K] 2 := charP_residueField K 2
    have hneg1 : (-1 : Kˣ) ∈ unitFiltration K 1 :=
      pPowerRootsOfUnity_le_unitFiltration_one
        ((mem_pPowerRootsOfUnity_iff 2 K (-1)).mpr ⟨1, by norm_num⟩)
    have hlog_neg1 : NormedSpace.log ((-1 : Kˣ) : K) = 0 :=
      log_eq_zero_of_mem_pPowerRootsOfUnity
        ((mem_pPowerRootsOfUnity_iff 2 K (-1)).mpr ⟨1, by norm_num⟩)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hneg_not2 : (-1 : Kˣ) ∉ unitFiltration K 2 := by
      rw [mem_unitFiltration_iff_valuation_sub_one_le (by omega) hπ]
      have hval2 : valuation K (2 : K) = valuation K (π : K) := by
        rw [show (2 : K) = ((2 : ℕ) : K) from rfl,
          valuation_natCast_eq_pow_mul_padicValNat (p := 2) hπ (n := 2) (by norm_num),
          absoluteRamificationIndex_cyclotomic_prime 2 K]
        simp [Nat.padicValNat_def]
      rw [show ((-1 : Kˣ) : K) - 1 = -(2 : K) from by simp; ring, Valuation.map_neg, hval2,
        not_le]
      exact pow_lt_self_of_lt_one₀ (Valuation.integer.v_irreducible_pos hπ)
        (Valuation.integer.v_irreducible_lt_one hπ) one_lt_two
    have hi2 : absoluteRamificationIndex K 2 < (2 - 1) * 2 := by
      rw [absoluteRamificationIndex_cyclotomic_prime 2 K]; norm_num
    classical
    let _ := Fintype.ofFinite (UnitFiltrationGraded K 1)
    have hcard' : Fintype.card (UnitFiltrationGraded K 1) = 2 := by
      rw [← Nat.card_eq_fintype_card, natCard_unitFiltrationGraded_succ,
        natCard_residueField_cyclotomic_prime 2 K]
    let a : UnitFiltrationGraded K 1 := QuotientGroup.mk ⟨(-1 : Kˣ), hneg1⟩
    have ha : a ≠ 1 := fun h1 ↦ by
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      exact hneg_not2 h1
    have hb : QuotientGroup.mk (⟨u, hu⟩ : unitFiltration K 1) ∈
        ({1, a} : Finset (UnitFiltrationGraded K 1)) :=
      (Finset.eq_univ_of_card _ (by rw [Finset.card_pair ha.symm, hcard'])).symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hb with hb1 | hba
    · rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hb1
      exact exists_mem_maximalIdeal_pow_eq_log hi2 hb1
    · have hq : QuotientGroup.mk (⟨(-1 : Kˣ), hneg1⟩⁻¹ * ⟨u, hu⟩ : unitFiltration K 1) =
          (1 : UnitFiltrationGraded K 1) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        change a⁻¹ * QuotientGroup.mk (⟨u, hu⟩ : unitFiltration K 1) = 1
        rw [Finset.mem_singleton.mp hba, inv_mul_cancel]
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq
      have hnu2 : (-1 : Kˣ) * u ∈ unitFiltration K 2 := by simpa using hq
      obtain ⟨z, hz, hzu⟩ := exists_mem_maximalIdeal_pow_eq_log hi2 hnu2
      exact ⟨z, hz, hzu.trans (by
        rw [Units.val_mul, log_mul_of_mem_unitFiltration_one 2 hneg1 hu, hlog_neg1, zero_add])⟩
  · have hp3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp_odd; have := hp.two_le; omega
    obtain ⟨π, hπ, hpow⟩ := exists_uniformizer_pow_eq_neg_prime p K
    obtain ⟨z3, hz3, hz3_eq⟩ :=
      log_unitFiltration_one_sub_quadratic_mem_maximalIdeal_cube p hp3 K hπ hpow hu
    obtain ⟨inv2, hinv2_coe⟩ := inv_two_cyclotomic_prime hp3 K
    let a := fun n ↦ padicDigit (natCard_residueField_cyclotomic_prime p K) hπ n
      ((unitFiltrationToIntegerUnits 1 ⟨u, hu⟩ : 𝒪[K]ˣ) : 𝒪[K])
    let q_term : 𝒪[K] := (((a 2 : ℕ) : 𝒪[K]) - ((a 1 : ℕ) : 𝒪[K]) ^ 2 * inv2) * π ^ 2
    refine ⟨z3 + q_term, (𝓂[K] ^ 2).add_mem (Ideal.pow_le_pow_right (by omega) hz3)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow
        (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π) 2)), ?_⟩
    push_cast [q_term]
    rw [hz3_eq, hinv2_coe, div_eq_mul_inv]
    ring

/-- On `K = ℚ_[p](ζ_p)`, `unitFiltrationOneLogMaximalIdealMap` is not surjective onto `𝓂[K]`
because every logarithm lies in `𝓂[K] ^ 2` (`arXiv:2601.18187v1`, Section 1, `main.tex`
line 119). -/
theorem not_surjective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime (p : ℕ)
    [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ¬ Function.Surjective
      (unitFiltrationOneLogMaximalIdealMap K p
        (absoluteRamificationIndex_cyclotomic_prime p K).le) := by
  let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
  let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
  dsimp only
  intro hsurj
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨u, hu⟩ := hsurj ⟨π, (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit⟩
  obtain ⟨z, hz, hzu⟩ := log_unitFiltration_one_mem_maximalIdeal_sq p K u.toMul.2
  have hcoe := congrArg (fun t : (𝓂[K] : Ideal 𝒪[K]) ↦ ((t : 𝒪[K]) : K)) hu
  rw [coe_unitFiltrationOneLogMaximalIdealMap_apply, ← hzu] at hcoe
  have hπ_eq : π = z := Subtype.coe_injective hcoe.symm
  rw [hπ_eq] at hπ
  have hz_mem : z ∈ Ideal.span {z} ^ 2 := by
    rw [← hπ.maximalIdeal_eq]
    exact hz
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz_mem
  obtain ⟨w, hw⟩ := hz_mem
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one w
    (mul_left_cancel₀ hπ.ne_zero (by linear_combination hw.symm)))

/-- On `K = ℚ_[p](ζ_p)`, `unitFiltrationOneLogMaximalIdealMap` is not bijective
(`arXiv:2601.18187v1`, Section 1, `main.tex` line 119). -/
theorem not_bijective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime (p : ℕ)
    [Fact p.Prime] (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
    [IsCyclotomicExtension {p} ℚ_[p] K] :
    let _ : Module ℤ_[p] (Additive (unitFiltration K 1)) := (isProP_unitFiltration_one K p).module
    let _ : Module ℤ_[p] (𝓂[K] : Ideal 𝒪[K]) := integerIdealPadicIntModule K p 𝓂[K]
    ¬ Function.Bijective
      (unitFiltrationOneLogMaximalIdealMap K p
        (absoluteRamificationIndex_cyclotomic_prime p K).le) :=
  fun h ↦ not_surjective_log_unitFiltration_one_to_maximalIdeal_cyclotomic_prime p K h.2

/-- Set-image version of `arXiv:2601.18187v1` Section 1 (`main.tex` line 119): on
`K = ℚ_[p](ζ_p)`, the image of `U(K, 1)` under `NormedSpace.log` does not equal `𝓂[K]` because any
uniformizer `π ∈ 𝓂[K]` lies outside `𝓂[K] ^ 2`. -/
theorem not_surjective_log_unitFiltration_one_to_maximalIdeal_set (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K] [IsCyclotomicExtension {p} ℚ_[p] K] :
    NormedSpace.log '' {((u : Kˣ) : K) | u ∈ unitFiltration K 1} ≠
      {((x : 𝒪[K]) : K) | x ∈ 𝓂[K]} := by
  intro heq
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hmem : ((π : 𝒪[K]) : K) ∈ {((x : 𝒪[K]) : K) | x ∈ 𝓂[K]} :=
    ⟨π, (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit, rfl⟩
  rw [← heq] at hmem
  obtain ⟨_, ⟨u, hu, rfl⟩, hlog⟩ := hmem
  obtain ⟨z, hz, hzu⟩ := log_unitFiltration_one_mem_maximalIdeal_sq p K hu
  have hπ_eq : π = z := Subtype.coe_injective (hlog.symm.trans hzu.symm)
  rw [hπ_eq] at hπ
  have hz_mem : z ∈ Ideal.span {z} ^ 2 := by
    rw [← hπ.maximalIdeal_eq]
    exact hz
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz_mem
  obtain ⟨w, hw⟩ := hz_mem
  exact hπ.not_isUnit (IsUnit.of_mul_eq_one w
    (mul_left_cancel₀ hπ.ne_zero (by linear_combination hw.symm)))

/-- For an odd prime `p`, the number of nonzero quadratic residues in `ZMod p` is `(p - 1) / 2`
(`arXiv:2601.18187v1`, Section 2, ). -/
theorem card_nonzero_squares_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Nat.card {s : ZMod p // s ≠ 0 ∧ IsSquare s} = (p - 1) / 2 := by
  let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_two (by omega)
  have hker_set : (f.ker : Set (ZMod p)ˣ) = {1, -1} := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, f, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_neg, sq_eq_one_iff]
  have hne : (1 : (ZMod p)ˣ) ≠ -1 := fun h ↦ by
    have h' : (1 : ZMod p) = -1 := congrArg Units.val h
    exact h2ne (by linear_combination h')
  have hker_card : Nat.card f.ker = 2 := by
    change Nat.card ↥(f.ker : Set (ZMod p)ˣ) = 2
    rw [hker_set, Nat.card_coe_set_eq, Set.ncard_pair hne]
  have hlag := Subgroup.card_mul_index f.ker
  have hidx : f.ker.index = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  have hrange_card : Nat.card f.range = (p - 1) / 2 := by
    rw [hidx, hker_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ZMod.card_units] at hlag
    rw [Nat.card_eq_fintype_card]
    omega
  classical
  let e : {s : ZMod p // s ≠ 0 ∧ IsSquare s} ≃ f.range :=
    { toFun := fun ⟨s, hs0, hs⟩ ↦
        ⟨Units.mk0 s hs0, ⟨Units.mk0 hs.choose (fun h ↦ hs0 (by
          have hsq := hs.choose_spec
          rw [h, mul_zero] at hsq
          exact hsq)),
          Units.ext (by
            simp only [f, powMonoidHom_apply, Units.val_mk0, pow_two]
            exact hs.choose_spec.symm)⟩⟩
      invFun := fun ⟨u, hu⟩ ↦
        ⟨(u : ZMod p), u.ne_zero,
          ⟨(hu.choose : ZMod p), by
            have h := congrArg Units.val hu.choose_spec.symm
            simp only [f, powMonoidHom_apply, Units.val_pow_eq_pow_val] at h
            rw [← pow_two]
            exact h⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr e, hrange_card]

/-- Explicit equivalence between nonzero residues `{a : Fin p // a ≠ 0}` and `(ZMod p)ˣ` for a
prime `p`. -/
def finPosEquivUnitsZMod (p : ℕ) [Fact p.Prime] : {a : Fin p // a ≠ 0} ≃ (ZMod p)ˣ where
  toFun a := Units.mk0 ((a.1 : ℕ) : ZMod p) (fun h ↦ a.2 (Fin.ext <| by
    simpa [ZMod.val_natCast_of_lt a.1.isLt] using congrArg ZMod.val h))
  invFun u := ⟨⟨(u : ZMod p).val, ZMod.val_lt _⟩, fun h ↦ u.ne_zero (by
    have h0 : (u : ZMod p).val = 0 := congrArg Fin.val h
    rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero])⟩
  left_inv a := Subtype.ext (Fin.ext (ZMod.val_natCast_of_lt a.1.isLt))
  right_inv u := Units.ext (ZMod.natCast_zmod_val (u : ZMod p))

/-- Value in `ZMod p` of `finPosEquivUnitsZMod p a`. -/
@[simp]
theorem coe_finPosEquivUnitsZMod_apply (p : ℕ) [Fact p.Prime] (a : {a : Fin p // a ≠ 0}) :
    ((finPosEquivUnitsZMod p a : (ZMod p)ˣ) : ZMod p) = ((a.1 : ℕ) : ZMod p) := by
  simp only [finPosEquivUnitsZMod, Equiv.coe_fn_mk, Units.val_mk0]

/-- Value in `Fin p` of `(finPosEquivUnitsZMod p).symm u`. -/
@[simp]
theorem coe_finPosEquivUnitsZMod_symm_apply (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    (((finPosEquivUnitsZMod p).symm u : {a : Fin p // a ≠ 0}) : Fin p) =
      ⟨(u : ZMod p).val, ZMod.val_lt _⟩ := by
  simp only [finPosEquivUnitsZMod, Equiv.coe_fn_symm_mk]

/-- For an odd prime `p` and `y₂ : ZMod p`, there are `(p - 1) / 2` choices of `a₂ : ZMod p`
making `-2 * y₂ + 2 * a₂` a nonzero square, and `p - 1` solution pairs `(a₁, a₂)` with `a₁ ≠ 0`
to `a₂ - a₁ ^ 2 / 2 = y₂` in `ZMod p` (`arXiv:2601.18187v1`, Section 2, ). -/
theorem card_quadratic_preimage_pairs_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (y₂ : ZMod p) :
    Nat.card {a₂ : ZMod p // (-2 * y₂ + 2 * a₂) ≠ 0 ∧ IsSquare (-2 * y₂ + 2 * a₂)} = (p - 1) / 2 ∧
    Nat.card {pair : {a₁ : Fin p // a₁ ≠ 0} × Fin p //
      ((pair.2 : ℕ) : ZMod p) - ((pair.1.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂} = p - 1 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_two (by omega)
  refine ⟨?_, ?_⟩
  · let e₁ : {a₂ : ZMod p // (-2 * y₂ + 2 * a₂) ≠ 0 ∧ IsSquare (-2 * y₂ + 2 * a₂)} ≃
        {s : ZMod p // s ≠ 0 ∧ IsSquare s} :=
      { toFun := fun ⟨a₂, h⟩ ↦ ⟨-2 * y₂ + 2 * a₂, h⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨(s + 2 * y₂) * (2 : ZMod p)⁻¹, by
          have hid : -2 * y₂ + 2 * ((s + 2 * y₂) * (2 : ZMod p)⁻¹) = s := by
            field_simp [h2ne]; ring
          rw [hid]; exact hs⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by field_simp [h2ne]; ring)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by field_simp [h2ne]; ring) }
    rw [Nat.card_congr e₁, card_nonzero_squares_zmod p hp3]
  · let e₂ : {a₁ : Fin p // a₁ ≠ 0} ≃
        {pair : {a₁ : Fin p // a₁ ≠ 0} × Fin p //
          ((pair.2 : ℕ) : ZMod p) - ((pair.1.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂} :=
      { toFun := fun a₁ ↦
          let a₂ : Fin p := ⟨(y₂ + ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2).val,
            ZMod.val_lt (y₂ + ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2)⟩
          ⟨(a₁, a₂), by
            change ((a₂ : ℕ) : ZMod p) - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂
            simp [a₂]⟩
        invFun := fun ⟨pair, _⟩ ↦ pair.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨a₁, a₂⟩, ha⟩
          refine Subtype.ext (Prod.ext rfl (Fin.ext ?_))
          have hval : y₂ + ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = ((a₂ : ℕ) : ZMod p) := by
            linear_combination -ha
          change (y₂ + ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2).val = a₂.val
          rw [hval, ZMod.val_natCast_of_lt a₂.isLt] }
    rw [Nat.card_congr (e₂.symm.trans (finPosEquivUnitsZMod p)), Nat.card_eq_fintype_card,
      ZMod.card_units]

/-- For an odd prime `p` and `y₂, a₂ : ZMod p` such that `-2 * y₂ + 2 * a₂` is a nonzero square,
there are exactly `2` choices of `a₁ ≠ 0` (`±a₁`) satisfying `a₂ - a₁ ^ 2 / 2 = y₂` in `ZMod p`
(`arXiv:2601.18187v1`, Section 2, , `main.tex` line 162). -/
theorem card_quadratic_first_digit_preimages_zmod (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (y₂ a₂ : ZMod p) (hsq : (-2 * y₂ + 2 * a₂) ≠ 0 ∧ IsSquare (-2 * y₂ + 2 * a₂)) :
    Nat.card {a₁ : {a₁ : Fin p // a₁ ≠ 0} //
      a₂ - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂} = 2 := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt zero_lt_two (by omega)
  rcases hsq with ⟨hs0, r, hr⟩
  have hr_sq : r ^ 2 = -2 * y₂ + 2 * a₂ := by rw [pow_two, hr]
  have hr0 : r ≠ 0 := fun h ↦ hs0 (by rw [hr, h, mul_zero])
  have hr_ne_neg : r ≠ -r := fun h ↦ by
    have h2r : (2 : ZMod p) * r = 0 := by linear_combination h
    exact (mul_ne_zero h2ne hr0) h2r
  let u₁ : (ZMod p)ˣ := Units.mk0 r hr0
  let u₂ : (ZMod p)ˣ := Units.mk0 (-r) (neg_ne_zero.mpr hr0)
  have hu_iff (a₁ : {a₁ : Fin p // a₁ ≠ 0}) :
      (a₂ - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂) ↔
        (finPosEquivUnitsZMod p a₁ = u₁ ∨ finPosEquivUnitsZMod p a₁ = u₂) := by
    have hsq_iff : (a₂ - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂) ↔
        ((a₁.1 : ℕ) : ZMod p) ^ 2 = r ^ 2 := by
      constructor
      · intro h
        calc ((a₁.1 : ℕ) : ZMod p) ^ 2
            = 2 * (a₂ - (a₂ - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2)) := by
              field_simp [h2ne]; ring
          _ = 2 * (a₂ - y₂) := by rw [h]
          _ = -2 * y₂ + 2 * a₂ := by ring
          _ = r ^ 2 := hr_sq.symm
      · intro h
        rw [h, hr_sq]
        field_simp [h2ne]
        ring
    rw [hsq_iff, sq_eq_sq_iff_eq_or_eq_neg]
    simp only [Units.ext_iff, finPosEquivUnitsZMod, Equiv.coe_fn_mk, Units.val_mk0, u₁, u₂]
  classical
  let e : Bool ≃ {a₁ : {a₁ : Fin p // a₁ ≠ 0} //
      a₂ - ((a₁.1 : ℕ) : ZMod p) ^ 2 / 2 = y₂} :=
    { toFun := fun b ↦ match b with
        | true => ⟨(finPosEquivUnitsZMod p).symm u₁,
            (hu_iff _).mpr (Or.inl ((finPosEquivUnitsZMod p).apply_symm_apply u₁))⟩
        | false => ⟨(finPosEquivUnitsZMod p).symm u₂,
            (hu_iff _).mpr (Or.inr ((finPosEquivUnitsZMod p).apply_symm_apply u₂))⟩
      invFun := fun a₁ ↦ decide (finPosEquivUnitsZMod p a₁.1 = u₁)
      left_inv := fun b ↦ by
        cases b
        · simp only [Equiv.apply_symm_apply, decide_eq_false_iff_not, Units.ext_iff,
            Units.val_mk0, u₂, u₁]
          exact hr_ne_neg.symm
        · simp
      right_inv := fun ⟨a₁, ha₁⟩ ↦ by
        rcases (hu_iff a₁).mp ha₁ with h1 | h2
        · simp only [h1, decide_true]
          exact Subtype.ext (by dsimp only; rw [← h1, Equiv.symm_apply_apply])
        · have hne : u₂ ≠ u₁ := by
            simp only [ne_eq, Units.ext_iff, Units.val_mk0, u₂, u₁]
            exact hr_ne_neg.symm
          simp only [h2, decide_eq_false_iff_not.mpr hne]
          exact Subtype.ext (by dsimp only; rw [← h2, Equiv.symm_apply_apply]) }
  rw [← Nat.card_congr e]
  simp

end ExplicitExpansion

end Papers.arxiv_2601_18187
