module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On the size
   of $h$-fold sumsets", arXiv:2607.29535, https://arxiv.org/abs/2607.29535. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29535.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Sumset Cardinality Formula for Arbitrary Normalized Integer Sets

This module develops the residue-class parameterization and strict record decomposition for any
normalized finite set `A = {0 = a_0 < a_1 < ⋯ < a_k = m}` with `gcd(a_1, ..., a_k) = 1`, proving
Section 2 of *On the size of $h$-fold sumsets*:

1. **Residue configurations (`Finset.residueConfigs`, `Finset.fiberQuotient`,
   `Finset.fiberDefect`, `Finset.minFiberDefect`)**: For each `0 ≤ v < m`, `C_v` consists of
   tuples `x ∈ {0, ..., m - 1}^{k - 1}` with `∑_{j=1}^{k-1} a_j x_j ≡ v (mod m)`. We show `C_v`
   is nonempty from `gcd(a_1, ..., a_k) = 1`, prove `0 ≤ L_v(x)` and `0 ≤ D_v(x)`, and construct
   the finite strict record sequence `(u_{v,i}, d_{v,i})_{1 ≤ i ≤ r_v}` of `t ↦ M_t(v)`.
2. **Minimum-length congruence characterization**: Bound on inner coefficients of minimal
   representations (`Finset.min_coeff_lt_of_shortestRepLen`) and the congruence-class formula
   `ℓ_A(t * m + v) = t + M_t(v)` (`Finset.shortestRepLen_mul_add`).
3. **Interval counting and exact size formula**: Integer half-open and half-infinite level-set
   counts via `(·)_+` (`Int.ncard_Ico_add_le`, `Int.ncard_Ici_add_le`) and the general sumset size
   theorem (`Finset.card_nsmul_normalizedSet`, `Finset.card_nsmul_eq_of_recordSpec`,
   `Finset.card_nsmul_of_normalized`), together with a non-degenerate witness on `{0, 2, 3}`.

## Main declarations

* `Finset.normalizedSet`, `Finset.residueConfigs`, `Finset.residueConfigs_nonempty`: the normalized
  set `A` and nonempty residue-class configurations `C_v`.
* `Finset.fiberQuotient`, `Finset.fiberDefect`, `Finset.minFiberDefect`: the quotient `L_v(x)`,
  defect `D_v(x)`, and minimum defect `M_t(v)`.
* `Finset.recordTimes`, `Finset.recordCount`, `Finset.recordCount_pos_orderEmbOfFin`,
  `Finset.recordTime`, `Finset.recordValue`, `Finset.record_spec_unique`:
  strict record sequence `(u_{v,i}, d_{v,i})`, positivity, and uniqueness.
* `Finset.min_coeff_lt_of_shortestRepLen`: minimal representation coefficient bound (`x_j < m`).
* `Finset.shortestRepLen_mul_add`: `ℓ_A(t * m + v) = t + M_t(v)`.
* `Int.ncard_Ico_add_le`, `Int.ncard_Ici_add_le`: positive-part interval counting formulas.
* `Finset.card_nsmul_normalizedSet`, `Finset.card_nsmul_eq_of_recordSpec`,
  `Finset.card_nsmul_of_normalized`: exact formula for `|hA|`.
* `Finset.card_nsmul_witness_nondegenerate`: concrete check on `{0, 2, 3}` for `h = 2`.

## Source correspondence

* Section 1 and Section 2 (`arXiv:2607.29535`, 2026-07-31):
  Section 1 residue configurations and strict records (`Finset.residueConfigs`,
  `Finset.fiberQuotient`, `Finset.fiberDefect`, `Finset.minFiberDefect`, `Finset.recordTime`,
  `Finset.recordValue`),
  `\label{lema11}` (`Finset.min_coeff_lt_of_shortestRepLen`),
  `\label{lema1}` (`Finset.shortestRepLen_mul_add`),
  `\label{lema2}` (`Int.ncard_Ico_add_le`, `Int.ncard_Ici_add_le`),
  `\label{thm1}` (`Finset.card_nsmul_normalizedSet`, `Finset.card_nsmul_eq_of_recordSpec`,
  `Finset.card_nsmul_of_normalized`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

/-! ### Interval counting lemmas -/

namespace Int

/-- Number of integers `t` with `u ≤ t < U` and `t + d ≤ h`, expressed via `(·)_+` when
`u < U`. -/
theorem ncard_Ico_add_le {u U : ℤ} (huU : u < U) (d h : ℤ) :
    (Set.ncard {t : ℤ | u ≤ t ∧ t < U ∧ t + d ≤ h} : ℤ) =
      (Int.truncChoose (h - u - d + 1) 1 : ℤ) -
        (Int.truncChoose (h - U - d + 1) 1 : ℤ) := by
  have hle : u ≤ U := huU.le
  have hset : {t : ℤ | u ≤ t ∧ t < U ∧ t + d ≤ h} =
      ((Finset.Ico u (min U (h - d + 1)) : Finset ℤ) : Set ℤ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ico]
    omega
  rw [hset, Set.ncard_coe_finset, Int.card_Ico, Int.coe_truncChoose_one,
    Int.coe_truncChoose_one]
  have htoNat : (((min U (h - d + 1) - u).toNat : ℕ) : ℤ) =
      max (min U (h - d + 1) - u) 0 := Int.toNat_eq_max _
  rw [htoNat]
  omega

/-- Number of integers `t ≥ u` with `t + d ≤ h`, expressed via `(·)_+`. -/
theorem ncard_Ici_add_le (u d h : ℤ) :
    (Set.ncard {t : ℤ | u ≤ t ∧ t + d ≤ h} : ℤ) =
      (Int.truncChoose (h - u - d + 1) 1 : ℤ) := by
  have hset : {t : ℤ | u ≤ t ∧ t + d ≤ h} =
      ((Finset.Icc u (h - d) : Finset ℤ) : Set ℤ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    omega
  rw [hset, Set.ncard_coe_finset, Int.card_Icc, Int.coe_truncChoose_one]
  have htoNat : (((h - d + 1 - u).toNat : ℕ) : ℤ) = max (h - d + 1 - u) 0 :=
    Int.toNat_eq_max _
  rw [htoNat]
  ring_nf

end Int

/-! ### Normalized sequences, residue configurations, and defect records -/

namespace Finset

/-- The finite normalized set `A = {a_0, a_1, ..., a_k} ⊆ ℕ` associated to `a : Fin (k + 1) → ℕ`. -/
def normalizedSet {k : ℕ} (a : Fin (k + 1) → ℕ) : Finset ℕ :=
  Finset.univ.image a

theorem normalizedSet_def {k : ℕ} (a : Fin (k + 1) → ℕ) :
    normalizedSet a = Finset.univ.image a := rfl

private lemma one_le_length_of_gcd_eq_one {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1) : 1 ≤ k := by
  by_contra hlt
  have hk0 : k = 0 := by omega
  subst hk0
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
  rw [huniv, Finset.gcd_singleton, ha0] at hgcd
  simp at hgcd

private lemma last_pos_of_strictMono {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hk : 1 ≤ k) :
    0 < a (Fin.last k) := by
  have h0lt : (0 : Fin (k + 1)) < Fin.last k := by
    rw [Fin.lt_def]
    exact hk
  have hlt := ha_mono h0lt
  omega

private def innerFin {k : ℕ} (j : Fin (k - 1)) : Fin (k + 1) :=
  ⟨j.1 + 1, by omega⟩

private lemma innerFin_lt_last {k : ℕ} (j : Fin (k - 1)) : innerFin j < Fin.last k := by
  rw [Fin.lt_def]
  simp only [innerFin, Fin.val_last]
  omega

private lemma sum_fin_succ_split {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k)
    (f : Fin (k + 1) → M) :
    ∑ i : Fin k, f i.succ = (∑ j : Fin (k - 1), f (innerFin j)) + f (Fin.last k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ x : Fin r, f x.castSucc.succ) = ∑ j : Fin (r.succ - 1), f (innerFin j) :=
    Fintype.sum_equiv (finCongr (Nat.succ_sub_one r).symm) _ _ fun _ ↦ rfl
  have h2 : f (Fin.last r).succ = f (Fin.last r.succ) := rfl
  rw [h1, h2]

/-- The finite set `C_v` of tuples `x ∈ {0, ..., m - 1}^{k - 1}` with
`∑_{j=1}^{k-1} a_j x_j ≡ v (mod m)`, where `m = a_k`. -/
def residueConfigs {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) :
    Finset (Fin (k - 1) → Fin (a (Fin.last k))) :=
  Finset.univ.filter fun x ↦
    (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) % a (Fin.last k) = v

theorem residueConfigs_def {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) :
    residueConfigs a v =
      Finset.univ.filter fun x ↦
        (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) % a (Fin.last k) = v :=
  rfl

@[simp]
theorem mem_residueConfigs {k : ℕ} {a : Fin (k + 1) → ℕ} {v : ℕ}
    {x : Fin (k - 1) → Fin (a (Fin.last k))} :
    x ∈ residueConfigs a v ↔
      (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) % a (Fin.last k) = v := by
  rw [residueConfigs_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ x)

private lemma exists_finset_gcd_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    let g : ℕ := s.gcd f
    have hbez : (Nat.gcd (f x) g : ℤ) =
        (f x : ℤ) * (f x : ℤ).gcdA (g : ℤ) + (g : ℤ) * (f x : ℤ).gcdB (g : ℤ) := by
      simpa using Int.gcd_eq_gcd_ab (f x : ℤ) (g : ℤ)
    let c' : ι → ℤ := fun i ↦ if i = x then (f x : ℤ).gcdA (g : ℤ)
      else (f x : ℤ).gcdB (g : ℤ) * c i
    refine ⟨c', ?_⟩
    rw [Finset.sum_insert hx]
    have hsum : ∑ i ∈ s, c' i * (f i : ℤ) =
        (f x : ℤ).gcdB (g : ℤ) * ∑ i ∈ s, c i * (f i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ x := fun heq ↦ hx (heq ▸ hi)
      dsimp only [c']
      rw [ite_eq_right hne]
      ring
    rw [hsum, hc]
    simp only [c', ite_true]
    have hnorm : GCDMonoid.gcd (f x) g = Nat.gcd (f x) g := rfl
    change _ = ((GCDMonoid.gcd (f x) g : ℕ) : ℤ)
    rw [hnorm, hbez]
    ring

/-- Every residue class `v < a_k` has at least one residue configuration in `C_v` when
`a_0 = 0`, `a` is strictly increasing, and `gcd a = 1`. -/
theorem residueConfigs_nonempty {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k)) :
    (residueConfigs a v).Nonempty := by
  have hk : 1 ≤ k := one_le_length_of_gcd_eq_one ha0 hgcd
  let m := a (Fin.last k)
  have hm : 0 < m := last_pos_of_strictMono ha_mono ha0 hk
  obtain ⟨c, hc⟩ := exists_finset_gcd_eq_sum Finset.univ a
  rw [hgcd, Int.ofNat_one] at hc
  have hsplit : ∑ i : Fin (k + 1), c i * (a i : ℤ) =
      c 0 * (a 0 : ℤ) + (∑ j : Fin (k - 1), c (innerFin j) * (a (innerFin j) : ℤ)) +
        c (Fin.last k) * (m : ℤ) := by
    rw [Fin.sum_univ_succ, sum_fin_succ_split hk (fun i ↦ c i * (a i : ℤ))]
    ring
  rw [hsplit, ha0, Int.ofNat_zero, mul_zero, zero_add] at hc
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
  let x : Fin (k - 1) → Fin m := fun j ↦
    ⟨(((v : ℤ) * c (innerFin j)) % (m : ℤ)).toNat, by
      rw [Int.toNat_lt (Int.emod_nonneg _ hmZ)]
      exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hm)⟩
  refine ⟨x, mem_residueConfigs.mpr ?_⟩
  have hmodZ : ((((∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) : ℕ) : ℤ)) % (m : ℤ) =
      (v : ℤ) := by
    have hcongr : (∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * ((x j : ℕ) : ℤ)) % (m : ℤ) =
        (∑ j : Fin (k - 1), (a (innerFin j) : ℤ) * ((v : ℤ) * c (innerFin j))) % (m : ℤ) := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Int.emod_eq_zero_of_dvd (Finset.dvd_sum fun j _ ↦ ?_)
      have hxj : (((x j : ℕ) : ℤ)) = ((v : ℤ) * c (innerFin j)) % (m : ℤ) := by
        simpa [x] using Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ)
      have hdx : (m : ℤ) ∣ (((v : ℤ) * c (innerFin j)) % (m : ℤ) - (v : ℤ) * c (innerFin j)) :=
        Int.dvd_of_emod_eq_zero (by simp)
      have hinner : a ⟨j.1 + 1, by omega⟩ = a (innerFin j) := rfl
      rw [hinner, hxj, ← mul_sub]
      exact dvd_mul_of_dvd_right hdx _
    have hmul_sum : ∑ j : Fin (k - 1), (a (innerFin j) : ℤ) * ((v : ℤ) * c (innerFin j)) =
        (v : ℤ) * (1 - c (Fin.last k) * (m : ℤ)) := by
      have hcomb : ∑ j : Fin (k - 1), (a (innerFin j) : ℤ) * ((v : ℤ) * c (innerFin j)) =
          (v : ℤ) * ∑ j : Fin (k - 1), c (innerFin j) * (a (innerFin j) : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomb]
      have hlin : ∑ j : Fin (k - 1), c (innerFin j) * (a (innerFin j) : ℤ) =
          1 - c (Fin.last k) * (m : ℤ) := by linarith
      rw [hlin]
    push_cast
    rw [hcongr, hmul_sum, show (v : ℤ) * (1 - c (Fin.last k) * (m : ℤ)) =
        (v : ℤ) + (-(v : ℤ) * c (Fin.last k)) * (m : ℤ) by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg v) (Int.ofNat_lt.mpr hv)]
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmodZ)

/-- Quotient integer `L_v(x) = (∑_{j=1}^{k-1} a_j x_j - v) / m` for `x ∈ C_v`. -/
def fiberQuotient {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (x : Fin (k - 1) → Fin (a (Fin.last k))) : ℤ :=
  ((∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ)) - v) / a (Fin.last k)

/-- Defect integer `D_v(x) = ∑_{j=1}^{k-1} x_j - L_v(x)`. -/
def fiberDefect {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (x : Fin (k - 1) → Fin (a (Fin.last k))) : ℤ :=
  (∑ j : Fin (k - 1), (x j : ℤ)) - fiberQuotient a v x

theorem fiberQuotient_def {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (x : Fin (k - 1) → Fin (a (Fin.last k))) :
    fiberQuotient a v x =
      ((∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ)) - v) / a (Fin.last k) := rfl

theorem fiberDefect_def {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (x : Fin (k - 1) → Fin (a (Fin.last k))) :
    fiberDefect a v x = (∑ j : Fin (k - 1), (x j : ℤ)) - fiberQuotient a v x := rfl

/-- Exact divisibility identity `m * L_v(x) + v = ∑_{j=1}^{k-1} a_j x_j` for `x ∈ C_v`. -/
theorem mul_fiberQuotient_add {k : ℕ} {a : Fin (k + 1) → ℕ} {v : ℕ}
    {x : Fin (k - 1) → Fin (a (Fin.last k))} (hx : x ∈ residueConfigs a v) :
    (a (Fin.last k) : ℤ) * fiberQuotient a v x + v =
      ∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ) := by
  have hmod : (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) % a (Fin.last k) = v :=
    mem_residueConfigs.mp hx
  let S : ℕ := ∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)
  have hS_eq : S = a (Fin.last k) * (S / a (Fin.last k)) + v := by
    conv_lhs => rw [← Nat.div_add_mod S (a (Fin.last k)), hmod]
  have hdvd : (a (Fin.last k) : ℤ) ∣
      ((∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ)) - v) := by
    refine ⟨(S / a (Fin.last k) : ℕ), ?_⟩
    have hS_cast :
        (∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ)) = (S : ℤ) := by
      simp [S]
    have hSZ : (S : ℤ) =
        (a (Fin.last k) : ℤ) * ((S / a (Fin.last k) : ℕ) : ℤ) + v := by
      exact_mod_cast hS_eq
    rw [hS_cast]
    linarith
  rw [fiberQuotient_def, Int.mul_ediv_cancel' hdvd]
  ring

/-- Nonnegativity `0 ≤ L_v(x)` for `x ∈ C_v` when `v < a_k`. -/
theorem fiberQuotient_nonneg {k : ℕ} {a : Fin (k + 1) → ℕ} {v : ℕ}
    {x : Fin (k - 1) → Fin (a (Fin.last k))} (hx : x ∈ residueConfigs a v)
    (hv : v < a (Fin.last k)) :
    0 ≤ fiberQuotient a v x := by
  have hm : 0 < a (Fin.last k) := Nat.zero_lt_of_lt hv
  have hmul := mul_fiberQuotient_add hx
  have hsum_nonneg : 0 ≤ ∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  nlinarith

/-- Nonnegativity `0 ≤ D_v(x)` for `x ∈ C_v` when `a` is strictly increasing and `v < a_k`. -/
theorem fiberDefect_nonneg {k : ℕ} {a : Fin (k + 1) → ℕ} (ha_mono : StrictMono a)
    {v : ℕ} {x : Fin (k - 1) → Fin (a (Fin.last k))} (hx : x ∈ residueConfigs a v)
    (hv : v < a (Fin.last k)) :
    0 ≤ fiberDefect a v x := by
  have hm : 0 < a (Fin.last k) := Nat.zero_lt_of_lt hv
  have hmul := mul_fiberQuotient_add hx
  have hsum_le : ∑ j : Fin (k - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ) ≤
      (a (Fin.last k) : ℤ) * ∑ j : Fin (k - 1), (x j : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hlt : a (innerFin j) ≤ a (Fin.last k) := (ha_mono (innerFin_lt_last j)).le
    have hltZ : (a ⟨j.1 + 1, by omega⟩ : ℤ) ≤ a (Fin.last k) := Int.ofNat_le.mpr hlt
    exact mul_le_mul_of_nonneg_right hltZ (Int.natCast_nonneg (x j : ℕ))
  rw [fiberDefect_def]
  nlinarith

/-- Minimum defect `M_t(v) = min { D_v(x) : x ∈ C_v, L_v(x) ≤ t }` in `WithTop ℤ`. -/
def minFiberDefect {k : ℕ} (a : Fin (k + 1) → ℕ) (v t : ℕ) : WithTop ℤ :=
  (((residueConfigs a v).filter fun x ↦ fiberQuotient a v x ≤ t).image (fiberDefect a v)).min

theorem minFiberDefect_def {k : ℕ} (a : Fin (k + 1) → ℕ) (v t : ℕ) :
    minFiberDefect a v t =
      (((residueConfigs a v).filter fun x ↦ fiberQuotient a v x ≤ t).image
        (fiberDefect a v)).min := rfl

/-- Monotonicity: `t ↦ minFiberDefect a v t` is antitone on `ℕ`. -/
theorem minFiberDefect_antitone {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) :
    Antitone (minFiberDefect a v) := by
  intro t₁ t₂ ht
  rw [minFiberDefect_def, minFiberDefect_def]
  refine Finset.le_min fun d hd ↦ Finset.min_le ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hxC, hxL⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxC, le_trans hxL (Int.ofNat_le.mpr ht)⟩)

/-- Upper bound `t_max(v)` on `L_v(x)` across `x ∈ C_v`, after which `M_t(v)` stabilizes. -/
def maxFiberQuotient {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) : ℕ :=
  ((residueConfigs a v).image fun x ↦ (fiberQuotient a v x).toNat).sup id

/-- Every `x ∈ C_v` satisfies `L_v(x) ≤ maxFiberQuotient a v`. -/
theorem fiberQuotient_le_maxFiberQuotient {k : ℕ} {a : Fin (k + 1) → ℕ} {v : ℕ}
    {x : Fin (k - 1) → Fin (a (Fin.last k))} (hx : x ∈ residueConfigs a v) :
    fiberQuotient a v x ≤ maxFiberQuotient a v := by
  have hle : (fiberQuotient a v x).toNat ≤ maxFiberQuotient a v :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hx)
  omega

/-- Stabilization of `minFiberDefect a v t` for all `t ≥ maxFiberQuotient a v`. -/
theorem minFiberDefect_eq_of_maxFiberQuotient_le {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    {t : ℕ} (ht : maxFiberQuotient a v ≤ t) :
    minFiberDefect a v t = minFiberDefect a v (maxFiberQuotient a v) := by
  apply le_antisymm (minFiberDefect_antitone a v ht)
  rw [minFiberDefect_def, minFiberDefect_def]
  refine Finset.le_min fun d hd ↦ Finset.min_le ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hxC, _⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨hxC, fiberQuotient_le_maxFiberQuotient hxC⟩)

/-- Finiteness of `minFiberDefect a v t` for `t ≥ maxFiberQuotient a v` when `C_v` is nonempty. -/
theorem minFiberDefect_ne_top_of_maxFiberQuotient_le {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k)) {t : ℕ} (ht : maxFiberQuotient a v ≤ t) :
    minFiberDefect a v t ≠ ⊤ := by
  obtain ⟨x, hx⟩ := residueConfigs_nonempty ha_mono ha0 hgcd hv
  rw [minFiberDefect_def]
  have hx_mem : x ∈ (residueConfigs a v).filter fun y ↦ fiberQuotient a v y ≤ t :=
    Finset.mem_filter.mpr
      ⟨hx, le_trans (fiberQuotient_le_maxFiberQuotient hx) (Int.ofNat_le.mpr ht)⟩
  have himg : (((residueConfigs a v).filter fun y ↦ fiberQuotient a v y ≤ t).image
      (fiberDefect a v)).Nonempty := ⟨fiberDefect a v x, Finset.mem_image_of_mem _ hx_mem⟩
  intro htop
  rw [Finset.min_eq_top] at htop
  exact himg.ne_empty htop

/-- Strict record times `u_{v,1} < ⋯ < u_{v,r_v}` where `M_t(v)` takes a strictly smaller
finite value. -/
def recordTimes {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) : Finset ℕ :=
  (Finset.range (maxFiberQuotient a v + 1)).filter fun t ↦
    minFiberDefect a v t ≠ ⊤ ∧
      (0 < t → minFiberDefect a v t < minFiberDefect a v (t - 1))

theorem mem_recordTimes {k : ℕ} {a : Fin (k + 1) → ℕ} {v t : ℕ} :
    t ∈ recordTimes a v ↔
      t ≤ maxFiberQuotient a v ∧ minFiberDefect a v t ≠ ⊤ ∧
        (0 < t → minFiberDefect a v t < minFiberDefect a v (t - 1)) := by
  rw [recordTimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Every residue class `v < a_k` has at least one strict record time in `recordTimes a v`. -/
theorem recordTimes_nonempty {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k)) :
    (recordTimes a v).Nonempty := by
  let S := (Finset.range (maxFiberQuotient a v + 1)).filter fun t ↦ minFiberDefect a v t ≠ ⊤
  have hS : S.Nonempty := ⟨maxFiberQuotient a v, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      minFiberDefect_ne_top_of_maxFiberQuotient_le ha_mono ha0 hgcd hv le_rfl⟩⟩
  let u₀ := S.min' hS
  have hu₀_mem := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨u₀, mem_recordTimes.mpr
    ⟨Finset.mem_range_succ_iff.mp hu₀_mem.1, hu₀_mem.2, fun hu₀_pos ↦ ?_⟩⟩
  have hlt : u₀ - 1 < u₀ := Nat.sub_lt hu₀_pos Nat.zero_lt_one
  have hnot : u₀ - 1 ∉ S := fun hmem ↦ not_le_of_gt hlt (S.min'_le _ hmem)
  have ht'_range : u₀ - 1 ∈ Finset.range (maxFiberQuotient a v + 1) :=
    Finset.mem_range.mpr (by have := Finset.mem_range.mp hu₀_mem.1; omega)
  have ht'_top : minFiberDefect a v (u₀ - 1) = ⊤ := by
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨ht'_range, hne⟩)
  rw [ht'_top]
  exact lt_of_le_of_ne le_top hu₀_mem.2

/-- Number of strict records `r_v` for residue class `v`. -/
def recordCount {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) : ℕ :=
  (recordTimes a v).card

/-- Positivity `0 < recordCount a v` for each residue class `v < a_k`. -/
theorem recordCount_pos {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k)) :
    0 < recordCount a v :=
  Finset.card_pos.mpr (recordTimes_nonempty ha_mono ha0 hgcd hv)

/-- Sorted strict record times `u_{v,i}` for `i : Fin (recordCount a v)`. -/
def recordTime {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) (i : Fin (recordCount a v)) : ℕ :=
  (recordTimes a v).orderEmbOfFin rfl i

/-- The record time sequence `i ↦ recordTime a v i` is strictly increasing. -/
theorem strictMono_recordTime {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) :
    StrictMono (recordTime a v) :=
  (recordTimes a v).orderEmbOfFin rfl |>.strictMono

/-- Each `recordTime a v i` belongs to `recordTimes a v`. -/
theorem recordTime_mem {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) (i : Fin (recordCount a v)) :
    recordTime a v i ∈ recordTimes a v :=
  Finset.orderEmbOfFin_mem (recordTimes a v) rfl i

/-- The minimum fiber defect at every strict record time `recordTime a v i` is finite. -/
theorem minFiberDefect_recordTime_ne_top {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (i : Fin (recordCount a v)) :
    minFiberDefect a v (recordTime a v i) ≠ ⊤ :=
  (mem_recordTimes.mp (recordTime_mem a v i)).2.1

/-- Strict record values `d_{v,i} = M_{u_{v,i}}(v)` for `i : Fin (recordCount a v)`. -/
def recordValue {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) (i : Fin (recordCount a v)) : ℤ :=
  (minFiberDefect a v (recordTime a v i)).untop (minFiberDefect_recordTime_ne_top a v i)

@[simp]
theorem coe_recordValue {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) (i : Fin (recordCount a v)) :
    (recordValue a v i : WithTop ℤ) = minFiberDefect a v (recordTime a v i) :=
  WithTop.coe_untop _ _

/-- The record value sequence `i ↦ recordValue a v i` is strictly decreasing. -/
theorem strictAnti_recordValue {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ) :
    StrictAnti (recordValue a v) := by
  intro i₁ i₂ hlt
  have hu : recordTime a v i₁ < recordTime a v i₂ := strictMono_recordTime a v hlt
  have hmem₂ := mem_recordTimes.mp (recordTime_mem a v i₂)
  have hlt_top := hmem₂.2.2 (by omega)
  have hle : recordTime a v i₁ ≤ recordTime a v i₂ - 1 := by omega
  have htrans := lt_of_lt_of_le hlt_top (minFiberDefect_antitone a v hle)
  rw [← coe_recordValue, ← coe_recordValue] at htrans
  exact WithTop.coe_lt_coe.mp htrans

/-- Before the first strict record time `u_{v,0}`, `minFiberDefect a v t = ⊤`. -/
theorem minFiberDefect_eq_top_of_lt_recordTime_zero {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (hr : 0 < recordCount a v) {t : ℕ} (ht : t < recordTime a v ⟨0, hr⟩) :
    minFiberDefect a v t = ⊤ := by
  by_contra hne
  let S := (Finset.range (t + 1)).filter fun s ↦ minFiberDefect a v s ≠ ⊤
  have hS : S.Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t), hne⟩⟩
  let u := S.min' hS
  have hu_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hu_le : u ≤ t := Finset.mem_range_succ_iff.mp hu_mem.1
  have hu_rec : u ∈ recordTimes a v := by
    have hu₀_le := (mem_recordTimes.mp (recordTime_mem a v ⟨0, hr⟩)).1
    refine mem_recordTimes.mpr ⟨le_trans hu_le (le_trans ht.le hu₀_le), hu_mem.2, fun hu_pos ↦ ?_⟩
    have hlt : u - 1 < u := Nat.sub_lt hu_pos Nat.zero_lt_one
    have hs'_not : u - 1 ∉ S := fun hm ↦ not_le_of_gt hlt (S.min'_le _ hm)
    have hs'_top : minFiberDefect a v (u - 1) = ⊤ := by
      by_contra hs'_ne
      exact hs'_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hu_mem.1; omega), hs'_ne⟩)
    rw [hs'_top]
    exact lt_of_le_of_ne le_top hu_mem.2
  have hu_ge : recordTime a v ⟨0, hr⟩ ≤ u := by
    obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin (recordTimes a v) rfl).symm ▸
      (show (u : ℕ) ∈ (recordTimes a v : Set ℕ) from hu_rec)
    exact hj ▸ (strictMono_recordTime a v).monotone
      (show (⟨0, hr⟩ : Fin (recordCount a v)) ≤ j from Nat.zero_le j.1)
  omega

/-- On each half-open record interval `[u_{v,i}, u_{v,i+1})`, `M_t(v)` equals `d_{v,i}`. -/
theorem minFiberDefect_eq_recordValue_between {k : ℕ} (a : Fin (k + 1) → ℕ) (v : ℕ)
    (i : Fin (recordCount a v - 1)) {t : ℕ}
    (ht1 : recordTime a v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t)
    (ht2 : t < recordTime a v ⟨i.1 + 1, by omega⟩) :
    minFiberDefect a v t =
      recordValue a v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ := by
  let i₀ : Fin (recordCount a v) := ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩
  let i₁ : Fin (recordCount a v) := ⟨i.1 + 1, by omega⟩
  apply le_antisymm (coe_recordValue a v i₀ ▸ minFiberDefect_antitone a v ht1)
  by_contra hlt
  push Not at hlt
  have ht1_lt : recordTime a v i₀ < t := by
    refine lt_of_le_of_ne ht1 fun heq ↦ ?_
    have h' : minFiberDefect a v (recordTime a v i₀) < (recordValue a v i₀ : WithTop ℤ) := by
      simpa only [← heq] using hlt
    rw [coe_recordValue a v i₀] at h'
    exact lt_irrefl _ h'
  let S := (Finset.Ioc (recordTime a v i₀) t).filter fun s ↦
    minFiberDefect a v s < recordValue a v i₀
  have hS : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ht1_lt, le_rfl⟩, hlt⟩⟩
  let s := S.min' hS
  have hs_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hs_Ioc := Finset.mem_Ioc.mp hs_mem.1
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs_Ioc.1
  have hs_rec : s ∈ recordTimes a v := by
    have hi₁_le := (mem_recordTimes.mp (recordTime_mem a v i₁)).1
    refine mem_recordTimes.mpr
      ⟨le_trans hs_Ioc.2 (le_trans ht2.le hi₁_le), ne_top_of_lt hs_mem.2, fun _ ↦ ?_⟩
    by_cases hs'_eq : s - 1 = recordTime a v i₀
    · rw [hs'_eq, ← coe_recordValue a v i₀]
      exact hs_mem.2
    · have hs'_Ioc : s - 1 ∈ Finset.Ioc (recordTime a v i₀) t :=
        Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (by omega) (Ne.symm hs'_eq), by omega⟩
      have hs'_not : s - 1 ∉ S := fun hm ↦ not_le_of_gt (by omega : s - 1 < s) (S.min'_le _ hm)
      have hs'_ge : (recordValue a v i₀ : WithTop ℤ) ≤ minFiberDefect a v (s - 1) := by
        by_contra hcontr
        push Not at hcontr
        exact hs'_not (Finset.mem_filter.mpr ⟨hs'_Ioc, hcontr⟩)
      exact lt_of_lt_of_le hs_mem.2 hs'_ge
  have hs_lt_i₁ : s < recordTime a v i₁ := lt_of_le_of_lt hs_Ioc.2 ht2
  have hs_gt_i₀ : recordTime a v i₀ < s := hs_Ioc.1
  obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin (recordTimes a v) rfl).symm ▸
    (show (s : ℕ) ∈ (recordTimes a v : Set ℕ) from hs_rec)
  have hj_eq : recordTime a v j = s := hj
  have hj_gt : i₀ < j := by
    by_contra hj_not
    have hj_le : j ≤ i₀ := not_lt.mp hj_not
    have := (strictMono_recordTime a v).monotone hj_le
    omega
  have hj_lt : j < i₁ := by
    by_contra hj_not
    have hj_ge : i₁ ≤ j := not_lt.mp hj_not
    have := (strictMono_recordTime a v).monotone hj_ge
    omega
  change i.1 < j.1 at hj_gt
  change j.1 < i.1 + 1 at hj_lt
  omega

/-- From the final strict record time onward, `minFiberDefect a v t` stays equal to the last
record value. -/
theorem minFiberDefect_eq_recordValue_last {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k)) {t : ℕ}
    (ht : recordTime a v ⟨recordCount a v - 1,
      Nat.sub_lt (recordCount_pos ha_mono ha0 hgcd hv) Nat.zero_lt_one⟩ ≤ t) :
    minFiberDefect a v t =
      recordValue a v ⟨recordCount a v - 1,
        Nat.sub_lt (recordCount_pos ha_mono ha0 hgcd hv) Nat.zero_lt_one⟩ := by
  let ilast : Fin (recordCount a v) :=
    ⟨recordCount a v - 1, Nat.sub_lt (recordCount_pos ha_mono ha0 hgcd hv) Nat.zero_lt_one⟩
  apply le_antisymm (coe_recordValue a v ilast ▸ minFiberDefect_antitone a v ht)
  let t₀ := min t (maxFiberQuotient a v)
  have ht₀_eq : minFiberDefect a v t₀ = minFiberDefect a v t := by
    dsimp only [t₀]
    rcases le_total t (maxFiberQuotient a v) with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, minFiberDefect_eq_of_maxFiberQuotient_le a v hge]
  have hlast_max : recordTime a v ilast ≤ maxFiberQuotient a v :=
    (mem_recordTimes.mp (recordTime_mem a v ilast)).1
  have ht₀_ge : recordTime a v ilast ≤ t₀ := le_min ht hlast_max
  have ht₀_max : t₀ ≤ maxFiberQuotient a v := min_le_right t _
  rw [← ht₀_eq]
  by_contra hlt
  push Not at hlt
  have ht₀_lt : recordTime a v ilast < t₀ := by
    refine lt_of_le_of_ne ht₀_ge fun heq ↦ ?_
    have h' : minFiberDefect a v (recordTime a v ilast) <
        (recordValue a v ilast : WithTop ℤ) := by
      simpa only [← heq] using hlt
    rw [coe_recordValue a v ilast] at h'
    exact lt_irrefl _ h'
  let S := (Finset.Ioc (recordTime a v ilast) t₀).filter fun s ↦
    minFiberDefect a v s < recordValue a v ilast
  have hS : S.Nonempty := ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨ht₀_lt, le_rfl⟩, hlt⟩⟩
  let s := S.min' hS
  have hs_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hs_Ioc := Finset.mem_Ioc.mp hs_mem.1
  have hs_rec : s ∈ recordTimes a v := by
    refine mem_recordTimes.mpr ⟨le_trans hs_Ioc.2 ht₀_max, ne_top_of_lt hs_mem.2, fun _ ↦ ?_⟩
    by_cases hs'_eq : s - 1 = recordTime a v ilast
    · rw [hs'_eq, ← coe_recordValue a v ilast]
      exact hs_mem.2
    · have hs'_Ioc : s - 1 ∈ Finset.Ioc (recordTime a v ilast) t₀ :=
        Finset.mem_Ioc.mpr ⟨lt_of_le_of_ne (by omega) (Ne.symm hs'_eq), by omega⟩
      have hs'_not : s - 1 ∉ S := fun hm ↦ not_le_of_gt (by omega : s - 1 < s) (S.min'_le _ hm)
      have hs'_ge : (recordValue a v ilast : WithTop ℤ) ≤ minFiberDefect a v (s - 1) := by
        by_contra hcontr
        push Not at hcontr
        exact hs'_not (Finset.mem_filter.mpr ⟨hs'_Ioc, hcontr⟩)
      exact lt_of_lt_of_le hs_mem.2 hs'_ge
  have hs_le_last : s ≤ recordTime a v ilast := by
    have hlast_eq : recordTime a v ilast =
        (recordTimes a v).max' (recordTimes_nonempty ha_mono ha0 hgcd hv) := by
      rw [recordTime]
      exact Finset.orderEmbOfFin_last (s := recordTimes a v) rfl
        (recordCount_pos ha_mono ha0 hgcd hv)
    rw [hlast_eq]
    exact Finset.le_max' _ _ hs_rec
  omega

private lemma recordTimes_eq_image_of_spec {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k))
    {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℕ) (d : Fin r → ℤ)
    (hu_mono : StrictMono u) (hd_anti : StrictAnti d)
    (htop : ∀ t < u ⟨0, hr⟩, minFiberDefect a v t = ⊤)
    (hseg : ∀ i : Fin (r - 1), ∀ t,
      u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t →
        t < u ⟨i.1 + 1, by omega⟩ →
          minFiberDefect a v t = d ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
    (hlast : ∀ t, u ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ≤ t →
      minFiberDefect a v t = d ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) :
    Finset.univ.image u = recordTimes a v := by
  have hval_u : ∀ i : Fin r, minFiberDefect a v (u i) = d i := by
    intro i
    by_cases hilast : i.1 = r - 1
    · rw [show i = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ from Fin.ext hilast]
      exact hlast _ le_rfl
    · have hilt : i.1 < r - 1 := by omega
      have heq := hseg ⟨i.1, hilt⟩ (u i) le_rfl (hu_mono (by simp [Fin.lt_def]))
      have hieq : (⟨i.1, Nat.lt_of_lt_of_le hilt (Nat.sub_le _ 1)⟩ : Fin r) = i := Fin.ext rfl
      simpa only [hieq] using heq
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    have hne_i : minFiberDefect a v (u i) ≠ ⊤ := by
      rw [hval_u i]
      exact WithTop.coe_ne_top
    have hle_max : u i ≤ maxFiberQuotient a v := by
      by_contra hgt
      push Not at hgt
      cases hi0 : i.1 with
      | zero =>
        have h0 : i = ⟨0, hr⟩ := Fin.ext hi0
        have hcontra : minFiberDefect a v (maxFiberQuotient a v) = ⊤ :=
          htop _ (by simpa [h0] using hgt)
        exact minFiberDefect_ne_top_of_maxFiberQuotient_le ha_mono ha0 hgcd hv le_rfl hcontra
      | succ m =>
        have hm_lt : m < r - 1 := by omega
        let im : Fin r := ⟨m, Nat.lt_of_lt_of_le hm_lt (Nat.sub_le _ 1)⟩
        have hdi_lt : d i < d im := hd_anti (by simp [im, Fin.lt_def, hi0])
        have heq_ui : minFiberDefect a v (u i) = minFiberDefect a v (maxFiberQuotient a v) :=
          minFiberDefect_eq_of_maxFiberQuotient_le a v hgt.le
        have hmax_val : minFiberDefect a v (maxFiberQuotient a v) = d im := by
          rcases le_or_gt (u im) (maxFiberQuotient a v) with hle | hgt_m
          · have hieq : i = ⟨m + 1, by omega⟩ := Fin.ext hi0
            exact hseg ⟨m, hm_lt⟩ (maxFiberQuotient a v) hle (by simpa [im, hieq] using hgt)
          · rw [← minFiberDefect_eq_of_maxFiberQuotient_le a v hgt_m.le, hval_u im]
        have hdi_eq : (d i : WithTop ℤ) = (d im : WithTop ℤ) := by
          rw [← hval_u i, heq_ui, hmax_val]
        rw [WithTop.coe_inj] at hdi_eq
        omega
    refine mem_recordTimes.mpr ⟨hle_max, hne_i, fun hu_pos ↦ ?_⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, hr⟩ := Fin.ext hi0
      rw [htop (u i - 1) (by rw [← hi_eq]; omega)]
      exact lt_of_le_of_ne le_top hne_i
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hm_lt : m < r - 1 := by omega
      let im : Fin r := ⟨m, Nat.lt_of_lt_of_le hm_lt (Nat.sub_le _ 1)⟩
      have him_eq : (⟨m + 1, by omega⟩ : Fin r) = i := Fin.ext hm.symm
      have him_lt_u : u im < u i := hu_mono (by simp [im, Fin.lt_def, hm])
      have h1 : u ⟨m, Nat.lt_of_lt_of_le hm_lt (Nat.sub_le _ 1)⟩ ≤ u i - 1 := by
        change u im ≤ u i - 1; omega
      have h2 : u i - 1 < u ⟨m + 1, by omega⟩ := by rw [him_eq]; omega
      rw [hseg ⟨m, hm_lt⟩ (u i - 1) h1 h2, hval_u i, WithTop.coe_lt_coe]
      exact hd_anti (by simp [Fin.lt_def, hm])
  · intro ht
    have ht_mem := mem_recordTimes.mp ht
    have hge0 : u ⟨0, hr⟩ ≤ t := not_lt.mp fun hlt ↦ ht_mem.2.1 (htop t hlt)
    by_contra hnot_img
    let T := Finset.univ.filter fun i : Fin r ↦ u i ≤ t
    have hT : T.Nonempty := ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
    let i := T.max' hT
    have hi_le : u i ≤ t := (Finset.mem_filter.mp (T.max'_mem hT)).2
    have hi_lt : u i < t := lt_of_le_of_ne hi_le fun heq ↦ hnot_img ⟨i, Finset.mem_univ i, heq⟩
    have hi_next : ∀ h : i.1 < r - 1, t < u ⟨i.1 + 1, by omega⟩ := fun hlt ↦ by_contra fun hle ↦ by
      push Not at hle
      have hmax := T.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      change i.1 + 1 ≤ i.1 at hmax
      omega
    have ht_pos : 0 < t := lt_of_le_of_lt (Nat.zero_le _) hi_lt
    have hval_t' : minFiberDefect a v (t - 1) = minFiberDefect a v t := by
      by_cases hilast : i.1 = r - 1
      · have heq : i = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := Fin.ext hilast
        rw [hlast (t - 1) (by rw [← heq]; omega), hlast t (by rw [← heq]; omega)]
      · have hi_lt_r : i.1 < r - 1 := by omega
        have hieq : (⟨i.1, Nat.lt_of_lt_of_le hi_lt_r (Nat.sub_le _ 1)⟩ : Fin r) = i := Fin.ext rfl
        have h1 : u ⟨i.1, Nat.lt_of_lt_of_le hi_lt_r (Nat.sub_le _ 1)⟩ ≤ t - 1 := by
          rw [hieq]; omega
        have h2 : u ⟨i.1, Nat.lt_of_lt_of_le hi_lt_r (Nat.sub_le _ 1)⟩ ≤ t := by
          rw [hieq]; exact hi_lt.le
        rw [hseg ⟨i.1, hi_lt_r⟩ (t - 1) h1
            (Nat.lt_trans (Nat.sub_lt ht_pos Nat.zero_lt_one) (hi_next hi_lt_r)),
          hseg ⟨i.1, hi_lt_r⟩ t h2 (hi_next hi_lt_r)]
    have hlt_rec := ht_mem.2.2 ht_pos
    rw [hval_t'] at hlt_rec
    exact lt_irrefl _ hlt_rec

/-- Any finite strictly increasing/decreasing record specification `(r, u, d)` characterizing
`M_t(v)` coincides uniquely with `(recordCount a v, recordTime a v, recordValue a v)`. -/
theorem record_spec_unique {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    {v : ℕ} (hv : v < a (Fin.last k))
    {r : ℕ} (hr : 1 ≤ r) (u : Fin r → ℕ) (d : Fin r → ℤ)
    (hu_mono : StrictMono u) (hd_anti : StrictAnti d)
    (htop : ∀ t < u ⟨0, hr⟩, minFiberDefect a v t = ⊤)
    (hseg : ∀ i : Fin (r - 1), ∀ t,
      u ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t →
        t < u ⟨i.1 + 1, by omega⟩ →
          minFiberDefect a v t = d ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
    (hlast : ∀ t, u ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ≤ t →
      minFiberDefect a v t = d ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩) :
    r = recordCount a v ∧
      ∀ (i : Fin r) (j : Fin (recordCount a v)), i.1 = j.1 →
        u i = recordTime a v j ∧ d i = recordValue a v j := by
  have himg := recordTimes_eq_image_of_spec ha_mono ha0 hgcd hv hr u d hu_mono hd_anti htop hseg
    hlast
  have hcard : r = recordCount a v := by
    rw [recordCount, ← himg, Finset.card_image_of_injective _ hu_mono.injective, Finset.card_fin]
  have himg_rec : Finset.univ.image (recordTime a v) = recordTimes a v :=
    Finset.image_orderEmbOfFin_univ (recordTimes a v) rfl
  have hord : ∀ n : ℕ, ∀ (hn : n < r), u ⟨n, hn⟩ = recordTime a v ⟨n, hcard ▸ hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let x := u ⟨n, hn⟩
      let y := recordTime a v ⟨n, hcard ▸ hn⟩
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hy_mem : y ∈ Finset.univ.image u := by
          rw [himg, ← himg_rec]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hy_mem
        have hj_lt : j < ⟨n, hn⟩ := by
          by_contra hj_not
          have hle := hu_mono.monotone (not_lt.mp hj_not)
          change u ⟨n, hn⟩ ≤ u j at hle
          omega
        have hj_eq : u j = recordTime a v ⟨j.1, hcard ▸ j.isLt⟩ := ih j.1 hj_lt j.isLt
        have hlt_rec := strictMono_recordTime a v
          (show (⟨j.1, hcard ▸ j.isLt⟩ : Fin (recordCount a v)) < ⟨n, hcard ▸ hn⟩ from hj_lt)
        change recordTime a v ⟨j.1, hcard ▸ j.isLt⟩ < y at hlt_rec
        omega
      · by_contra hgt
        push Not at hgt
        have hx_mem : x ∈ Finset.univ.image (recordTime a v) := by
          rw [himg_rec, ← himg]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx_mem
        have hj_lt : j < ⟨n, hcard ▸ hn⟩ := by
          by_contra hj_not
          have hle := (strictMono_recordTime a v).monotone (not_lt.mp hj_not)
          change recordTime a v ⟨n, hcard ▸ hn⟩ ≤ recordTime a v j at hle
          omega
        have hj_eq : u ⟨j.1, hcard.symm ▸ j.isLt⟩ = recordTime a v j := by
          simpa using (ih j.1 hj_lt (hcard.symm ▸ j.isLt))
        have hlt_u := hu_mono (show (⟨j.1, hcard.symm ▸ j.isLt⟩ : Fin r) < ⟨n, hn⟩ from hj_lt)
        change u ⟨j.1, hcard.symm ▸ j.isLt⟩ < x at hlt_u
        omega
  refine ⟨hcard, fun i j hij ↦ ?_⟩
  have huj : u i = recordTime a v j := by
    rw [show j = ⟨i.1, hcard ▸ i.isLt⟩ from Fin.ext hij.symm]
    exact hord i.1 i.isLt
  refine ⟨huj, ?_⟩
  have hval_u : minFiberDefect a v (u i) = d i := by
    by_cases hilast : i.1 = r - 1
    · rw [show i = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ from Fin.ext hilast]
      exact hlast _ le_rfl
    · have hilt : i.1 < r - 1 := by omega
      have heq := hseg ⟨i.1, hilt⟩ (u i) le_rfl (hu_mono (by simp [Fin.lt_def]))
      have hieq : (⟨i.1, Nat.lt_of_lt_of_le hilt (Nat.sub_le _ 1)⟩ : Fin r) = i := Fin.ext rfl
      simpa only [hieq] using heq
  rw [← WithTop.coe_inj (α := ℤ), coe_recordValue, ← huj, hval_u]

/-! ### Minimal representation bounds and Theorem 1 -/

/-- For a strictly increasing `a : Fin (k + 1) → ℕ` with `a 0 = 0`, every inner coefficient
`x j` (`j : Fin (k - 1)`) in a representation `n = (∑ j, a ⟨j.1 + 1, _⟩ * x j) + a_k * w`
attaining `ℓ_A(n) = ∑ j, x j + w` satisfies `x j < a_k`. -/
theorem min_coeff_lt_of_shortestRepLen {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) {n : ℕ}
    {x : Fin (k - 1) → ℕ} {w : ℕ}
    (hn : n = (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * x j) + a (Fin.last k) * w)
    (hopt : (normalizedSet a).shortestRepLen n = ((∑ j, x j + w : ℕ) : WithTop ℕ)) :
    ∀ j : Fin (k - 1), x j < a (Fin.last k) := by
  intro j₀
  by_contra hge
  push Not at hge
  have hj₀_lt : j₀.1 < k - 1 := j₀.isLt
  have hk : 1 ≤ k := by omega
  let m := a (Fin.last k)
  have hm_lt : a (innerFin j₀) < m := ha_mono (innerFin_lt_last j₀)
  let x' : Fin (k - 1) → ℕ := fun j ↦ if j = j₀ then x j₀ - m else x j
  let w' : ℕ := w + a ⟨j₀.1 + 1, by omega⟩
  have hsum_x : ∑ j : Fin (k - 1), x' j + w' < ∑ j : Fin (k - 1), x j + w := by
    have hdiff : ∑ j : Fin (k - 1), x' j + m = ∑ j : Fin (k - 1), x j := by
      rw [← Finset.add_sum_erase Finset.univ x' (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀, x' j = ∑ j ∈ Finset.univ.erase j₀, x j :=
        Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      simp only [x', ite_true, herase]
      omega
    have hinner_eq : a (innerFin j₀) = a ⟨j₀.1 + 1, by omega⟩ := rfl
    omega
  have hn' : n = (∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * x' j) + m * w' := by
    rw [hn]
    have hx_split : ∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * x j =
        a ⟨j₀.1 + 1, by omega⟩ * x j₀ +
          ∑ j ∈ Finset.univ.erase j₀, a ⟨j.1 + 1, by omega⟩ * x j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)).symm
    have hx'_split : ∑ j : Fin (k - 1), a ⟨j.1 + 1, by omega⟩ * x' j =
        a ⟨j₀.1 + 1, by omega⟩ * (x j₀ - m) +
          ∑ j ∈ Finset.univ.erase j₀, a ⟨j.1 + 1, by omega⟩ * x j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase : ∑ j ∈ Finset.univ.erase j₀, a ⟨j.1 + 1, by omega⟩ * x' j =
          ∑ j ∈ Finset.univ.erase j₀, a ⟨j.1 + 1, by omega⟩ * x j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x', Finset.ne_of_mem_erase hj]
      simp only [x', ite_true, herase]
    have hmul_sub : a ⟨j₀.1 + 1, by omega⟩ * (x j₀ - m) + a ⟨j₀.1 + 1, by omega⟩ * m =
        a ⟨j₀.1 + 1, by omega⟩ * x j₀ := by
      rw [← mul_add, Nat.sub_add_cancel hge]
    have hmul_w : m * w' = a (Fin.last k) * w + a ⟨j₀.1 + 1, by omega⟩ * m := by
      dsimp only [m, w']
      ring
    rw [hx_split, hx'_split, hmul_w]
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let y : Fin (r + 1) → ℕ := Fin.snoc (fun i : Fin r ↦ x' ⟨i.1, by omega⟩) w'
  have hy_sum : ∑ i : Fin (r + 1), y i = ∑ j : Fin (r.succ - 1), x' j + w' := by
    rw [Fin.sum_univ_castSucc]
    have hsum_cast : (∑ i : Fin r, y i.castSucc) = ∑ j : Fin (r.succ - 1), x' j := by
      refine Fintype.sum_equiv (finCongr (Nat.succ_sub_one r).symm) _ _ fun j ↦ ?_
      simp only [y, Fin.snoc_castSucc, finCongr_apply]
      congr 1
    rw [hsum_cast, show y (Fin.last r) = w' from Fin.snoc_last _ _]
  have hy_val : n = ∑ i : Fin (r + 1), a i.succ * y i := by
    rw [hn', Fin.sum_univ_castSucc]
    have hsum_cast : (∑ i : Fin r, a i.castSucc.succ * y i.castSucc) =
        ∑ j : Fin (r.succ - 1), a ⟨j.1 + 1, by omega⟩ * x' j := by
      refine Fintype.sum_equiv (finCongr (Nat.succ_sub_one r).symm) _ _ fun j ↦ ?_
      simp only [y, Fin.snoc_castSucc, finCongr_apply]
      congr 2
    have hlast_eq : (Fin.last r).succ = Fin.last r.succ := Fin.ext (by simp)
    have hm_eq : m = a (Fin.last r.succ) := rfl
    rw [hsum_cast, hlast_eq, ← hm_eq, show y (Fin.last r) = w' from Fin.snoc_last _ _]
  have hle : (normalizedSet a).shortestRepLen n ≤ ((∑ j, x' j + w' : ℕ) : WithTop ℕ) :=
    (shortestRepLen_le_iff_exists_coeffSum ha0 (∑ j, x' j + w') n).mpr
      ⟨y, hy_sum.le, hy_val⟩
  rw [hopt, Nat.cast_le] at hle
  omega

private lemma exists_residueConfig_of_shortestRepLen_mul_add {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) {v : ℕ} (hv : v < a (Fin.last k))
    (t ℓ : ℕ) (hk : 1 ≤ k)
    (hℓ : (ℓ : WithTop ℕ) = (normalizedSet a).shortestRepLen (t * a (Fin.last k) + v)) :
    ∃ x ∈ residueConfigs a v,
      fiberQuotient a v x ≤ t ∧ (ℓ : ℤ) = (t : ℤ) + fiberDefect a v x := by
  obtain ⟨y, hy_le, hy_val⟩ := (shortestRepLen_le_iff_exists_coeffSum ha0 ℓ _).mp hℓ.symm.le
  have hsum_eq_ℓ : ∑ i : Fin k, y i = ℓ := by
    apply le_antisymm hy_le
    by_contra hlt
    push Not at hlt
    have hbad : (normalizedSet a).shortestRepLen (t * a (Fin.last k) + v) ≤
        ((∑ i, y i : ℕ) : WithTop ℕ) :=
      (shortestRepLen_le_iff_exists_coeffSum ha0 (∑ i, y i) _).mpr ⟨y, le_rfl, hy_val⟩
    have hbad_nat : ℓ ≤ ∑ i, y i := by
      rw [← hℓ] at hbad
      exact_mod_cast hbad
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let x₀ : Fin r → ℕ := fun j ↦ y j.castSucc
  let w₀ : ℕ := y (Fin.last r)
  have hx₀_eq : t * a (Fin.last (r + 1)) + v =
      (∑ j : Fin r, a ⟨j.1 + 1, by omega⟩ * x₀ j) + a (Fin.last (r + 1)) * w₀ := by
    rw [hy_val, Fin.sum_univ_castSucc]
    rfl
  have hopt₀ : (normalizedSet a).shortestRepLen (t * a (Fin.last (r + 1)) + v) =
      ((∑ j, x₀ j + w₀ : ℕ) : WithTop ℕ) := by
    have hsum' : ∑ i : Fin r.succ, y i = ∑ j : Fin r, x₀ j + w₀ := Fin.sum_univ_castSucc y
    rw [← hℓ, ← hsum_eq_ℓ, hsum']
  have hlt_x₀ := min_coeff_lt_of_shortestRepLen ha_mono ha0 hx₀_eq hopt₀
  let x : Fin r → Fin (a (Fin.last (r + 1))) := fun j ↦ ⟨x₀ j, hlt_x₀ j⟩
  have hxC : x ∈ residueConfigs a v := by
    rw [mem_residueConfigs]
    have hx_cast : (∑ j : Fin (r.succ - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) =
        ∑ j : Fin r, a ⟨j.1 + 1, by omega⟩ * x₀ j := rfl
    have hmod1 : (t * a (Fin.last (r + 1)) + v) % a (Fin.last (r + 1)) = v := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
    rw [hx_cast, ← hmod1, hx₀_eq, Nat.add_mul_mod_self_left]
  have hmul := mul_fiberQuotient_add hxC
  have hZ : (a (Fin.last (r + 1)) : ℤ) * (t : ℤ) + v =
      (∑ j : Fin (r.succ - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ)) +
        a (Fin.last (r + 1)) * w₀ := by
    have hmul_comm : a (Fin.last (r + 1)) * t = t * a (Fin.last (r + 1)) := mul_comm _ _
    have hsum_cast : (∑ j : Fin (r.succ - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) =
        ∑ j : Fin r, a ⟨j.1 + 1, by omega⟩ * x₀ j := rfl
    have hnat : a (Fin.last (r + 1)) * t + v =
        (∑ j : Fin (r.succ - 1), a ⟨j.1 + 1, by omega⟩ * (x j : ℕ)) +
          a (Fin.last (r + 1)) * w₀ := by
      rw [hsum_cast, hmul_comm, hx₀_eq]
    exact_mod_cast hnat
  have hlw : (w₀ : ℤ) + fiberQuotient a v x = t := by nlinarith
  have hxL : fiberQuotient a v x ≤ t := by omega
  have hℓ_eq : (ℓ : ℤ) = (t : ℤ) + fiberDefect a v x := by
    have hsum_cast : (ℓ : ℤ) = (∑ j : Fin (r.succ - 1), (x j : ℤ)) + w₀ := by
      have hx_cast : (∑ j : Fin (r.succ - 1), (x j : ℤ)) = ∑ i : Fin r, (x₀ i : ℤ) := rfl
      rw [hx_cast, ← hsum_eq_ℓ, Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_sum]
    rw [hsum_cast, fiberDefect_def]
    linarith
  exact ⟨x, hxC, hxL, hℓ_eq⟩

/-- Residue-class decomposition of the shortest representation length: for strictly increasing
`a : Fin (k + 1) → ℕ` with `a 0 = 0` and `v < a_k`, `ℓ_A(t * a_k + v) = t + M_t(v)` in
`WithTop ℤ`. -/
theorem shortestRepLen_mul_add {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) {v : ℕ} (hv : v < a (Fin.last k)) (t : ℕ) :
    ((normalizedSet a).shortestRepLen (t * a (Fin.last k) + v)).map (Nat.cast : ℕ → ℤ) =
      (t : WithTop ℤ) + minFiberDefect a v t := by
  have hk : 1 ≤ k := by
    by_contra hlt
    have hk0 : k = 0 := by omega
    subst hk0
    simp [ha0] at hv
  have hupper : ∀ x ∈ residueConfigs a v, fiberQuotient a v x ≤ t →
      ((normalizedSet a).shortestRepLen (t * a (Fin.last k) + v)).map (Nat.cast : ℕ → ℤ) ≤
        (t : WithTop ℤ) + (fiberDefect a v x : WithTop ℤ) := by
    intro x hx hxL
    have hmul_x := mul_fiberQuotient_add hx
    let w : ℕ := (t - fiberQuotient a v x).toNat
    have hw_eq : (w : ℤ) = (t : ℤ) - fiberQuotient a v x :=
      Int.toNat_of_nonneg (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let y : Fin (r + 1) → ℕ := Fin.snoc (fun j : Fin r ↦ (x j : ℕ)) w
    have hy_sum : (∑ i : Fin (r + 1), (y i : ℤ)) = (t : ℤ) + fiberDefect a v x := by
      rw [Fin.sum_univ_castSucc]
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last, hw_eq, fiberDefect_def]
      have hx_cast : (∑ j : Fin r, ((x j : ℕ) : ℤ)) = ∑ j : Fin (r.succ - 1), (x j : ℤ) := rfl
      rw [hx_cast]
      ring
    have hy_val : t * a (Fin.last (r + 1)) + v = ∑ i : Fin (r + 1), a i.succ * y i := by
      have hZ : ((t * a (Fin.last (r + 1)) + v : ℕ) : ℤ) =
          ((∑ i : Fin (r + 1), a i.succ * y i : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Fin.sum_univ_castSucc]
        simp only [y, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_mul, hw_eq]
        have hsub : (∑ j : Fin r, (a j.castSucc.succ : ℤ) * (x j : ℕ)) =
            ∑ j : Fin (r.succ - 1), (a ⟨j.1 + 1, by omega⟩ : ℤ) * (x j : ℕ) := rfl
        have hlast_eq : (Fin.last r).succ = Fin.last (r + 1) := rfl
        rw [hsub, ← hmul_x, hlast_eq]
        push_cast
        ring
      exact Int.ofNat.inj hZ
    have hmem_rep : (normalizedSet a).shortestRepLen (t * a (Fin.last (r + 1)) + v) ≤
        ∑ i, y i :=
      (shortestRepLen_le_iff_exists_coeffSum ha0 _ _).mpr ⟨y, le_rfl, hy_val⟩
    cases hℓ : (normalizedSet a).shortestRepLen (t * a (Fin.last (r + 1)) + v) with
    | top =>
      rw [hℓ] at hmem_rep
      exact absurd hmem_rep (not_le_of_gt (WithTop.coe_lt_top _))
    | coe ℓ =>
      rw [WithTop.map_coe]
      have htd : ((t : WithTop ℤ) + (fiberDefect a v x : WithTop ℤ)) =
          (((t : ℤ) + fiberDefect a v x : ℤ) : WithTop ℤ) := by norm_cast
      rw [htd, WithTop.coe_le_coe]
      have hmem_nat : ℓ ≤ ∑ i, y i := WithTop.coe_le_coe.mp (hℓ ▸ hmem_rep)
      rw [← Nat.cast_sum] at hy_sum
      omega
  cases hM : minFiberDefect a v t with
  | top =>
    rw [WithTop.add_top]
    by_contra hne
    have hne' : (normalizedSet a).shortestRepLen (t * a (Fin.last k) + v) ≠ ⊤ := by
      intro htop
      rw [htop] at hne
      exact hne rfl
    obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.mp hne'
    obtain ⟨x, hxC, hxL, _⟩ :=
      exists_residueConfig_of_shortestRepLen_mul_add ha_mono ha0 hv t ℓ hk hℓ
    have himg_ne : (((residueConfigs a v).filter fun z ↦ fiberQuotient a v z ≤ t).image
        (fiberDefect a v)).Nonempty :=
      ⟨fiberDefect a v x, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxC, hxL⟩)⟩
    rw [minFiberDefect_def, Finset.min_eq_top] at hM
    exact himg_ne.ne_empty hM
  | coe d =>
    have hne_filter : (((residueConfigs a v).filter fun x ↦ fiberQuotient a v x ≤ t).image
        (fiberDefect a v)).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [minFiberDefect_def, hE, Finset.min_empty] at hM
      exact WithTop.top_ne_coe hM
    obtain ⟨x_opt, hx_opt, hd_opt⟩ := Finset.mem_image.mp (Finset.mem_of_min hM)
    obtain ⟨hx_optC, hx_optL⟩ := Finset.mem_filter.mp hx_opt
    have hle_rhs := hupper x_opt hx_optC hx_optL
    have htd : ((t : WithTop ℤ) + (d : WithTop ℤ)) = (((t : ℤ) + d : ℤ) : WithTop ℤ) := by
      norm_cast
    rw [hd_opt] at hle_rhs
    apply le_antisymm hle_rhs
    have hℓ_ne : (normalizedSet a).shortestRepLen (t * a (Fin.last k) + v) ≠ ⊤ := by
      intro htop
      rw [htop] at hle_rhs
      exact not_le_of_gt (WithTop.coe_lt_top _) hle_rhs
    obtain ⟨ℓ, hℓ⟩ := WithTop.ne_top_iff_exists.mp hℓ_ne
    rw [← hℓ, WithTop.map_coe, htd, WithTop.coe_le_coe]
    obtain ⟨x, hxC, hxL, hℓ_eq⟩ :=
      exists_residueConfig_of_shortestRepLen_mul_add ha_mono ha0 hv t ℓ hk hℓ
    have hd_le_x : d ≤ fiberDefect a v x := by
      rw [← WithTop.coe_le_coe (α := ℤ), ← hM, minFiberDefect_def]
      exact Finset.min_le (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxC, hxL⟩))
    omega

private lemma fibFin_set_eq_union {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0)
    (r : Fin (a (Fin.last k)) → ℕ) (hr : ∀ v, 1 ≤ r v)
    (u : ∀ v, Fin (r v) → ℕ) (d : ∀ v, Fin (r v) → ℤ)
    (htop : ∀ v (t : ℕ), t < u v ⟨0, hr v⟩ → minFiberDefect a v.1 t = ⊤)
    (hseg : ∀ v (i : Fin (r v - 1)) (t : ℕ),
      u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t →
        t < u v ⟨i.1 + 1, by omega⟩ →
          minFiberDefect a v.1 t = d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
    (hlast : ∀ v (t : ℕ), u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ t →
      minFiberDefect a v.1 t = d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩)
    (h : ℕ) (hbound : ∀ n ∈ h • normalizedSet a, n ≤ h * a (Fin.last k))
    (v : Fin (a (Fin.last k))) :
    let m := a (Fin.last k)
    let fibFin : Finset ℕ :=
      (Finset.range (h + 1)).filter fun t : ℕ ↦ t * m + v.1 ∈ h • normalizedSet a
    let Iseg (i : Fin (r v - 1)) : Set ℤ :=
      {z : ℤ | (u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : ℤ) ≤ z ∧
        z < (u v ⟨i.1 + 1, by omega⟩ : ℤ) ∧
        z + d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ (h : ℤ)}
    let Ilast : Set ℤ :=
      {z : ℤ | (u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : ℤ) ≤ z ∧
        z + d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ (h : ℤ)}
    (Int.ofNat '' (fibFin : Set ℕ)) = (⋃ i : Fin (r v - 1), Iseg i) ∪ Ilast := by
  intro m fibFin Iseg Ilast
  have h0_mem : 0 ∈ normalizedSet a := by
    rw [← ha0]
    exact Finset.mem_image_of_mem a (Finset.mem_univ 0)
  have hmem_iff : ∀ t : ℕ, t * m + v.1 ∈ h • normalizedSet a ↔
      (t : WithTop ℤ) + minFiberDefect a v.1 t ≤ ((h : ℤ) : WithTop ℤ) := by
    intro t
    rw [← shortestRepLen_le_iff_mem_nsmul h0_mem]
    have hmap : ((normalizedSet a).shortestRepLen (t * m + v.1) ≤ h) ↔
        ((normalizedSet a).shortestRepLen (t * m + v.1)).map (Nat.cast : ℕ → ℤ) ≤
          ((h : ℤ) : WithTop ℤ) := by
      cases hℓ : (normalizedSet a).shortestRepLen (t * m + v.1) with
      | top => simp
      | coe ℓ =>
        rw [WithTop.map_coe]
        exact ⟨fun hh ↦ WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr (WithTop.coe_le_coe.mp hh)),
          fun hh ↦ WithTop.coe_le_coe.mpr (Int.ofNat_le.mp (WithTop.coe_le_coe.mp hh))⟩
    rw [hmap, shortestRepLen_mul_add ha_mono ha0 v.isLt t]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hle_wt := (hmem_iff t).mp (Finset.mem_filter.mp ht).2
    have hge0 : u v ⟨0, hr v⟩ ≤ t := by
      by_contra hlt
      push Not at hlt
      rw [htop v t hlt, WithTop.add_top] at hle_wt
      exact not_le_of_gt (WithTop.coe_lt_top (h : ℤ)) hle_wt
    let T := Finset.univ.filter fun j : Fin (r v) ↦ u v j ≤ t
    have hT : T.Nonempty := ⟨⟨0, hr v⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge0⟩⟩
    let j := T.max' hT
    have hj_le : u v j ≤ t := (Finset.mem_filter.mp (T.max'_mem hT)).2
    by_cases hj_last : j.1 = r v - 1
    · have hlast_le : u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ t :=
        (Fin.ext hj_last : j = ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩) ▸ hj_le
      rw [hlast v t hlast_le] at hle_wt
      have hle_Z : (t : ℤ) + d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ h := by
        have htd : ((t : WithTop ℤ) +
            (d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : WithTop ℤ)) =
            (((t : ℤ) + d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : ℤ) : WithTop ℤ) := by
          norm_cast
        rw [htd, WithTop.coe_le_coe] at hle_wt
        exact hle_wt
      exact Or.inr ⟨Int.ofNat_le.mpr hlast_le, hle_Z⟩
    · have hj_lt : j.1 < r v - 1 := by omega
      have ht_lt : t < u v ⟨j.1 + 1, by omega⟩ := by
        by_contra hnot
        push Not at hnot
        have hle := T.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        change j.1 + 1 ≤ j.1 at hle
        omega
      have hseg_le : u v ⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.sub_le _ 1)⟩ ≤ t :=
        (Fin.ext rfl : (⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.sub_le _ 1)⟩ : Fin (r v)) = j).symm ▸
          hj_le
      rw [hseg v ⟨j.1, hj_lt⟩ t hseg_le ht_lt] at hle_wt
      have hle_Z : (t : ℤ) + d v ⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.sub_le _ 1)⟩ ≤ h := by
        have htd : ((t : WithTop ℤ) +
            (d v ⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.sub_le _ 1)⟩ : WithTop ℤ)) =
            (((t : ℤ) + d v ⟨j.1, Nat.lt_of_lt_of_le hj_lt (Nat.sub_le _ 1)⟩ : ℤ) :
              WithTop ℤ) := by
          norm_cast
        rw [htd, WithTop.coe_le_coe] at hle_wt
        exact hle_wt
      exact Or.inl (Set.mem_iUnion.mpr ⟨⟨j.1, hj_lt⟩,
        ⟨Int.ofNat_le.mpr hseg_le, Int.ofNat_lt.mpr ht_lt, hle_Z⟩⟩)
  · intro hz
    have hnat_mem : ∀ t : ℕ, (t : WithTop ℤ) + minFiberDefect a v.1 t ≤ ((h : ℤ) : WithTop ℤ) →
        (Int.ofNat t) ∈ Int.ofNat '' (fibFin : Set ℕ) := by
      intro t hle_wt
      have hmemA := (hmem_iff t).mpr hle_wt
      have hle_prod := hbound (t * m + v.1) hmemA
      have ht_le_h : t ≤ h := Nat.le_of_mul_le_mul_right
        (Nat.le_trans (Nat.le_add_right (t * m) v.1) hle_prod) (Nat.zero_lt_of_lt v.isLt)
      exact ⟨t,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le_h), hmemA⟩, rfl⟩
    rcases hz with hz_seg | hz_last
    · obtain ⟨i, hi1, hi2, hi3⟩ := Set.mem_iUnion.mp hz_seg
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hi1)
      refine hnat_mem t ?_
      rw [hseg v i t (Int.ofNat_le.mp hi1) (Int.ofNat_lt.mp hi2)]
      have htd : ((t : WithTop ℤ) +
          (d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : WithTop ℤ)) =
          (((t : ℤ) + d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : ℤ) :
            WithTop ℤ) := by
        norm_cast
      rw [htd, WithTop.coe_le_coe]
      exact hi3
    · obtain ⟨hl1, hl2⟩ := hz_last
      obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) hl1)
      refine hnat_mem t ?_
      rw [hlast v t (Int.ofNat_le.mp hl1)]
      have htd : ((t : WithTop ℤ) +
          (d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : WithTop ℤ)) =
          (((t : ℤ) + d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : ℤ) : WithTop ℤ) := by
        norm_cast
      rw [htd, WithTop.coe_le_coe]
      exact hl2

private lemma fibFin_card_eq {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0)
    (r : Fin (a (Fin.last k)) → ℕ) (hr : ∀ v, 1 ≤ r v)
    (u : ∀ v, Fin (r v) → ℕ) (d : ∀ v, Fin (r v) → ℤ)
    (hu_mono : ∀ v, StrictMono (u v))
    (htop : ∀ v (t : ℕ), t < u v ⟨0, hr v⟩ → minFiberDefect a v.1 t = ⊤)
    (hseg : ∀ v (i : Fin (r v - 1)) (t : ℕ),
      u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t →
        t < u v ⟨i.1 + 1, by omega⟩ →
          minFiberDefect a v.1 t = d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
    (hlast : ∀ v (t : ℕ), u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ t →
      minFiberDefect a v.1 t = d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩)
    (h : ℕ) (hbound : ∀ n ∈ h • normalizedSet a, n ≤ h * a (Fin.last k))
    (v : Fin (a (Fin.last k))) :
    let m := a (Fin.last k)
    let fibFin : Finset ℕ :=
      (Finset.range (h + 1)).filter fun t : ℕ ↦ t * m + v.1 ∈ h • normalizedSet a
    ((fibFin.card : ℕ) : ℤ) =
      ∑ i : Fin (r v - 1),
          (Int.truncChoose ((h : ℤ) - u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ -
            d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) -
        ∑ i : Fin (r v - 1),
          (Int.truncChoose ((h : ℤ) - u v ⟨i.1 + 1, by omega⟩ -
            d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) +
        (Int.truncChoose ((h : ℤ) - u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ -
          d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ + 1) 1 : ℤ) := by
  classical
  intro m fibFin
  let Iseg (i : Fin (r v - 1)) : Set ℤ :=
    {z : ℤ | (u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : ℤ) ≤ z ∧
      z < (u v ⟨i.1 + 1, by omega⟩ : ℤ) ∧
      z + d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ (h : ℤ)}
  let Ilast : Set ℤ :=
    {z : ℤ | (u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ : ℤ) ≤ z ∧
      z + d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ (h : ℤ)}
  have hset_eq : (Int.ofNat '' (fibFin : Set ℕ)) = (⋃ i : Fin (r v - 1), Iseg i) ∪ Ilast :=
    fibFin_set_eq_union ha_mono ha0 r hr u d htop hseg hlast h hbound v
  have hfin_amb : (Int.ofNat '' (fibFin : Set ℕ)).Finite := (Finset.finite_toSet _).image _
  have hfin_seg : ∀ i : Fin (r v - 1), (Iseg i).Finite := fun i ↦
    hfin_amb.subset fun z hz ↦ hset_eq ▸ Or.inl (Set.mem_iUnion.mpr ⟨i, hz⟩)
  have hfin_last : Ilast.Finite := hfin_amb.subset fun z hz ↦ hset_eq ▸ Or.inr hz
  have hfin_union : (⋃ i : Fin (r v - 1), Iseg i).Finite := Set.finite_iUnion hfin_seg
  have hdisj_seg : ∀ {i₁ i₂ : Fin (r v - 1)}, i₁ ≠ i₂ → Disjoint (Iseg i₁) (Iseg i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmono := (hu_mono v).monotone
        (show (⟨i₁.1 + 1, by omega⟩ : Fin (r v)) ≤ ⟨i₂.1, by omega⟩ by simp [Fin.le_def]; omega)
      exact lt_irrefl z (lt_of_lt_of_le hz₁.2.1 (le_trans (Int.ofNat_le.mpr hmono) hz₂.1))
    · have hmono := (hu_mono v).monotone
        (show (⟨i₂.1 + 1, by omega⟩ : Fin (r v)) ≤ ⟨i₁.1, by omega⟩ by simp [Fin.le_def]; omega)
      exact lt_irrefl z (lt_of_lt_of_le hz₂.2.1 (le_trans (Int.ofNat_le.mpr hmono) hz₁.1))
  have hdisj_last : Disjoint (⋃ i : Fin (r v - 1), Iseg i) Ilast := by
    rw [Set.disjoint_left]
    intro z hz_u hz_l
    obtain ⟨i, hz_i⟩ := Set.mem_iUnion.mp hz_u
    have hmono := (hu_mono v).monotone
      (show (⟨i.1 + 1, by omega⟩ : Fin (r v)) ≤ ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ by
        simp only [Fin.le_def]; omega)
    exact lt_irrefl z (lt_of_lt_of_le hz_i.2.1 (le_trans (Int.ofNat_le.mpr hmono) hz_l.1))
  have hncard_bi : ∀ s : Finset (Fin (r v - 1)),
      Set.ncard (⋃ i ∈ s, Iseg i) = ∑ i ∈ s, Set.ncard (Iseg i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
      have hdisj : Disjoint (Iseg i) (⋃ j ∈ s, Iseg j) := by
        rw [Set.disjoint_iUnion_right]; intro j
        rw [Set.disjoint_iUnion_right]; intro hj
        exact hdisj_seg fun heq ↦ hi (heq ▸ hj)
      rw [Set.ncard_union_eq hdisj (hfin_seg i)
        (Set.finite_iUnion fun j ↦ Set.finite_iUnion fun _ ↦ hfin_seg j), ih]
  have hncard_all : fibFin.card = (∑ i : Fin (r v - 1), Set.ncard (Iseg i)) + Set.ncard Ilast := by
    have hinj : Function.Injective Int.ofNat := fun a b hab ↦ Int.ofNat.inj hab
    calc fibFin.card = Set.ncard (fibFin : Set ℕ) := (Set.ncard_coe_finset _).symm
      _ = Set.ncard (Int.ofNat '' (fibFin : Set ℕ)) := (Set.ncard_image_of_injective _ hinj).symm
      _ = Set.ncard ((⋃ i : Fin (r v - 1), Iseg i) ∪ Ilast) := by rw [hset_eq]
      _ = Set.ncard (⋃ i : Fin (r v - 1), Iseg i) + Set.ncard Ilast :=
        Set.ncard_union_eq hdisj_last hfin_union hfin_last
      _ = (∑ i : Fin (r v - 1), Set.ncard (Iseg i)) + Set.ncard Ilast := by
        have huniv_eq : (⋃ i : Fin (r v - 1), Iseg i) =
            ⋃ i ∈ (Finset.univ : Finset (Fin (r v - 1))), Iseg i := by ext z; simp
        rw [huniv_eq, hncard_bi Finset.univ]
  have hncardZ : ((fibFin.card : ℕ) : ℤ) =
      (∑ i : Fin (r v - 1), (Set.ncard (Iseg i) : ℤ)) + (Set.ncard Ilast : ℤ) := by
    exact_mod_cast hncard_all
  rw [hncardZ, show (Set.ncard Ilast : ℤ) =
    (Int.truncChoose ((h : ℤ) - u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ -
      d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ + 1) 1 : ℤ) from
    Int.ncard_Ici_add_le _ _ (h : ℤ)]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt_u : (u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ : ℤ) <
      (u v ⟨i.1 + 1, by omega⟩ : ℤ) :=
    Int.ofNat_lt.mpr (hu_mono v (by simp only [Fin.lt_def]; omega))
  exact Int.ncard_Ico_add_le hlt_u _ (h : ℤ)

/-- Exact size of `h • normalizedSet a` for strictly increasing `a` with `a 0 = 0`, `gcd a = 1`,
and any record family `(r, u, d)` satisfying the piecewise specification for `minFiberDefect a v.1`.
-/
theorem card_nsmul_eq_of_recordSpec {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1)
    (r : Fin (a (Fin.last k)) → ℕ) (hr : ∀ v, 1 ≤ r v)
    (u : ∀ v, Fin (r v) → ℕ) (d : ∀ v, Fin (r v) → ℤ)
    (hu_mono : ∀ v, StrictMono (u v))
    (htop : ∀ v (t : ℕ), t < u v ⟨0, hr v⟩ → minFiberDefect a v.1 t = ⊤)
    (hseg : ∀ v (i : Fin (r v - 1)) (t : ℕ),
      u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ ≤ t →
        t < u v ⟨i.1 + 1, by omega⟩ →
          minFiberDefect a v.1 t = d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩)
    (hlast : ∀ v (t : ℕ), u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ ≤ t →
      minFiberDefect a v.1 t = d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩)
    (h : ℕ) :
    ((h • normalizedSet a).card : ℤ) =
      ∑ v : Fin (a (Fin.last k)),
        (∑ i : Fin (r v - 1),
            (Int.truncChoose ((h : ℤ) - u v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ -
              d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) -
          ∑ i : Fin (r v - 1),
            (Int.truncChoose ((h : ℤ) - u v ⟨i.1 + 1, by omega⟩ -
              d v ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) +
          (Int.truncChoose ((h : ℤ) - u v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ -
            d v ⟨r v - 1, Nat.sub_lt (hr v) Nat.zero_lt_one⟩ + 1) 1 : ℤ)) := by
  have hk : 1 ≤ k := one_le_length_of_gcd_eq_one ha0 hgcd
  let m := a (Fin.last k)
  have hm_pos : 0 < m := last_pos_of_strictMono ha_mono ha0 hk
  have hbound : ∀ n ∈ h • normalizedSet a, n ≤ h * m := by
    intro n hn
    obtain ⟨x, hx_le, rfl⟩ := (mem_nsmul_iff_exists_coeffSum ha0 h n).mp hn
    calc ∑ j : Fin k, a j.succ * x j
        ≤ ∑ j : Fin k, m * x j :=
          Finset.sum_le_sum fun j _ ↦
            Nat.mul_le_mul_right (x j) (ha_mono.monotone (by simp [Fin.le_def]))
      _ = m * ∑ j : Fin k, x j := (Finset.mul_sum Finset.univ x m).symm
      _ ≤ m * h := Nat.mul_le_mul_left m hx_le
      _ = h * m := mul_comm m h
  let fibFin (v : Fin m) : Finset ℕ :=
    (Finset.range (h + 1)).filter fun t : ℕ ↦ t * m + v.1 ∈ h • normalizedSet a
  have hpart : (h • normalizedSet a).card = ∑ v : Fin m, (fibFin v).card := by
    have hsplit := Finset.card_eq_sum_card_fiberwise
      (f := fun n : ℕ ↦ (⟨n % m, Nat.mod_lt n hm_pos⟩ : Fin m))
      (s := h • normalizedSet a) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    rw [hsplit]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.card_bij (fun n _ ↦ n / m) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnA, hnmod⟩ := Finset.mem_filter.mp hn
      have hdiv_lt : n / m ≤ h := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hbound n hnA)
      have hv_eq : n % m = v.1 := congrArg Fin.val hnmod
      have hrebuild : n / m * m + v.1 = n := by
        rw [← hv_eq, mul_comm (n / m) m]
        exact Nat.div_add_mod n m
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_lt), ?_⟩
      rwa [hrebuild]
    · intro n₁ hn₁ n₂ hn₂ heq
      have hm1 : n₁ % m = v.1 := congrArg Fin.val (Finset.mem_filter.mp hn₁).2
      have hm2 : n₂ % m = v.1 := congrArg Fin.val (Finset.mem_filter.mp hn₂).2
      calc n₁ = m * (n₁ / m) + n₁ % m := (Nat.div_add_mod n₁ m).symm
        _ = m * (n₂ / m) + n₂ % m := by rw [heq, hm1, hm2]
        _ = n₂ := Nat.div_add_mod n₂ m
    · intro t ht
      obtain ⟨_, htm⟩ := Finset.mem_filter.mp ht
      refine ⟨t * m + v.1, Finset.mem_filter.mpr ⟨htm, Fin.ext ?_⟩, ?_⟩
      · change (t * m + v.1) % m = v.1
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
      · rw [mul_comm t m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt v.isLt, add_zero]
  have hpartZ : ((h • normalizedSet a).card : ℤ) = ∑ v : Fin m, ((fibFin v).card : ℤ) := by
    exact_mod_cast hpart
  rw [hpartZ]
  exact Finset.sum_congr rfl fun v _ ↦
    fibFin_card_eq ha_mono ha0 r hr u d hu_mono htop hseg hlast h hbound v

/-- Exact size of `h • normalizedSet a` for strictly increasing `a` with `a 0 = 0` and
`gcd a = 1`, expressed directly via the canonical strict records
`(recordCount a v.1, recordTime a v.1, recordValue a v.1)`. -/
theorem card_nsmul_normalizedSet {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha_mono : StrictMono a) (ha0 : a 0 = 0) (hgcd : Finset.univ.gcd a = 1) (h : ℕ) :
    ((h • normalizedSet a).card : ℤ) =
      ∑ v : Fin (a (Fin.last k)),
        (∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((h : ℤ) -
              recordTime a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) -
          ∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((h : ℤ) - recordTime a v.1 ⟨i.1 + 1, by omega⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) +
          (Int.truncChoose ((h : ℤ) -
            recordTime a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos ha_mono ha0 hgcd v.isLt) Nat.zero_lt_one⟩ -
            recordValue a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos ha_mono ha0 hgcd v.isLt) Nat.zero_lt_one⟩ + 1) 1 :
              ℤ)) :=
  card_nsmul_eq_of_recordSpec ha_mono ha0 hgcd
    (fun v ↦ recordCount a v.1) (fun v ↦ recordCount_pos ha_mono ha0 hgcd v.isLt)
    (fun v ↦ recordTime a v.1) (fun v ↦ recordValue a v.1)
    (fun v ↦ strictMono_recordTime a v.1)
    (fun v _ ht ↦ minFiberDefect_eq_top_of_lt_recordTime_zero a v.1
      (recordCount_pos ha_mono ha0 hgcd v.isLt) ht)
    (fun v i _ ht1 ht2 ↦ minFiberDefect_eq_recordValue_between a v.1 i ht1 ht2)
    (fun v _ ht ↦ minFiberDefect_eq_recordValue_last ha_mono ha0 hgcd v.isLt ht)
    h

private lemma orderEmbOfFin_zero_eq_zero {A : Finset ℕ} (h0 : 0 ∈ A) (hcard : 1 < A.card) :
    A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm 0 = 0 := by
  have hk := (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm
  have hmem : (0 : ℕ) ∈ Set.range (A.orderEmbOfFin hk) := by
    rw [Finset.range_orderEmbOfFin A hk]
    exact Finset.mem_coe.mpr h0
  obtain ⟨j, hj⟩ := hmem
  have hle := (A.orderEmbOfFin hk).monotone (Fin.zero_le j)
  omega

private lemma normalizedSet_orderEmbOfFin {A : Finset ℕ} (hcard : 1 < A.card) :
    normalizedSet (A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm) = A := by
  have hk := (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm
  rw [normalizedSet_def]
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact Finset.orderEmbOfFin_mem A hk i
  · intro hx
    have hmem : x ∈ Set.range (A.orderEmbOfFin hk) := by
      rw [Finset.range_orderEmbOfFin A hk]
      exact Finset.mem_coe.mpr hx
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Finset.mem_univ i, hi⟩

private lemma gcd_orderEmbOfFin_eq {A : Finset ℕ} (hcard : 1 < A.card) (hgcd : A.gcd id = 1) :
    Finset.univ.gcd (A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm) = 1 := by
  have hk := (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm
  have hcomp : (Finset.univ.image (A.orderEmbOfFin hk)).gcd id =
      Finset.univ.gcd (A.orderEmbOfFin hk) :=
    Finset.gcd_image Finset.univ
  rw [← hcomp, ← normalizedSet_def, normalizedSet_orderEmbOfFin hcard, hgcd]

/-- Positivity of `recordCount` along the increasing enumeration `A.orderEmbOfFin` of a normalized
finite set `A : Finset ℕ` (`0 ∈ A`, `1 < #A`, `A.gcd id = 1`). -/
theorem recordCount_pos_orderEmbOfFin {A : Finset ℕ} (h0 : 0 ∈ A) (hcard : 1 < A.card)
    (hgcd : A.gcd id = 1) {v : ℕ}
    (hv : v < (A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm)
      (Fin.last (A.card - 1))) :
    0 < recordCount (A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm) v :=
  recordCount_pos (A.orderEmbOfFin _).strictMono (orderEmbOfFin_zero_eq_zero h0 hcard)
    (gcd_orderEmbOfFin_eq hcard hgcd) hv

/-- Normalized `Finset ℕ` sumset cardinality formula: for any `A : Finset ℕ` with `0 ∈ A`,
`1 < A.card`, and `A.gcd id = 1`, enumerating `A` in strictly increasing order `a` yields the
exact strict-record cardinality formula for `h • A`. -/
theorem card_nsmul_of_normalized {A : Finset ℕ} (h0 : 0 ∈ A) (hcard : 1 < A.card)
    (hgcd : A.gcd id = 1) (h : ℕ) :
    let a : Fin ((A.card - 1) + 1) → ℕ :=
      A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm
    ((h • A).card : ℤ) =
      ∑ v : Fin (a (Fin.last (A.card - 1))),
        (∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((h : ℤ) -
              recordTime a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) -
          ∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((h : ℤ) - recordTime a v.1 ⟨i.1 + 1, by omega⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) +
          (Int.truncChoose ((h : ℤ) -
            recordTime a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos_orderEmbOfFin h0 hcard hgcd v.isLt)
                Nat.zero_lt_one⟩ -
            recordValue a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos_orderEmbOfFin h0 hcard hgcd v.isLt)
                Nat.zero_lt_one⟩ + 1) 1 : ℤ)) := by
  dsimp only
  set a := A.orderEmbOfFin (Nat.sub_add_cancel (Nat.le_of_lt hcard)).symm
  have hnorm := normalizedSet_orderEmbOfFin hcard
  have heq : ((h • A).card : ℤ) = ((h • normalizedSet (a : Fin ((A.card - 1) + 1) → ℕ)).card : ℤ) :=
    by rw [hnorm]
  rw [heq]
  exact card_nsmul_normalizedSet a.strictMono (orderEmbOfFin_zero_eq_zero h0 hcard)
    (gcd_orderEmbOfFin_eq hcard hgcd) h

/-- Non-degenerate intended-domain witness on `A = {0, 2, 3}` (`a = ![0, 2, 3]`): checks every
hypothesis of `card_nsmul_normalizedSet` and evaluates `#(2 • {0, 2, 3}) = 6` against the
strict-record formula. -/
theorem card_nsmul_witness_nondegenerate :
    let a : Fin 3 → ℕ := ![0, 2, 3]
    StrictMono a ∧ a 0 = 0 ∧ Finset.univ.gcd a = 1 ∧
      normalizedSet a = ({0, 2, 3} : Finset ℕ) ∧
      ((2 • normalizedSet a).card : ℤ) = 6 ∧
      (∑ v : Fin (a (Fin.last 2)),
        (∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((2 : ℤ) -
              recordTime a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) -
          ∑ i : Fin (recordCount a v.1 - 1),
            (Int.truncChoose ((2 : ℤ) - recordTime a v.1 ⟨i.1 + 1, by omega⟩ -
              recordValue a v.1 ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ 1)⟩ + 1) 1 : ℤ) +
          (Int.truncChoose ((2 : ℤ) -
            recordTime a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos
                (by decide : StrictMono a) rfl (by decide) v.isLt) Nat.zero_lt_one⟩ -
            recordValue a v.1 ⟨recordCount a v.1 - 1,
              Nat.sub_lt (recordCount_pos
                (by decide : StrictMono a) rfl (by decide) v.isLt) Nat.zero_lt_one⟩ + 1) 1 :
              ℤ))) = 6 := by
  let a : Fin 3 → ℕ := ![0, 2, 3]
  have ha_mono : StrictMono a := by decide
  have ha0 : a 0 = 0 := rfl
  have hgcd : Finset.univ.gcd a = 1 := by decide
  have hnorm : normalizedSet a = ({0, 2, 3} : Finset ℕ) := by decide
  have hcard : ((2 • normalizedSet a).card : ℤ) = 6 := by
    rw [hnorm]
    decide
  have hthm := card_nsmul_normalizedSet ha_mono ha0 hgcd 2
  refine ⟨ha_mono, ha0, hgcd, hnorm, hcard, ?_⟩
  simpa only [Nat.cast_ofNat] using hthm.symm.trans hcard

end Finset
