module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Mian, Shayaan Siddique,
   "Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of
   $\mathbb{Z}$ Has lcm Exceeding 10000", arXiv:2607.25628 (v1),
   https://arxiv.org/abs/2607.25628v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25628.AbundancyFloor

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Chinese-Remainder Capacity Bounds, Monotone Relaxation, and Certificate Engine

This module formalizes the general capacity-certificate machinery of Section 4.4 (Step 4) of Mian
and Siddique (`arXiv:2607.25628v1`) under standard Lean axioms: pairwise-coprime product
divisibility over `ℕ`, the Chinese-Remainder uncovered-point lower bound (`uncovered_card_ge`),
monotone relaxation across coprime subfamilies (`capacity_prod_relax`), the adversary-free capacity
exclusion theorem over `[0, N)` and `ℤ` (`capacity_exclusion`, `capacity_exclusion_int`), and the
decidable paired-divisor certificate engine (`capacityCertHolds`, `no_covering_lcm_dvd_of_cert`,
`not_capacity_ineq_of_refute`).

## Main declarations

- `Papers.arxiv_2607_25628.prod_dvd_of_coprime`,
  `Papers.arxiv_2607_25628.prod_dvd_of_pairwise_coprime`: coprime product divisibility in `ℕ`.
- `Papers.arxiv_2607_25628.uncoveredFinset`, `Papers.arxiv_2607_25628.uncoveredModuliFinset`,
  `Papers.arxiv_2607_25628.uncovered_card_ge`,
  `Papers.arxiv_2607_25628.uncoveredModuliFinset_card_ge`: CRT lower bound on uncovered points.
- `Papers.arxiv_2607_25628.capacity_prod_relax`, `Papers.arxiv_2607_25628.capacity_exclusion`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_of_capacity`,
  `Papers.arxiv_2607_25628.capacity_exclusion_int`: monotone relaxation and adversary-free
  capacity exclusion theorems.
- `Papers.arxiv_2607_25628.capacityCertHolds`,
  `Papers.arxiv_2607_25628.no_covering_lcm_dvd_of_cert`,
  `Papers.arxiv_2607_25628.not_isCoveringNumber_of_cert`,
  `Papers.arxiv_2607_25628.not_capacity_ineq_of_refute`: decidable certificate evaluation and
  refutation helpers via `sigmaPair`.

## Source correspondence

From `erdos7-odd-covering.tex` (`arXiv:2607.25628v1`):
- Section 4.4 (`\label{sec:capacity}`, lines 380–433): `\label{lem:capacity}`
  (`uncovered_card_ge`, `uncoveredModuliFinset_card_ge`), `prod_dvd_of_coprime` (lines 403–405),
  `capacity_prod_relax` (lines 412–415), `\label{thm:capacity}` and `\label{eq:capacity}`
  (`capacity_exclusion`, `capacity_exclusion_int`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25628

open scoped BigOperators Function

section CoprimeProductDivisibility

/-- Over `ℕ`, if a finite family `(d i)_{i ∈ T}` is pairwise coprime and each `d i` divides `N`,
then `∏ i ∈ T, d i` divides `N`. -/
theorem prod_dvd_of_coprime {ι : Type*} {T : Finset ι} {d : ι → ℕ} {N : ℕ}
    (hcop : Set.Pairwise (T : Set ι) (Nat.Coprime on d)) (hdvd : ∀ i ∈ T, d i ∣ N) :
    (∏ i ∈ T, d i) ∣ N := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
      have hcop_s : Set.Pairwise (s : Set ι) (Nat.Coprime on d) :=
        hcop.mono fun _ hx ↦ Finset.mem_insert_of_mem hx
      have hcop_prod : Nat.Coprime (d a) (∏ i ∈ s, d i) :=
        Nat.coprime_prod_right_iff.mpr fun i hi ↦
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
            (by rintro rfl; exact has hi)
      rw [Finset.prod_insert has]
      exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih hcop_s fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))

/-- Specialized `Finset ℕ` form of `prod_dvd_of_coprime`. -/
theorem prod_dvd_of_pairwise_coprime {T : Finset ℕ} {N : ℕ}
    (hcop : Set.Pairwise (T : Set ℕ) Nat.Coprime) (hdvd : ∀ d ∈ T, d ∣ N) :
    (∏ d ∈ T, d) ∣ N :=
  prod_dvd_of_coprime hcop hdvd

end CoprimeProductDivisibility

section CRTUncoveredBound

/-- Points of `[0, N)` left uncovered by an indexed family of congruence classes `(d i, r i)`. -/
def uncoveredFinset {ι : Type*} [Fintype ι] (N : ℕ) (d : ι → ℕ) (r : ι → ℤ) : Finset ℕ :=
  (Finset.range N).filter fun x : ℕ ↦ ∀ i : ι, ¬ (d i : ℤ) ∣ ((x : ℤ) - r i)

lemma uncoveredFinset_def {ι : Type*} [Fintype ι] (N : ℕ) (d : ι → ℕ) (r : ι → ℤ) :
    uncoveredFinset N d r =
      (Finset.range N).filter fun x : ℕ ↦ ∀ i : ι, ¬ (d i : ℤ) ∣ ((x : ℤ) - r i) := by rfl

@[simp, grind =]
theorem mem_uncoveredFinset {ι : Type*} [Fintype ι] {N : ℕ} {d : ι → ℕ} {r : ι → ℤ} {x : ℕ} :
    x ∈ uncoveredFinset N d r ↔ x < N ∧ ∀ i : ι, ¬ (d i : ℤ) ∣ ((x : ℤ) - r i) := by
  simp [uncoveredFinset]

/-- Points of `[0, N)` left uncovered by congruence classes `(d, r d)` for `d ∈ S`. -/
def uncoveredModuliFinset (N : ℕ) (S : Finset ℕ) (r : ℕ → ℤ) : Finset ℕ :=
  (Finset.range N).filter fun x : ℕ ↦ ∀ d ∈ S, ¬ (d : ℤ) ∣ ((x : ℤ) - r d)

lemma uncoveredModuliFinset_def (N : ℕ) (S : Finset ℕ) (r : ℕ → ℤ) :
    uncoveredModuliFinset N S r =
      (Finset.range N).filter fun x : ℕ ↦ ∀ d ∈ S, ¬ (d : ℤ) ∣ ((x : ℤ) - r d) := by rfl

@[simp, grind =]
theorem mem_uncoveredModuliFinset {N : ℕ} {S : Finset ℕ} {r : ℕ → ℤ} {x : ℕ} :
    x ∈ uncoveredModuliFinset N S r ↔ x < N ∧ ∀ d ∈ S, ¬ (d : ℤ) ∣ ((x : ℤ) - r d) := by
  simp [uncoveredModuliFinset]

private def avoidingResidues (m : ℕ) (a : ℤ) : Finset ℕ :=
  (Finset.range m).filter fun y : ℕ ↦ ¬ (m : ℤ) ∣ ((y : ℤ) - a)

private lemma card_avoidingResidues {m : ℕ} (hm : 1 < m) (a : ℤ) :
    (avoidingResidues m a).card = m - 1 := by
  have hm_int : (0 : ℤ) < (m : ℤ) := by omega
  let y₀ : ℕ := (a % (m : ℤ)).toNat
  have hy₀_cast : (y₀ : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hm_int.ne')
  have hy₀_lt : y₀ < m := by have := Int.emod_lt_of_pos a hm_int; omega
  have heq : avoidingResidues m a = (Finset.range m).erase y₀ := by
    ext y
    simp only [avoidingResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, and_comm]
    refine and_congr_right fun hy ↦ not_congr ?_
    have hy_mod : (y : ℤ) % (m : ℤ) = (y : ℤ) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg y) (Int.ofNat_lt.mpr hy)
    refine ⟨fun hdvd ↦ ?_, ?_⟩
    · have hmod : (y : ℤ) ≡ a [ZMOD (m : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd).symm
      rw [Int.ModEq, hy_mod, ← hy₀_cast] at hmod
      exact Int.natCast_inj.mp hmod
    · rintro rfl
      refine ⟨-(a / (m : ℤ)), ?_⟩
      rw [hy₀_cast, mul_neg]
      linarith [Int.mul_ediv_add_emod a (m : ℤ)]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hy₀_lt), Finset.card_range]

/-- **CRT uncovered-point bound (`uncovered_card_ge`)**: pairwise-coprime classes `(d i, r i)`
with `1 < d i` and `d i ∣ N` leave at least `(N / ∏ i, d i) * ∏ i, (d i - 1)` points of `[0, N)`
uncovered. -/
theorem uncovered_card_ge {ι : Type*} [Fintype ι] {N : ℕ} (d : ι → ℕ) (r : ι → ℤ)
    (hcop : Pairwise (Nat.Coprime on d)) (hgt : ∀ i, 1 < d i) (hdvd : ∀ i, d i ∣ N) :
    (N / ∏ i : ι, d i) * ∏ i : ι, (d i - 1) ≤ (uncoveredFinset N d r).card := by
  classical
  let U : Finset ι := Finset.univ
  have hs : ∀ i ∈ U, d i ≠ 0 := fun i _ ↦ (lt_trans Nat.zero_lt_one (hgt i)).ne'
  have pp : Set.Pairwise (U : Set ι) (Nat.Coprime on d) := fun _ _ _ _ hij ↦ hcop hij
  let P : ℕ := ∏ i : ι, d i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ lt_trans Nat.zero_lt_one (hgt i)
  have hP_dvd : P ∣ N := prod_dvd_of_coprime pp fun i _ ↦ hdvd i
  let D : Finset ((ι → ℕ) × ℕ) :=
    (Fintype.piFinset fun i : ι ↦ avoidingResidues (d i) (r i)) ×ˢ Finset.range (N / P)
  let φ : (ι → ℕ) × ℕ → ℕ :=
    fun p ↦ (Nat.chineseRemainderOfFinset p.1 d U hs pp : ℕ) + P * p.2
  have hmaps : ∀ p ∈ D, φ p ∈ uncoveredFinset N d r := by
    rintro ⟨c, b⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hc, hb⟩
    let crt := Nat.chineseRemainderOfFinset c d U hs pp
    have hcrt_lt : (crt : ℕ) < P := Nat.chineseRemainderOfFinset_lt_prod c d hs pp
    rw [mem_uncoveredFinset]
    refine ⟨?_, fun i hcov ↦ ?_⟩
    · have hNP : P * (N / P) = N := Nat.mul_div_cancel' hP_dvd
      have hle := Nat.mul_le_mul_left P (Nat.succ_le_of_lt (Finset.mem_range.mp hb))
      change (crt : ℕ) + P * b < N; linarith
    · have hmod_crt : (crt : ℕ) ≡ c i [MOD d i] := crt.prop i (Finset.mem_univ i)
      have hzero : P * b ≡ 0 [MOD d i] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) b)
      have hmod_phi : φ (c, b) ≡ c i [MOD d i] := by simpa [φ] using hmod_crt.add hzero
      have hsub_c : (d i : ℤ) ∣ ((φ (c, b) : ℤ) - (c i : ℤ)) :=
        ((Int.natCast_modEq_iff.mpr hmod_phi).symm).dvd
      have hdiv_ci : (d i : ℤ) ∣ ((c i : ℤ) - r i) := by
        simpa [sub_sub_sub_cancel_left] using dvd_sub hcov hsub_c
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hc i)).2 hdiv_ci
  have hinj : Set.InjOn φ D := by
    rintro ⟨c₁, b₁⟩ hp₁ ⟨c₂, b₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hc₁, _⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hc₂, _⟩
    let k₁ : ℕ := (Nat.chineseRemainderOfFinset c₁ d U hs pp : ℕ)
    let k₂ : ℕ := (Nat.chineseRemainderOfFinset c₂ d U hs pp : ℕ)
    have hk₁ : k₁ < P := Nat.chineseRemainderOfFinset_lt_prod c₁ d hs pp
    have hk₂ : k₂ < P := Nat.chineseRemainderOfFinset_lt_prod c₂ d hs pp
    change k₁ + P * b₁ = k₂ + P * b₂ at heq
    have hb : b₁ = b₂ := by
      have hdiv := congrArg (· / P) heq
      rw [mul_comm P b₁, mul_comm P b₂, Nat.add_mul_div_right _ _ hP_pos,
        Nat.add_mul_div_right _ _ hP_pos, Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂,
        zero_add, zero_add] at hdiv
      exact hdiv
    subst hb
    have hk : k₁ = k₂ := Nat.add_right_cancel heq
    refine Prod.ext (funext fun i ↦ ?_) rfl
    have hc₁i := Finset.mem_range.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hc₁ i)).1
    have hc₂i := Finset.mem_range.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hc₂ i)).1
    have hm₁ : k₁ ≡ c₁ i [MOD d i] :=
      (Nat.chineseRemainderOfFinset c₁ d U hs pp).prop i (Finset.mem_univ i)
    have hm₂ : k₂ ≡ c₂ i [MOD d i] :=
      (Nat.chineseRemainderOfFinset c₂ d U hs pp).prop i (Finset.mem_univ i)
    have hci_mod : c₁ i ≡ c₂ i [MOD d i] := hm₁.symm.trans (hk ▸ hm₂)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hc₁i, Nat.mod_eq_of_lt hc₂i] at hci_mod
  have hcard_D : D.card = (N / P) * ∏ i : ι, (d i - 1) := by
    rw [Finset.card_product, Fintype.card_piFinset, Finset.card_range, mul_comm]
    exact congrArg ((N / P) * ·) (Finset.prod_congr rfl fun i _ ↦ card_avoidingResidues (hgt i) _)
  rw [← hcard_D]
  exact Finset.card_le_card_of_injOn φ hmaps hinj

/-- `Finset ℕ` form of `uncovered_card_ge` for a pairwise-coprime modulus set `S`. -/
theorem uncoveredModuliFinset_card_ge {N : ℕ} (S : Finset ℕ) (r : ℕ → ℤ)
    (hcop : Set.Pairwise (S : Set ℕ) Nat.Coprime)
    (hgt : ∀ d ∈ S, 1 < d) (hdvd : ∀ d ∈ S, d ∣ N) :
    (N / ∏ d ∈ S, d) * ∏ d ∈ S, (d - 1) ≤ (uncoveredModuliFinset N S r).card := by
  have hcop' : Pairwise (Nat.Coprime on fun x : S ↦ (x : ℕ)) :=
    fun x y hxy ↦ hcop x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
  have h := uncovered_card_ge (N := N) (fun x : S ↦ (x : ℕ)) (fun x : S ↦ r x)
    hcop' (fun x ↦ hgt x.1 x.2) (fun x ↦ hdvd x.1 x.2)
  have heq : uncoveredFinset N (fun x : S ↦ (x : ℕ)) (fun x : S ↦ r x) =
      uncoveredModuliFinset N S r := by ext x; simp
  rw [heq, Finset.prod_coe_sort S (fun d ↦ d), Finset.prod_coe_sort S (fun d ↦ d - 1)] at h
  exact h

end CRTUncoveredBound

section MonotoneRelaxationAndCertificate

/-- **Monotone relaxation (`capacity_prod_relax`)**: shrinking a pairwise-coprime family `S ⊆ T`
of divisors `> 1` of `N` can only increase the CRT uncovered-point lower bound. -/
theorem capacity_prod_relax {N : ℕ} {S T : Finset ℕ} (hST : S ⊆ T)
    (hcop : Set.Pairwise (T : Set ℕ) Nat.Coprime)
    (hgt : ∀ d ∈ T, 1 < d) (hdvd : ∀ d ∈ T, d ∣ N) :
    (N / ∏ d ∈ T, d) * ∏ d ∈ T, (d - 1) ≤ (N / ∏ d ∈ S, d) * ∏ d ∈ S, (d - 1) := by
  rcases prod_dvd_of_pairwise_coprime hcop hdvd with ⟨q, hNq⟩
  have hPT_pos : 0 < ∏ d ∈ T, d := Finset.prod_pos fun d hd ↦ lt_trans Nat.zero_lt_one (hgt d hd)
  have hPS_pos : 0 < ∏ d ∈ S, d :=
    Finset.prod_pos fun d hd ↦ lt_trans Nat.zero_lt_one (hgt d (hST hd))
  have hQT : N / ∏ d ∈ T, d = q := by rw [hNq, Nat.mul_div_cancel_left q hPT_pos]
  have hQS : N / ∏ d ∈ S, d = (∏ d ∈ T \ S, d) * q := by
    have hNs : N = (∏ d ∈ S, d) * ((∏ d ∈ T \ S, d) * q) := by
      rw [← mul_assoc, mul_comm (∏ d ∈ S, d), Finset.prod_sdiff hST, ← hNq]
    rw [hNs, Nat.mul_div_cancel_left _ hPS_pos]
  rw [hQT, hQS, ← Finset.prod_sdiff hST (f := fun d ↦ d - 1)]
  have hle : ∏ d ∈ T \ S, (d - 1) ≤ ∏ d ∈ T \ S, d := Finset.prod_le_prod fun d _ ↦ Nat.sub_le d 1
  calc
    q * ((∏ d ∈ T \ S, (d - 1)) * ∏ d ∈ S, (d - 1))
        = (∏ d ∈ T \ S, (d - 1)) * (q * ∏ d ∈ S, (d - 1)) := by ring
    _ ≤ (∏ d ∈ T \ S, d) * (q * ∏ d ∈ S, (d - 1)) := Nat.mul_le_mul_right _ hle
    _ = ((∏ d ∈ T \ S, d) * q) * ∏ d ∈ S, (d - 1) := by ring

/-- **Adversary-free capacity exclusion (`capacity_exclusion`)**: if the remaining divisor density
budget outside a pairwise-coprime divisor family `T` (`1 < d`, `d ∣ N`) is strictly smaller than
the CRT uncovered-point bound over `T`, then no covering of `[0, N)` uses distinct moduli `> 1`
all dividing `N`. -/
theorem capacity_exclusion {N : ℕ} (hN : 0 < N) {T : Finset ℕ}
    (hcop : Set.Pairwise (T : Set ℕ) Nat.Coprime)
    (hT_gt : ∀ d ∈ T, 1 < d) (hT_dvd : ∀ d ∈ T, d ∣ N)
    (hcap : ∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T), N / d <
      (N / ∏ d ∈ T, d) * ∏ d ∈ T, (d - 1))
    {ι : Type*} [Finite ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hdvd : ∀ i, n i ∣ N) :
    ¬ CoversRange N n a := by
  classical
  cases nonempty_fintype ι
  intro hcov
  rw [coversRange_iff] at hcov
  let I_T : Finset ι := Finset.univ.filter fun i ↦ n i ∈ T
  let I_R : Finset ι := Finset.univ.filter fun i ↦ n i ∉ T
  let S : Finset ℕ := I_T.image n
  have hST : S ⊆ T := by
    intro d hd; rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2
  let rS : ℕ → ℤ := fun d ↦ if h : ∃ i : ι, n i = d then a (Classical.choose h) else 0
  have hrS_eq : ∀ i : ι, rS (n i) = a i := by
    intro i; dsimp only [rS]; split_ifs with hex
    · exact congrArg a (hinj (Classical.choose_spec hex))
    · exact False.elim (hex ⟨i, rfl⟩)
  have hsub_uncov : uncoveredModuliFinset N S rS ⊆
      I_R.biUnion fun i ↦ (Finset.range N).filter fun x : ℕ ↦ (n i : ℤ) ∣ ((x : ℤ) - a i) := by
    intro x hx
    rw [mem_uncoveredModuliFinset] at hx
    rcases hcov x hx.1 with ⟨i, hi⟩
    have hi_notT : n i ∉ T := fun hiT ↦
      hx.2 (n i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩, rfl⟩)
        (hrS_eq i ▸ hi)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_notT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx.1, hi⟩⟩
  have hcard_le_IR : (uncoveredModuliFinset N S rS).card ≤ ∑ i ∈ I_R, N / n i :=
    (Finset.card_le_card hsub_uncov).trans
      (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun i _ ↦ card_filter_mod_le (a i) (hdvd i)))
  have himg_R : I_R.image n ⊆ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd i, hN.ne'⟩, hgt i,
      (Finset.mem_filter.mp hi).2⟩
  have hIR_le_budget :
      ∑ i ∈ I_R, N / n i ≤ ∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T), N / d := by
    rw [← Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]
    exact Finset.sum_le_sum_of_subset himg_R
  have hrelax := capacity_prod_relax hST hcop hT_gt hT_dvd
  have hcrt := uncoveredModuliFinset_card_ge S rS (hcop.mono hST)
    (fun d hd ↦ hT_gt d (hST hd)) (fun d hd ↦ hT_dvd d (hST hd))
  omega

/-- Any `N > 0` carrying a capacity certificate is not a covering number. -/
theorem not_isCoveringNumber_of_capacity {N : ℕ} (hN : 0 < N) {T : Finset ℕ}
    (hcop : Set.Pairwise (T : Set ℕ) Nat.Coprime)
    (hT_gt : ∀ d ∈ T, 1 < d) (hT_dvd : ∀ d ∈ T, d ∣ N)
    (hcap : ∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T), N / d <
      (N / ∏ d ∈ T, d) * ∏ d ∈ T, (d - 1)) :
    ¬ IsCoveringNumber N := by
  rw [isCoveringNumber_iff]
  rintro ⟨_, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact capacity_exclusion hN hcop hT_gt hT_dvd hcap n a hgt hinj hdvd
    (coversRange_of_coversInt hcov N)

/-- **`ℤ`-level capacity exclusion (`capacity_exclusion_int`)**: if `(N, T)` satisfies the
capacity certificate inequality, then no covering of `ℤ` with distinct moduli `> 1` has `lcm`
dividing `N`. -/
theorem capacity_exclusion_int {N : ℕ} (hN : 0 < N) {T : Finset ℕ}
    (hcop : Set.Pairwise (T : Set ℕ) Nat.Coprime)
    (hT_gt : ∀ d ∈ T, 1 < d) (hT_dvd : ∀ d ∈ T, d ∣ N)
    (hcap : ∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T), N / d <
      (N / ∏ d ∈ T, d) * ∏ d ∈ T, (d - 1))
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ N) := fun hlcm ↦
  capacity_exclusion hN hcop hT_gt hT_dvd hcap n a hgt hinj
    (fun i ↦ dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) hlcm)
    (coversRange_of_coversInt hcov N)

end MonotoneRelaxationAndCertificate

section KernelCertificateEngine

private lemma budget_add_eq_sum_divisors {N : ℕ} (hN : 0 < N) {T : Finset ℕ}
    (hT_gt : ∀ d ∈ T, 1 < d) (hT_dvd : ∀ d ∈ T, d ∣ N) :
    (∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T), N / d) +
      (N + ∑ d ∈ T, N / d) = ∑ d ∈ N.divisors, d := by
  have herase : N.divisors.erase 1 = N.divisors.filter (fun d ↦ 1 < d) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hne, hdvd, _⟩ ↦ ?_, fun ⟨⟨hdvd, _⟩, hgt⟩ ↦ ⟨by omega, hdvd, hN.ne'⟩⟩
    have := Nat.pos_of_dvd_of_pos hdvd hN
    exact ⟨⟨hdvd, hN.ne'⟩, by omega⟩
  have hT_sub : T ⊆ N.divisors.filter (fun d ↦ 1 < d) := fun d hd ↦
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hT_dvd d hd, hN.ne'⟩, hT_gt d hd⟩
  have hsdiff : (N.divisors.filter (fun d ↦ 1 < d)) \ T =
      N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ T) := by ext d; simp [and_assoc]
  have hsum1 := Finset.sum_sdiff hT_sub (f := fun d ↦ N / d)
  rw [hsdiff, ← herase] at hsum1
  have hsum2 := Finset.sum_erase_add N.divisors (fun d ↦ N / d) (Nat.one_mem_divisors.mpr hN.ne')
  have hdiv_sum : ∑ d ∈ N.divisors, N / d = ∑ d ∈ N.divisors, d := Nat.sum_div_divisors N id
  rw [Nat.div_one, hdiv_sum] at hsum2
  omega

/-- Decidable certificate checking that `N` and `L.toFinset` satisfy all hypotheses of
`capacity_exclusion` via `sigmaPair B N`. -/
@[expose]
def capacityCertHolds (B N : ℕ) (L : List ℕ) : Bool :=
  decide (0 < N) &&
  decide (N < (B + 1) * (B + 1)) &&
  decide L.Nodup &&
  decide (L.Pairwise Nat.Coprime) &&
  L.all (fun d ↦ decide (1 < d ∧ d ∣ N)) &&
  decide (sigmaPair B N <
    (N / L.prod) * (L.map (· - 1)).prod + (N + (L.map (N / ·)).sum))

lemma capacityCertHolds_def (B N : ℕ) (L : List ℕ) :
    capacityCertHolds B N L =
      (decide (0 < N) &&
       decide (N < (B + 1) * (B + 1)) &&
       decide L.Nodup &&
       decide (L.Pairwise Nat.Coprime) &&
       L.all (fun d ↦ decide (1 < d ∧ d ∣ N)) &&
       decide (sigmaPair B N <
         (N / L.prod) * (L.map (· - 1)).prod + (N + (L.map (N / ·)).sum))) := by rfl

private lemma capacity_ineq_iff_of_nodup {B N : ℕ} {L : List ℕ}
    (hN : 0 < N) (hB : N < (B + 1) * (B + 1)) (hnod : L.Nodup)
    (hgt : ∀ d ∈ L, 1 < d) (hdvd : ∀ d ∈ L, d ∣ N) :
    (∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ L.toFinset), N / d <
      (N / ∏ d ∈ L.toFinset, d) * ∏ d ∈ L.toFinset, (d - 1)) ↔
    sigmaPair B N <
      (N / L.prod) * (L.map (· - 1)).prod + (N + (L.map (N / ·)).sum) := by
  have hbud := budget_add_eq_sum_divisors hN
    (fun d hd ↦ hgt d (List.mem_toFinset.mp hd)) (fun d hd ↦ hdvd d (List.mem_toFinset.mp hd))
  have hsig := sigmaPair_eq_sigma B N hN hB
  have hprod1 : ∏ d ∈ L.toFinset, d = L.prod := by simpa using List.prod_toFinset id hnod
  have hprod2 : ∏ d ∈ L.toFinset, (d - 1) = (L.map (· - 1)).prod :=
    List.prod_toFinset (fun d ↦ d - 1) hnod
  have hsumT : ∑ d ∈ L.toFinset, N / d = (L.map (N / ·)).sum :=
    List.sum_toFinset (fun d ↦ N / d) hnod
  rw [hprod1, hprod2, hsig]
  rw [hsumT] at hbud
  omega

private lemma pairwise_coprime_toFinset {L : List ℕ} (hpw : L.Pairwise Nat.Coprime) :
    Set.Pairwise (L.toFinset : Set ℕ) Nat.Coprime := by
  induction L with
  | nil => simp
  | cons a s ih =>
      rcases List.pairwise_cons.mp hpw with ⟨ha, hs⟩
      intro x hx y hy hxy
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hxs <;>
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | hys
      · exact False.elim (hxy rfl)
      · exact ha y hys
      · exact (ha x hxs).symm
      · exact ih hs (List.mem_toFinset.mpr hxs) (List.mem_toFinset.mpr hys) hxy

/-- Soundness of `capacityCertHolds`: if `capacityCertHolds B N L = true`, then no covering of `ℤ`
with distinct moduli `> 1` has `lcm` dividing `N`. -/
theorem no_covering_lcm_dvd_of_cert (B : ℕ) {N : ℕ} (L : List ℕ)
    (hcert : capacityCertHolds B N L = true)
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (a : ι → ℤ)
    (hgt : ∀ i, 1 < n i) (hinj : Function.Injective n) (hcov : CoversInt n a) :
    ¬ (Finset.univ.lcm n ∣ N) := by
  simp only [capacityCertHolds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨hN, hB⟩, hnod⟩, hpw⟩, hall⟩, hineq⟩
  have hcap := (capacity_ineq_iff_of_nodup hN hB hnod
    (fun d hd ↦ (hall d hd).1) (fun d hd ↦ (hall d hd).2)).mpr hineq
  exact capacity_exclusion_int hN (pairwise_coprime_toFinset hpw)
    (fun d hd ↦ (hall d (List.mem_toFinset.mp hd)).1)
    (fun d hd ↦ (hall d (List.mem_toFinset.mp hd)).2) hcap n a hgt hinj hcov

/-- Any `N` with `capacityCertHolds B N L = true` is not a covering number. -/
theorem not_isCoveringNumber_of_cert (B : ℕ) {N : ℕ} (L : List ℕ)
    (hcert : capacityCertHolds B N L = true) : ¬ IsCoveringNumber N := by
  rw [isCoveringNumber_iff]
  rintro ⟨_, _, n, a, hgt, hinj, hdvd, hcov⟩
  exact no_covering_lcm_dvd_of_cert B L hcert n a hgt hinj hcov (Finset.lcm_dvd fun i _ ↦ hdvd i)

/-- Decidable refutation helper: verifies that the capacity inequality fails for `(N, L.toFinset)`
using `sigmaPair B N`. -/
theorem not_capacity_ineq_of_refute {B N : ℕ} {L : List ℕ}
    (href : (decide (0 < N) &&
      decide (N < (B + 1) * (B + 1)) &&
      decide L.Nodup &&
      L.all (fun d ↦ decide (1 < d ∧ d ∣ N)) &&
      decide (¬ (sigmaPair B N <
        (N / L.prod) * (L.map (· - 1)).prod + (N + (L.map (N / ·)).sum)))) = true) :
    ¬ (∑ d ∈ N.divisors.filter (fun d ↦ 1 < d ∧ d ∉ L.toFinset), N / d <
        (N / ∏ d ∈ L.toFinset, d) * ∏ d ∈ L.toFinset, (d - 1)) := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at href
  rcases href with ⟨⟨⟨⟨hN, hB⟩, hnod⟩, hall⟩, hnot⟩
  rw [capacity_ineq_iff_of_nodup hN hB hnod (fun d hd ↦ (hall d hd).1) (fun d hd ↦ (hall d hd).2)]
  exact hnot

end KernelCertificateEngine

end Papers.arxiv_2607_25628
