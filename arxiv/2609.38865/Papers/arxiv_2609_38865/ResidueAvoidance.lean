module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, "On a problem of Nathanson
   related to strongly minimal asymptotic bases of order $h$", arXiv:2609.38865,
   https://arxiv.org/abs/2609.38865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2609_38865.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_38865.IntervalPlacement
import Papers.arxiv_2609_38865.ModularSumsets

/-!
# Residue-Avoiding Chinese Remainder Lifts and Sumset Interval Coverings

This module formalizes the residue-avoiding Chinese remainder lift constructions and sumset
interval covering lemmas from Section 2 of Shi-Qiang Chen's preprint `arXiv:2609.38865` under
standard Lean axioms:

* **Chinese remainder lifts with single-prime sumset control**: lifts nonempty residue sets
  `S_i ⊆ ZMod (q_j) \ {e_j}` to integer sets `R_i ⊆ [0, Q)` avoiding `e_ν (mod q_ν)` across the
  entire prefix `1 ≤ ν ≤ k`, while preserving sumset membership modulo `q_j` and bounding `#(R_i)`
  by `exp(2^{-10}) |S_i| (Q / q_j)^{1 / d}`, together with the sharp `d = 2` singleton-pair variant
  having `#R_0 = 2^{k - 1}` and `#R_1 ≤ Q / q_j`.
* **Prefix residue avoidance in integer intervals**: upgrades modularly admissible sets inside
  interior subintervals to satisfy `AvoidsPrefixResidues`, constructs bounded-cardinality sets
  `D_i ⊆ V_i` whose sumset covers all `Ω`-admissible integers in `U`, and solves binary equations
  `x + y = n` in prescribed intervals `K_0 × K_1` with simultaneous prefix-residue avoidance.

## Main declarations

* `Papers.arxiv_2609_38865.lem27`: general `d`-fold Chinese remainder lift with single-coordinate
  sumset control and Euler-product cardinality bound.
* `Papers.arxiv_2609_38865.lem27_two_singleton`: `d = 2` asymmetric Chinese remainder lift of a
  singleton `{f}` with `#R₀ = 2 ^ (k - 1)` and `#R₁ ≤ Q / q j`.
* `Papers.arxiv_2609_38865.lem28_ii`: bounded `Q`-shift perturbation inside `[u_i, v_i]`
  upgrading `1 ≤ ν ≤ k` coset avoidance to `AvoidsPrefixResidues`.
* `Papers.arxiv_2609_38865.lem28_i`: interval placement and prefix-residue avoidance producing
  summands `D_i ⊆ V_i` covering `{n ∈ U : n mod Q ∈ Ω}`.
* `Papers.arxiv_2609_38865.singleton_sub_Icc`: reflection identity
  `({n} : Finset ℤ) - Finset.Icc u₁ v₁ = Finset.Icc (n - v₁) (n - u₁)`.
* `Papers.arxiv_2609_38865.lem28_iii`: binary representation `x + y = n` in `K_0 × K_1` with
  prescribed residues modulo `Q` and simultaneous `AvoidsPrefixResidues`.

## Source correspondence

Corresponds to `Chen20260930.tex`, lines 940–1335:

*  (–): `lem27`.
* : `lem27_two_singleton`.
*  part (ii): `lem28_ii`.
*  part (i) (–): `lem28_i`.
*  part (iii): `singleton_sub_Icc`, `lem28_iii`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38865

open scoped Pointwise Finset

/-! ### Internal Arithmetic and Finset Helpers -/

private lemma prefix_prime_facts {h N k : ℕ} (hh : 2 ≤ h) (hkN : k ≤ N) {q₀ Cstar : ℝ}
    {q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q) :
    (∀ ν ∈ Finset.Icc 1 k, Nat.Prime (q ν)) ∧
      (∀ ν ∈ Finset.Icc 1 k, 5 ≤ q ν) ∧
      (∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν) ∧
      (∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν)) := by
  have hq_iff := primeGrowthSeq_iff.mp hq
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hkN
  have hprime : ∀ ν ∈ Finset.Icc 1 k, Nat.Prime (q ν) := fun ν hν ↦ hq_iff.1 ν (hsub hν)
  have hq5 : ∀ ν ∈ Finset.Icc 1 k, 5 ≤ q ν := fun ν hν ↦
    hq.five_le hh (Finset.mem_Icc.mp hν).1 ((Finset.mem_Icc.mp hν).2.trans hkN)
  have hq2 : ∀ ν ∈ Finset.Icc 1 k, 2 ≤ q ν := fun ν hν ↦ le_trans (by decide : 2 ≤ 5) (hq5 ν hν)
  have hcop : ∀ μ ∈ Finset.Icc 1 k, ∀ ν ∈ Finset.Icc 1 k, μ ≠ ν → Nat.Coprime (q μ) (q ν) :=
    fun μ hμ ν hν hμν ↦ (Nat.coprime_primes (hprime μ hμ) (hprime ν hν)).mpr
      (hq_iff.2.1 μ (hsub hμ) ν (hsub hν) hμν)
  exact ⟨hprime, hq5, hq2, hcop⟩

private lemma five_le_primeProd {h N k : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {q₀ Cstar : ℝ} {q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q) :
    5 ≤ primeProd q k := by
  have h5 : 5 ≤ q 1 := hq.five_le hh le_rfl (hk1.trans hkN)
  have hpos : 0 < primeProd q k := primeProd_pos fun ν hν ↦
    ((primeGrowthSeq_iff.mp hq).1 ν
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hν).1, (Finset.mem_Icc.mp hν).2.trans hkN⟩)).pos
  exact h5.trans (Nat.le_of_dvd hpos (dvd_primeProd q le_rfl hk1))

private lemma finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (r : ℝ) :
    ∏ a ∈ s, f a ^ r = (∏ a ∈ s, f a) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private lemma finset_sum_subset_sum : ∀ {m : ℕ} {A B : Fin m → Finset ℤ},
    (∀ i : Fin m, A i ⊆ B i) → ∑ i : Fin m, A i ⊆ ∑ i : Fin m, B i
  | 0, _, _, _ => by simp
  | m + 1, A, B, hAB => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact Finset.add_subset_add (finset_sum_subset_sum fun i ↦ hAB i.castSucc) (hAB (Fin.last m))

private lemma not_modEq_of_modEq_primeProd {k : ℕ} {e q : ℕ → ℕ} {x z : ℤ}
    (hxz : x ≡ z [ZMOD (primeProd q k : ℤ)])
    (hz : ∀ ν ∈ Finset.Icc 1 k, ¬ (z ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) :
    ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) := by
  intro ν hν hx_mod
  obtain ⟨hν1, hνk⟩ := Finset.mem_Icc.mp hν
  have hdvd : (q ν : ℤ) ∣ (primeProd q k : ℤ) := Int.ofNat_dvd.mpr (dvd_primeProd q hν1 hνk)
  exact hz ν hν ((hxz.of_dvd hdvd).symm.trans hx_mod)

/-! ### Chinese Remainder Lifts with Single-Coordinate Sumset Control -/

/-- Given `2 ≤ d ≤ h`, `1 ≤ j ≤ k ≤ N`, a rapidly growing prime sequence `q`, and nonempty subsets
`S i ⊆ ZMod (q j) \ {e j}`, there exist nonempty integer sets `R i ⊆ [0, Q)` (`Q = primeProd q k`)
reducing into `S i` modulo `q j`, avoiding `e ν (mod q ν)` for every `1 ≤ ν ≤ k`, matching
`∑ i, S i` modulo `q j` upon summing modulo `Q`, and satisfying
`#(R i) ≤ exp(2 ^ (-10)) * #(S i) * (Q / q j) ^ (1 / d)`. -/
theorem lem27 {d h N k j : ℕ} (hd2 : 2 ≤ d) (hdh : d ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {q₀ Cstar : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (S : Fin d → Finset (ZMod (q j))) (hS_ne : ∀ i : Fin d, (S i).Nonempty)
    (hS_avoid : ∀ i : Fin d, ((e j : ℤ) : ZMod (q j)) ∉ S i) :
    let Q := primeProd q k
    ∃ R : Fin d → Finset ℤ,
      (∀ i : Fin d, (R i).Nonempty ∧ R i ⊆ Finset.Ico 0 (Q : ℤ)) ∧
      (∀ i : Fin d, ∀ x ∈ R i, (x : ZMod (q j)) ∈ S i) ∧
      (∀ i : Fin d, ∀ x ∈ R i, ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
      (∀ u : ℤ, (u : ZMod Q) ∈ (∑ i : Fin d, R i).image (Int.cast : ℤ → ZMod Q) ↔
        (u : ZMod (q j)) ∈ ∑ i : Fin d, S i) ∧
      (∀ i : Fin d, (#(R i) : ℝ) ≤
        Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (#(S i) : ℝ) * ((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ))) := by
  classical
  intro Q
  have hh : 2 ≤ h := le_trans hd2 hdh
  have hd1 : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd2
  obtain ⟨hprime, hq5, hq2, hcop⟩ := prefix_prime_facts hh hkN hq
  have hd_ex : ∀ ν (hν : ν ∈ Finset.Icc 1 k), ∃ D : Fin d → Finset (ZMod (q ν)),
      (∀ i : Fin d, ((e ν : ℤ) : ZMod (q ν)) ∉ D i) ∧
        (∀ i : Fin d, #(D i) = ⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊) ∧
        ∀ w : ZMod (q ν), w ∈ ∑ i : Fin d, D i :=
    fun ν hν ↦ (lem24 (hprime ν hν) (hq5 ν hν) hd2 hdh ((e ν : ℤ) : ZMod (q ν))).2
  let Sfam : (ν : ℕ) → Fin d → Finset (ZMod (q ν)) := fun ν i ↦
    if hνj : ν = j then hνj ▸ S i
    else if hν : ν ∈ Finset.Icc 1 k then (hd_ex ν hν).choose i
    else ∅
  have hSfam_j : Sfam j = S := funext fun i ↦ by simp [Sfam]
  have hSfam_ne : ∀ ν (hν : ν ∈ Finset.Icc 1 k), ν ≠ j → Sfam ν = (hd_ex ν hν).choose :=
    fun ν hν hνj ↦ funext fun i ↦ by simp only [Sfam, hνj, hν, ↓reduceDIte]
  let R : Fin d → Finset ℤ := fun i ↦ crtLiftSet k q (fun ν ↦ Sfam ν i)
  have hR_card : ∀ i : Fin d,
      #(R i) = #(S i) * ∏ ν ∈ (Finset.Icc 1 k).erase j, ⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ := by
    intro i
    rw [lem23_card hk1 hd1 hq2 hcop Sfam i,
      ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun ν ↦ #(Sfam ν i)) hj, hSfam_j]
    congr 1
    refine Finset.prod_congr rfl fun ν hν ↦ ?_
    obtain ⟨hνj, hν_mem⟩ := Finset.mem_erase.mp hν
    rw [hSfam_ne ν hν_mem hνj, (hd_ex ν hν_mem).choose_spec.2.1 i]
  have hR_sub : ∀ i : Fin d, R i ⊆ Finset.Ico 0 (Q : ℤ) := by
    intro i
    simpa only [← primeProd_def q k] using crtLiftSet_subset_Ico k q (fun ν ↦ Sfam ν i)
  have hR_ne : ∀ i : Fin d, (R i).Nonempty := by
    intro i
    rw [← Finset.card_pos, hR_card i]
    refine Nat.mul_pos (Finset.card_pos.mpr (hS_ne i)) (Finset.prod_pos fun ν hν ↦ ?_)
    have hν_mem := Finset.mem_of_mem_erase hν
    have hq_pos : (0 : ℝ) < (q ν : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hq5 ν hν_mem))
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hq_pos _)
  refine ⟨R, fun i ↦ ⟨hR_ne i, hR_sub i⟩, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have hmem := (mem_crtLiftSet.mp hx).2.2 j hj
    rwa [hSfam_j] at hmem
  · intro i x hx ν hν
    refine lem23_disjoint_coset Sfam i ν hν (e ν : ℤ) ?_ x hx
    by_cases hνj : ν = j
    · subst hνj; rw [hSfam_j]; exact hS_avoid i
    · rw [hSfam_ne ν hν hνj]; exact (hd_ex ν hν).choose_spec.1 i
  · have hfull : ∀ ν ∈ Finset.Icc 1 k, ν ≠ j → ∀ w : ZMod (q ν), w ∈ ∑ i : Fin d, Sfam ν i := by
      intro ν hν hνj w
      rw [hSfam_ne ν hν hνj]
      exact (hd_ex ν hν).choose_spec.2.2 w
    have hmod := lem23_sumset_mod_single hk1 hd1 hq2 hcop Sfam hj hfull
    rw [← primeProd_def q k, hSfam_j] at hmod
    exact hmod
  · intro i
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdh_real : (d : ℝ) ≤ (h : ℝ) := by exact_mod_cast hdh
    have hexp_le : -(1 : ℝ) / (d : ℝ) ≤ -(1 : ℝ) / (h : ℝ) := by
      have hdiv : (1 : ℝ) / (h : ℝ) ≤ (1 : ℝ) / (d : ℝ) :=
        one_div_le_one_div_of_le hd_pos hdh_real
      rw [neg_div, neg_div]
      linarith
    have hterm : ∀ ν ∈ (Finset.Icc 1 k).erase j,
        (⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ) ≤
          (q ν : ℝ) ^ (1 / (d : ℝ)) * (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ))) := by
      intro ν hν
      have hν_mem := Finset.mem_of_mem_erase hν
      have hq_ge1 : (1 : ℝ) ≤ (q ν : ℝ) := by
        exact_mod_cast le_trans (by decide : 1 ≤ 5) (hq5 ν hν_mem)
      have hq_pos : (0 : ℝ) < (q ν : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
      have hceil : (⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ) ≤ (q ν : ℝ) ^ (1 / (d : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (Real.rpow_nonneg hq_pos.le _)).le
      have hsplit : (q ν : ℝ) ^ (1 / (d : ℝ)) + 1 =
          (q ν : ℝ) ^ (1 / (d : ℝ)) * (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by
        rw [mul_add, mul_one, ← Real.rpow_add hq_pos,
          show 1 / (d : ℝ) + -(1 : ℝ) / (d : ℝ) = 0 by ring, Real.rpow_zero]
      have hrpow_mono : (q ν : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
      calc
        (⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ)
            ≤ (q ν : ℝ) ^ (1 / (d : ℝ)) * (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) :=
              hceil.trans_eq hsplit
        _ ≤ (q ν : ℝ) ^ (1 / (d : ℝ)) * (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hq_pos.le _)
    have hprod_le :
        (∏ ν ∈ (Finset.Icc 1 k).erase j, (⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ)) ≤
          (∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν : ℝ) ^ (1 / (d : ℝ))) *
            (∏ ν ∈ (Finset.Icc 1 k).erase j, (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ)))) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hterm).trans_eq Finset.prod_mul_distrib
    have hprod_q : ∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν : ℝ) = (Q : ℝ) / (q j : ℝ) := by
      have hqj_pos : (0 : ℝ) < (q j : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hq5 j hj))
      have hmul : (q j : ℝ) * ∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν : ℝ) = (Q : ℝ) := by
        rw [Finset.mul_prod_erase (Finset.Icc 1 k) (fun ν ↦ (q ν : ℝ)) hj,
          ← Nat.cast_prod, ← primeProd_def q k]
      exact (eq_div_iff hqj_pos.ne').mpr (by linarith)
    have hrpow_prod :
        ∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν : ℝ) ^ (1 / (d : ℝ)) =
          ((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ)) := by
      rw [finset_prod_rpow _ _ (fun ν _ ↦ Nat.cast_nonneg (q ν)), hprod_q]
    have herase_sub : (Finset.Icc 1 k).erase j ⊆ Finset.Icc 1 N :=
      (Finset.erase_subset j (Finset.Icc 1 k)).trans (Finset.Icc_subset_Icc_right hkN)
    have heuler_le :
        ∏ ν ∈ (Finset.Icc 1 k).erase j, (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ))) ≤
          Real.exp ((2 : ℝ) ^ (-10 : ℝ)) := by
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ herase_sub
        (fun ν _ ↦ by linarith [Real.rpow_nonneg (Nat.cast_nonneg (q ν)) (-(1 : ℝ) / (h : ℝ))])
        (fun ν _ _ ↦ by
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (q ν)) (-(1 : ℝ) / (h : ℝ))])).trans
        (lem21_euler_bound hh hq).1.le
    have hcard_cast : (#(R i) : ℝ) =
        (#(S i) : ℝ) * ∏ ν ∈ (Finset.Icc 1 k).erase j, (⌈(q ν : ℝ) ^ (1 / (d : ℝ))⌉₊ : ℝ) := by
      rw [hR_card i, Nat.cast_mul, Nat.cast_prod]
    have hQq_nn : 0 ≤ ((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc
      (#(R i) : ℝ)
          ≤ (#(S i) : ℝ) * (((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ)) *
              (∏ ν ∈ (Finset.Icc 1 k).erase j, (1 + (q ν : ℝ) ^ (-(1 : ℝ) / (h : ℝ))))) := by
            rw [hcard_cast, ← hrpow_prod]
            exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ ≤ (#(S i) : ℝ) * (((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ)) *
            Real.exp ((2 : ℝ) ^ (-10 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heuler_le hQq_nn)
              (Nat.cast_nonneg _)
      _ = Real.exp ((2 : ℝ) ^ (-10 : ℝ)) * (#(S i) : ℝ) *
            ((Q : ℝ) / (q j : ℝ)) ^ (1 / (d : ℝ)) := by
            ring

private lemma pair_erase_sumset_univ {q : ℕ} (hq_prime : Nat.Prime q) (hq5 : 5 ≤ q) (c : ZMod q) :
    let _ : NeZero q := ⟨by omega⟩
    let A : Finset (ZMod q) := {c + 1, c + 2}
    let B : Finset (ZMod q) := (Finset.univ : Finset (ZMod q)).erase c
    c ∉ A ∧ c ∉ B ∧ #A = 2 ∧ #B = q - 1 ∧ ∀ w : ZMod q, w ∈ A + B := by
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have : NeZero q := ⟨by omega⟩
  intro _ A B
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have h20 : (2 : ZMod q) ≠ 0 := by
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hc1_ne : c + 1 ≠ c := fun h ↦ h10 (add_left_cancel (h.trans (add_zero c).symm))
  have hc2_ne : c + 2 ≠ c := fun h ↦ h20 (add_left_cancel (h.trans (add_zero c).symm))
  have hc12_ne : c + 1 ≠ c + 2 := by
    intro h
    have h12 : (1 : ZMod q) = 2 := add_left_cancel h
    exact h10 (by linear_combination -h12)
  have hc_not_A : c ∉ A := by
    simp only [A, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h); exacts [hc1_ne h.symm, hc2_ne h.symm]
  have hc_not_B : c ∉ B := Finset.notMem_erase c Finset.univ
  have hcard_A : #A = 2 := Finset.card_pair hc12_ne
  have hcard_B : #B = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, ZMod.card]
  refine ⟨hc_not_A, hc_not_B, hcard_A, hcard_B, fun w ↦ ?_⟩
  by_cases hw1 : w - (c + 1) = c
  · have hw2 : w - (c + 2) ≠ c := by
      intro h
      apply h10
      linear_combination hw1 - h
    refine (add_sub_cancel (c + 2) w) ▸ Finset.add_mem_add ?_ ?_
    · simp [A]
    · exact Finset.mem_erase.mpr ⟨hw2, Finset.mem_univ _⟩
  · refine (add_sub_cancel (c + 1) w) ▸ Finset.add_mem_add ?_ ?_
    · simp [A]
    · exact Finset.mem_erase.mpr ⟨hw1, Finset.mem_univ _⟩

/-- Asymmetric `d = 2` Chinese remainder lift for a singleton `{f} ⊆ ZMod (q j) \ {e j}`:
produces nonempty sets `R₀, R₁ ⊆ [0, Q)` (`Q = primeProd q k`) reducing to `f` modulo `q j`,
avoiding `e ν (mod q ν)` for `1 ≤ ν ≤ k`, having `(R₀ + R₁) mod Q = {u mod Q : u mod q_j = 2 f}`,
and satisfying `#R₀ = 2 ^ (k - 1)` and `#R₁ ≤ Q / q j`. -/
theorem lem27_two_singleton {h N k j : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hj : j ∈ Finset.Icc 1 k) {q₀ Cstar : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    {f : ZMod (q j)} (hf : f ≠ ((e j : ℤ) : ZMod (q j))) :
    let Q := primeProd q k
    ∃ R₀ R₁ : Finset ℤ,
      (R₀.Nonempty ∧ R₁.Nonempty ∧ R₀ ⊆ Finset.Ico 0 (Q : ℤ) ∧ R₁ ⊆ Finset.Ico 0 (Q : ℤ)) ∧
      ((∀ x ∈ R₀, (x : ZMod (q j)) = f) ∧ (∀ x ∈ R₁, (x : ZMod (q j)) = f)) ∧
      ((∀ x ∈ R₀, ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
        (∀ x ∈ R₁, ∀ ν ∈ Finset.Icc 1 k, ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]))) ∧
      (∀ u : ℤ, (u : ZMod Q) ∈ (R₀ + R₁).image (Int.cast : ℤ → ZMod Q) ↔
        (u : ZMod (q j)) = f + f) ∧
      (#R₀ = 2 ^ (k - 1) ∧ #R₁ ≤ Q / q j) := by
  classical
  intro Q
  obtain ⟨hprime, hq5, hq2, hcop⟩ := prefix_prime_facts hh hkN hq
  let Afam : (ν : ℕ) → Finset (ZMod (q ν)) := fun ν ↦
    if hνj : ν = j then {hνj ▸ f}
    else if ν ∈ Finset.Icc 1 k then
      {((e ν : ℤ) : ZMod (q ν)) + 1, ((e ν : ℤ) : ZMod (q ν)) + 2}
    else ∅
  let Bfam : (ν : ℕ) → Finset (ZMod (q ν)) := fun ν ↦
    if hνj : ν = j then {hνj ▸ f}
    else if hν : ν ∈ Finset.Icc 1 k then
      have : NeZero (q ν) := ⟨by have := hq5 ν hν; omega⟩
      (Finset.univ : Finset (ZMod (q ν))).erase ((e ν : ℤ) : ZMod (q ν))
    else ∅
  let Sfam : (ν : ℕ) → Fin 2 → Finset (ZMod (q ν)) := fun ν ↦ Fin.cases (Afam ν) (fun _ ↦ Bfam ν)
  have hAfam_j : Afam j = {f} := by simp [Afam]
  have hBfam_j : Bfam j = {f} := by simp [Bfam]
  let R₀ : Finset ℤ := crtLiftSet k q Afam
  let R₁ : Finset ℤ := crtLiftSet k q Bfam
  have hR₀_eq : crtLiftSet k q (fun ν ↦ Sfam ν 0) = R₀ := rfl
  have hR₁_eq : crtLiftSet k q (fun ν ↦ Sfam ν 1) = R₁ := rfl
  have hcard_R₀ : #R₀ = 2 ^ (k - 1) := by
    have hc := lem23_card hk1 (by decide : 1 ≤ 2) hq2 hcop Sfam 0
    rw [hR₀_eq, ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun ν ↦ #(Sfam ν 0)) hj] at hc
    have hj0 : #(Sfam j 0) = 1 := by change #(Afam j) = 1; rw [hAfam_j, Finset.card_singleton]
    have hrest : ∏ ν ∈ (Finset.Icc 1 k).erase j, #(Sfam ν 0) = 2 ^ (k - 1) := by
      have hcongr : ∏ ν ∈ (Finset.Icc 1 k).erase j, #(Sfam ν 0) =
          ∏ _ν ∈ (Finset.Icc 1 k).erase j, 2 := by
        refine Finset.prod_congr rfl fun ν hν ↦ ?_
        obtain ⟨hνj, hν_mem⟩ := Finset.mem_erase.mp hν
        change #(Afam ν) = 2
        simp only [Afam, hνj, ↓reduceDIte, hν_mem, ↓reduceIte]
        exact (pair_erase_sumset_univ (hprime ν hν_mem) (hq5 ν hν_mem) _).2.2.1
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hj, Nat.card_Icc]
      congr 1
    rw [hc, hj0, one_mul, hrest]
  have hcard_R₁_eq : #R₁ = ∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν - 1) := by
    have hc := lem23_card hk1 (by decide : 1 ≤ 2) hq2 hcop Sfam 1
    rw [hR₁_eq, ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun ν ↦ #(Sfam ν 1)) hj] at hc
    have hj1 : #(Sfam j 1) = 1 := by change #(Bfam j) = 1; rw [hBfam_j, Finset.card_singleton]
    rw [hc, hj1, one_mul]
    refine Finset.prod_congr rfl fun ν hν ↦ ?_
    obtain ⟨hνj, hν_mem⟩ := Finset.mem_erase.mp hν
    change #(Bfam ν) = q ν - 1
    simp only [Bfam, hνj, ↓reduceDIte, hν_mem]
    exact (pair_erase_sumset_univ (hprime ν hν_mem) (hq5 ν hν_mem) _).2.2.2.1
  have hcard_R₁_le : #R₁ ≤ Q / q j := by
    rw [hcard_R₁_eq]
    have hle : ∏ ν ∈ (Finset.Icc 1 k).erase j, (q ν - 1) ≤
        ∏ ν ∈ (Finset.Icc 1 k).erase j, q ν :=
      Finset.prod_le_prod fun ν _ ↦ Nat.sub_le (q ν) 1
    have hmul : q j * ∏ ν ∈ (Finset.Icc 1 k).erase j, q ν = Q := by
      rw [Finset.mul_prod_erase (Finset.Icc 1 k) q hj, ← primeProd_def q k]
    have hqj_pos : 0 < q j := lt_of_lt_of_le (by decide) (hq5 j hj)
    rwa [← hmul, Nat.mul_div_right _ hqj_pos]
  have hR₀_ne : R₀.Nonempty := Finset.card_pos.mp (by rw [hcard_R₀]; positivity)
  have hR₁_ne : R₁.Nonempty := Finset.card_pos.mp <| by
    rw [hcard_R₁_eq]
    exact Finset.prod_pos fun ν hν ↦ by have := hq5 ν (Finset.mem_of_mem_erase hν); omega
  have hR₀_sub : R₀ ⊆ Finset.Ico 0 (Q : ℤ) := by
    simpa only [← primeProd_def q k] using crtLiftSet_subset_Ico k q Afam
  have hR₁_sub : R₁ ⊆ Finset.Ico 0 (Q : ℤ) := by
    simpa only [← primeProd_def q k] using crtLiftSet_subset_Ico k q Bfam
  refine ⟨R₀, R₁, ⟨hR₀_ne, hR₁_ne, hR₀_sub, hR₁_sub⟩, ?_, ?_, ?_, ⟨hcard_R₀, hcard_R₁_le⟩⟩
  · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hmem := (mem_crtLiftSet.mp hx).2.2 j hj
      rwa [hAfam_j, Finset.mem_singleton] at hmem
    · have hmem := (mem_crtLiftSet.mp hx).2.2 j hj
      rwa [hBfam_j, Finset.mem_singleton] at hmem
  · refine ⟨fun x hx ν hν ↦ ?_, fun x hx ν hν ↦ ?_⟩
    · refine lem23_disjoint_coset Sfam 0 ν hν (e ν : ℤ) ?_ x hx
      by_cases hνj : ν = j
      · subst hνj; change _ ∉ Afam ν; rw [hAfam_j, Finset.mem_singleton]; exact hf.symm
      · change _ ∉ Afam ν; simp only [Afam, hνj, ↓reduceDIte, hν, ↓reduceIte]
        exact (pair_erase_sumset_univ (hprime ν hν) (hq5 ν hν) _).1
    · refine lem23_disjoint_coset Sfam 1 ν hν (e ν : ℤ) ?_ x hx
      by_cases hνj : ν = j
      · subst hνj; change _ ∉ Bfam ν; rw [hBfam_j, Finset.mem_singleton]; exact hf.symm
      · change _ ∉ Bfam ν; simp only [Bfam, hνj, ↓reduceDIte, hν]
        exact (pair_erase_sumset_univ (hprime ν hν) (hq5 ν hν) _).2.1
  · have hfull : ∀ ν ∈ Finset.Icc 1 k, ν ≠ j → ∀ w : ZMod (q ν), w ∈ ∑ i : Fin 2, Sfam ν i := by
      intro ν hν hνj w
      rw [Fin.sum_univ_two]
      change w ∈ Afam ν + Bfam ν
      simp only [Afam, Bfam, hνj, ↓reduceDIte, hν, ↓reduceIte]
      exact (pair_erase_sumset_univ (hprime ν hν) (hq5 ν hν) _).2.2.2.2 w
    have hmod := lem23_sumset_mod_single hk1 (by decide : 1 ≤ 2) hq2 hcop Sfam hj hfull
    rw [← primeProd_def q k] at hmod
    have hsum_R : ∑ i : Fin 2, crtLiftSet k q (fun ν ↦ Sfam ν i) = R₀ + R₁ := Fin.sum_univ_two _
    intro u
    rw [← hsum_R, hmod u, Fin.sum_univ_two]
    change (u : ZMod (q j)) ∈ Afam j + Bfam j ↔ _
    rw [hAfam_j, hBfam_j, Finset.singleton_add_singleton, Finset.mem_singleton]

/-! ### Prefix Residue Avoidance and Sumset Interval Coverings -/

/-- Given `2 ≤ m ≤ h`, `1 ≤ k ≤ N`, `Q = primeProd q k`, and finite sets
`F i ⊆ [u i + (m + 2) Q, v i - (m + 2) Q]` avoiding `e ν (mod q ν)` for `1 ≤ ν ≤ k`, there exist
perturbed sets `Fstar i ⊆ [u i, v i]` whose sumset contains `∑ i, F i`, satisfying
`#(Fstar i) ≤ (2 * m + 3) * #(F i)`, preserving congruence modulo `Q` to base elements in `F i`
while achieving `AvoidsPrefixResidues N k e q L`, and keeping every sum in `∑ i, Fstar i` within
`m (m + 1) Q` of `∑ i, F i`. -/
theorem lem28_ii {m h N k : ℕ} (hm2 : 2 ≤ m) (hmh : m ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {q₀ Cstar L : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    (u v : Fin m → ℤ) (F : Fin m → Finset ℤ)
    (hF_sub : ∀ i : Fin m,
      F i ⊆ Finset.Icc (u i + ((m : ℤ) + 2) * (primeProd q k : ℤ))
        (v i - ((m : ℤ) + 2) * (primeProd q k : ℤ)))
    (hF_avoid : ∀ i : Fin m, ∀ x ∈ F i, ∀ ν ∈ Finset.Icc 1 k,
      ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) :
    let Q := primeProd q k
    ∃ Fstar : Fin m → Finset ℤ,
      (∀ i : Fin m, Fstar i ⊆ Finset.Icc (u i) (v i)) ∧
      ((∑ i : Fin m, F i) ⊆ ∑ i : Fin m, Fstar i) ∧
      (∀ i : Fin m, #(Fstar i) ≤ (2 * m + 3) * #(F i)) ∧
      (∀ i : Fin m, ∀ x ∈ Fstar i,
        (∃ z ∈ F i, x ≡ z [ZMOD (Q : ℤ)]) ∧ AvoidsPrefixResidues N k e q L x) ∧
      (∀ y ∈ ∑ i : Fin m, Fstar i,
        ∃ y₀ ∈ ∑ i : Fin m, F i, |y - y₀| ≤ (m : ℤ) * ((m : ℤ) + 1) * (Q : ℤ)) := by
  intro Q
  have hh : 2 ≤ h := le_trans hm2 hmh
  have hQ5 : 5 ≤ Q := five_le_primeProd hh hk1 hkN hq
  have hQ1 : 1 ≤ Q := le_trans (by decide : 1 ≤ 5) hQ5
  by_cases hk_case : k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L
  · obtain ⟨hk_lt, _⟩ := hk_case
    let ℓ : ℕ := q (k + 1)
    let b : ℤ := (e (k + 1) : ℤ)
    have hq_iff := primeGrowthSeq_iff.mp hq
    have hk1_mem : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hℓ_prime : Nat.Prime ℓ := hq_iff.1 (k + 1) hk1_mem
    have hℓ_odd : 2 < ℓ := hq.odd hh (by omega) (by omega)
    have hsub_k1 : Finset.Icc 1 (k + 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
    have hcop : Nat.Coprime Q ℓ := coprime_primeProd_succ
      (fun i hi ↦ hq_iff.1 i (hsub_k1 hi))
      (fun i hi j hj hij ↦ hq_iff.2.1 i (hsub_k1 hi) j (hsub_k1 hj) hij)
    let Fstar : Fin m → Finset ℤ := fun i ↦ daggerSet Q m ℓ b (F i)
    obtain ⟨hsum_sub, hcard_le, hprox⟩ := lem22 hQ1 hm2 hℓ_prime hℓ_odd hcop b F
    refine ⟨Fstar, ?_, hsum_sub, hcard_le, ?_, hprox⟩
    · intro i x hx
      exact Finset.mem_Icc.mpr
        (daggerSet_subset_Icc hQ1 (fun z hz ↦ Finset.mem_Icc.mp (hF_sub i hz)) x hx)
    · intro i x hx
      obtain ⟨⟨z, hz, hxz⟩, hnot_ℓ⟩ := mem_daggerSet_modEq_base hx
      refine ⟨⟨z, hz, hxz⟩, avoidsPrefixResidues_iff.mpr ⟨?_, fun _ _ ↦ hnot_ℓ⟩⟩
      exact not_modEq_of_modEq_primeProd hxz (hF_avoid i z hz)
  · refine ⟨F, ?_, Finset.Subset.refl _, ?_, ?_, ?_⟩
    · intro i x hx
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hF_sub i hx)
      have hpad_pos : 0 < ((m : ℤ) + 2) * (Q : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
    · intro i
      exact Nat.le_mul_of_pos_left _ (by omega)
    · intro i x hx
      refine ⟨⟨x, hx, Int.ModEq.refl x⟩, avoidsPrefixResidues_iff.mpr ⟨hF_avoid i x hx, ?_⟩⟩
      intro hk_lt hq2L
      exact False.elim (hk_case ⟨hk_lt, hq2L⟩)
    · intro y hy
      refine ⟨y, hy, ?_⟩
      rw [sub_self, abs_zero]
      positivity

/-- Given `2 ≤ m ≤ h`, `1 ≤ k ≤ N`, `Q = primeProd q k`, nonempty coset-avoiding residue sets
`R i ⊆ [0, Q)`, and integer intervals `U = [u, v]` and `V_i = [u_v i, v_v i]` satisfying
`#(V_i) ≥ c * X`, `#U ≤ C * X`, and `U + [⌈-c * X⌉, ⌊c * X⌋] ⊆ ∑ i, V_i` at scale `Q ≤ η * X`,
there exist subsets `D i ⊆ V_i` whose sumset covers all `n ∈ U` with `(n : ZMod Q) ∈ Ω`, obeying
the explicit cardinality bound of order `(X / Q) ^ (1 / m) * #(R i)` and ensuring every `x ∈ D i`
satisfies `x % Q ∈ R i` and `AvoidsPrefixResidues N k e q L x`. -/
theorem lem28_i {m h N k : ℕ} (hm2 : 2 ≤ m) (hmh : m ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {q₀ Cstar L c C X ζ η : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    {R : Fin m → Finset ℤ} (hR_ne : ∀ i, (R i).Nonempty)
    (hR_sub : ∀ i, R i ⊆ Finset.Ico 0 (primeProd q k : ℤ))
    (hR_avoid : ∀ i : Fin m, ∀ x ∈ R i, ∀ ν ∈ Finset.Icc 1 k,
      ¬ (x ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]))
    {u_v v_v : Fin m → ℤ} {u v : ℤ} (hc : 0 < c) (hC : 0 < C) (hX : 0 < X)
    (hV_card : ∀ i : Fin m, c * X ≤ (#(Finset.Icc (u_v i) (v_v i)) : ℝ))
    (hU_card : (#(Finset.Icc u v) : ℝ) ≤ C * X)
    (hUV_sum : Finset.Icc u v + Finset.Icc ⌈-c * X⌉ ⌊c * X⌋ ⊆
      ∑ i : Fin m, Finset.Icc (u_v i) (v_v i))
    (hζ_pos : 0 < ζ) (hζ_le : ζ ≤ c / 8) (hη_pos : 0 < η)
    (hη_le : η ≤ min (ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7)))
      (c / (8 * ((m : ℝ) * ((m : ℝ) + 2) + 4 * (m : ℝ) + 10))))
    (hQ_le : (primeProd q k : ℝ) ≤ η * X) :
    let Q := primeProd q k
    let Ω := (∑ i : Fin m, R i).image (Int.cast : ℤ → ZMod Q)
    ∃ D : Fin m → Finset ℤ,
      (∀ i : Fin m, D i ⊆ Finset.Icc (u_v i) (v_v i)) ∧
      (∀ n ∈ Finset.Icc u v, (n : ZMod Q) ∈ Ω → n ∈ ∑ i : Fin m, D i) ∧
      (∀ i : Fin m, (#(D i) : ℝ) ≤
        ((2 * m + 3 : ℕ) : ℝ) * (3 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ) *
          ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ)) * (#(R i) : ℝ)) ∧
      (∀ i : Fin m, ∀ x ∈ D i, x % (Q : ℤ) ∈ R i ∧ AvoidsPrefixResidues N k e q L x) := by
  intro Q Ω
  have hh : 2 ≤ h := le_trans hm2 hmh
  have hQ1 : 1 ≤ Q := le_trans (by decide : 1 ≤ 5) (five_le_primeProd hh hk1 hkN hq)
  have hη_le_K : η ≤ min (ζ / ((2 : ℝ) ^ (m + 3) * ((m : ℝ) + 7)))
      (c / (8 * ((m : ℝ) * ((m + 2 : ℕ) : ℝ) + 4 * (m : ℝ) + 10))) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hη_le
  obtain ⟨_, ⟨_, hM_ub⟩, N₀, b, _, hN₀_ub, hshift_sub, hcov, hbiUnion_card⟩ :=
    lem25_placement (K := m + 2) hm2 hQ1 hR_ne hR_sub hc hC hX hV_card hU_card hUV_sum
      hζ_pos hζ_le hη_pos hη_le_K hQ_le
  let M : ℕ := ⌊(ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ))⌋₊
  let G : Fin m → Finset ℤ := fun i ↦ digitBlockSet Q M i.val (R i)
  let H : Fin m → Finset ℤ := fun i ↦
    (Finset.univ : Finset (Fin N₀)).biUnion fun μ ↦ G i + {b μ i * (Q : ℤ)}
  have hH_sub : ∀ i : Fin m,
      H i ⊆ Finset.Icc (u_v i + ((m : ℤ) + 2) * (Q : ℤ))
        (v_v i - ((m : ℤ) + 2) * (Q : ℤ)) := by
    intro i
    refine Finset.biUnion_subset.mpr fun μ _ ↦ ?_
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hshift_sub μ i
  have hH_mod : ∀ i : Fin m, ∀ z ∈ H i, z % (Q : ℤ) ∈ R i := by
    intro i z hz
    obtain ⟨μ, _, hzμ⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨g, hg, _, hsing, rfl⟩ := Finset.mem_add.mp hzμ
    rw [Finset.mem_singleton.mp hsing, Int.add_mul_emod_self_right]
    exact digitBlockSet_mod_mem hQ1 (hR_sub i) hg
  have hH_avoid : ∀ i : Fin m, ∀ z ∈ H i, ∀ ν ∈ Finset.Icc 1 k,
      ¬ (z ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) := by
    intro i z hz
    have hr : z % (Q : ℤ) ∈ R i := hH_mod i z hz
    have hzr : z ≡ z % (Q : ℤ) [ZMOD (Q : ℤ)] := (Int.mod_modEq z (Q : ℤ)).symm
    exact not_modEq_of_modEq_primeProd hzr (hR_avoid i (z % (Q : ℤ)) hr)
  obtain ⟨D, hD_sub, hHD_sum, hD_card, hD_avoid, _⟩ :=
    lem28_ii hm2 hmh hk1 hkN hq u_v v_v H hH_sub hH_avoid
  refine ⟨D, hD_sub, ?_, ?_, ?_⟩
  · intro n hn hΩ
    obtain ⟨μ, hμ⟩ := hcov n hn hΩ
    have hμ_sub : ∑ i : Fin m, (G i + {b μ i * (Q : ℤ)}) ⊆ ∑ i : Fin m, H i :=
      finset_sum_subset_sum fun i ↦
        Finset.subset_biUnion_of_mem (fun ν : Fin N₀ ↦ G i + {b ν i * (Q : ℤ)})
          (Finset.mem_univ μ)
    exact hHD_sum (hμ_sub hμ)
  · intro i
    have hcard_nat : #(D i) ≤ (2 * m + 3) * (N₀ * M * #(R i)) :=
      (hD_card i).trans (Nat.mul_le_mul_left (2 * m + 3) (hbiUnion_card i))
    have hcard_real : (#(D i) : ℝ) ≤
        ((2 * m + 3 : ℕ) : ℝ) * (N₀ : ℝ) * (M : ℝ) * (#(R i) : ℝ) := by
      have hcast : (#(D i) : ℝ) ≤ (((2 * m + 3) * (N₀ * M * #(R i)) : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
      simpa only [Nat.cast_mul, mul_assoc] using hcast
    have hN₀_real : (N₀ : ℝ) ≤ 3 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ := by
      have hcast : (N₀ : ℝ) ≤ ((3 + ⌊3 * (2 : ℝ) ^ (m + 1) * C / ζ⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hN₀_ub
      rw [Nat.cast_add, Nat.cast_ofNat] at hcast
      linarith [Nat.floor_le (by positivity : 0 ≤ 3 * (2 : ℝ) ^ (m + 1) * C / ζ)]
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
    have hM_split : (M : ℝ) ≤ ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ)) := by
      calc
        (M : ℝ) ≤ (ζ * X / (Q : ℝ)) ^ (1 / (m : ℝ)) := hM_ub
        _ = (ζ * (X / (Q : ℝ))) ^ (1 / (m : ℝ)) := by rw [mul_div_assoc]
        _ = ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ)) :=
              Real.mul_rpow hζ_pos.le (div_nonneg hX.le hQ_pos.le)
    have hNM_le : (N₀ : ℝ) * (M : ℝ) ≤
        (3 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ) *
          (ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ))) :=
      mul_le_mul hN₀_real hM_split (Nat.cast_nonneg M) (by positivity)
    calc
      (#(D i) : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) * ((N₀ : ℝ) * (M : ℝ)) * (#(R i) : ℝ) := by
            linarith
      _ ≤ ((2 * m + 3 : ℕ) : ℝ) *
            ((3 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ) *
              (ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ)))) * (#(R i) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hNM_le (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
      _ = ((2 * m + 3 : ℕ) : ℝ) * (3 + 3 * (2 : ℝ) ^ (m + 1) * C / ζ) *
            ζ ^ (1 / (m : ℝ)) * (X / (Q : ℝ)) ^ (1 / (m : ℝ)) * (#(R i) : ℝ) := by
            ring
  · intro i x hx
    obtain ⟨⟨z, hz, hxz⟩, havoid⟩ := hD_avoid i x hx
    have hmod_eq : x % (Q : ℤ) = z % (Q : ℤ) := hxz
    exact ⟨hmod_eq ▸ hH_mod i z hz, havoid⟩

/-- Pointwise subtraction of a closed integer interval `Finset.Icc u₁ v₁` from `{n}` equals the
reflected closed integer interval `Finset.Icc (n - v₁) (n - u₁)`. -/
theorem singleton_sub_Icc (n u₁ v₁ : ℤ) :
    ({n} : Finset ℤ) - Finset.Icc u₁ v₁ = Finset.Icc (n - v₁) (n - u₁) := by
  ext x
  simp only [Finset.mem_sub, Finset.mem_singleton, Finset.mem_Icc, exists_eq_left]
  constructor
  · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
    omega
  · rintro ⟨hx1, hx2⟩
    exact ⟨n - x, ⟨by omega, by omega⟩, by ring⟩

/-- Given `h ≥ 2`, `1 ≤ k ≤ N`, `Q = primeProd q k`, integer intervals `K₀ = [u₀, v₀]` and
`K₁ = [u₁, v₁]` satisfying `3 * Q + 1 ≤ #(K₀ ∩ ({n} - K₁))`, and residues `ξ + υ ≡ n (mod Q)`
avoiding `e ν (mod q ν)` for `1 ≤ ν ≤ k`, there exist `x ∈ K₀` and `y ∈ K₁` with `x + y = n`,
`x ≡ ξ (mod Q)`, `y ≡ υ (mod Q)`, and simultaneous `AvoidsPrefixResidues N k e q L`. -/
theorem lem28_iii {h N k : ℕ} (hh : 2 ≤ h) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {q₀ Cstar L : ℝ} {e q : ℕ → ℕ} (hq : PrimeGrowthSeq h q₀ Cstar N q)
    {n ξ υ u₀ v₀ u₁ v₁ : ℤ}
    (hI_card : 3 * primeProd q k + 1 ≤
      #(Finset.Icc u₀ v₀ ∩ (({n} : Finset ℤ) - Finset.Icc u₁ v₁)))
    (hξυ : ξ + υ ≡ n [ZMOD (primeProd q k : ℤ)])
    (havoid : ∀ ν ∈ Finset.Icc 1 k,
      ¬ (ξ ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)]) ∧ ¬ (υ ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) :
    let Q := primeProd q k
    ∃ x ∈ Finset.Icc u₀ v₀, ∃ y ∈ Finset.Icc u₁ v₁,
      x + y = n ∧ x ≡ ξ [ZMOD (Q : ℤ)] ∧ y ≡ υ [ZMOD (Q : ℤ)] ∧
        AvoidsPrefixResidues N k e q L x ∧ AvoidsPrefixResidues N k e q L y := by
  intro Q
  have hQ5 : 5 ≤ Q := five_le_primeProd hh hk1 hkN hq
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast (by omega : 0 < Q)
  let a : ℤ := max u₀ (n - v₁)
  let d : ℤ := min v₀ (n - u₁)
  have hI_eq : Finset.Icc u₀ v₀ ∩ (({n} : Finset ℤ) - Finset.Icc u₁ v₁) = Finset.Icc a d := by
    rw [singleton_sub_Icc]
    ext z
    simp only [Finset.mem_inter, Finset.mem_Icc, a, d, max_le_iff, le_min_iff]
    tauto
  rw [hI_eq] at hI_card
  have had_le : a ≤ d := Finset.nonempty_Icc.mp (Finset.card_pos.mp (by omega))
  have had_gap : a + 3 * (Q : ℤ) ≤ d := by
    rw [Int.card_Icc] at hI_card
    have hcast : ((3 * Q + 1 : ℕ) : ℤ) ≤ ((d + 1 - a).toNat : ℤ) := by exact_mod_cast hI_card
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    linarith
  let t : ℤ := (ξ - a) % (Q : ℤ)
  have ht_nn : 0 ≤ t := Int.emod_nonneg (ξ - a) hQ_pos.ne'
  have ht_lt : t < (Q : ℤ) := Int.emod_lt_of_pos (ξ - a) hQ_pos
  have ht_mod : t ≡ ξ - a [ZMOD (Q : ℤ)] := Int.mod_modEq (ξ - a) (Q : ℤ)
  let xs : ℤ → ℤ := fun s ↦ a + t + s * (Q : ℤ)
  let ys : ℤ → ℤ := fun s ↦ n - xs s
  have hbase : ∀ s : ℤ, 0 ≤ s → s ≤ 2 →
      xs s ∈ Finset.Icc u₀ v₀ ∧ ys s ∈ Finset.Icc u₁ v₁ ∧ xs s + ys s = n ∧
        xs s ≡ ξ [ZMOD (Q : ℤ)] ∧ ys s ≡ υ [ZMOD (Q : ℤ)] ∧
        (∀ ν ∈ Finset.Icc 1 k, ¬ (xs s ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) ∧
        (∀ ν ∈ Finset.Icc 1 k, ¬ (ys s ≡ (e ν : ℤ) [ZMOD (q ν : ℤ)])) := by
    intro s hs0 hs2
    have hxs_I : xs s ∈ Finset.Icc a d := by
      refine Finset.mem_Icc.mpr ⟨by dsimp [xs]; nlinarith, ?_⟩
      have hmul : s * (Q : ℤ) ≤ 2 * (Q : ℤ) := mul_le_mul_of_nonneg_right hs2 hQ_pos.le
      dsimp [xs]; omega
    rw [← hI_eq, Finset.mem_inter] at hxs_I
    have hxs_sub : xs s ∈ Finset.Icc (n - v₁) (n - u₁) := by
      simpa only [singleton_sub_Icc] using hxs_I.2
    obtain ⟨hxs_lo, hxs_hi⟩ := Finset.mem_Icc.mp hxs_sub
    have hys_mem : ys s ∈ Finset.Icc u₁ v₁ :=
      Finset.mem_Icc.mpr ⟨by dsimp [ys]; omega, by dsimp [ys]; omega⟩
    have hxs_mod : xs s ≡ ξ [ZMOD (Q : ℤ)] := by
      have h1 : a + t ≡ a + (ξ - a) [ZMOD (Q : ℤ)] := ht_mod.add_left a
      have h2 : s * (Q : ℤ) ≡ 0 [ZMOD (Q : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (Q : ℤ) s)
      simpa only [xs, add_sub_cancel, add_zero] using h1.add h2
    have hys_mod : ys s ≡ υ [ZMOD (Q : ℤ)] := by
      have hsub : n - xs s ≡ (ξ + υ) - ξ [ZMOD (Q : ℤ)] := hξυ.symm.sub hxs_mod
      simpa only [ys, add_sub_cancel_left] using hsub
    exact ⟨hxs_I.1, hys_mem, by dsimp [ys]; ring, hxs_mod, hys_mod,
      not_modEq_of_modEq_primeProd hxs_mod fun ν hν ↦ (havoid ν hν).1,
      not_modEq_of_modEq_primeProd hys_mod fun ν hν ↦ (havoid ν hν).2⟩
  by_cases hk_case : k < N ∧ (q (k + 1) : ℝ) ≤ 2 * L
  · obtain ⟨hk_lt, _⟩ := hk_case
    let ℓ : ℕ := q (k + 1)
    let b : ℤ := (e (k + 1) : ℤ)
    have hq_iff := primeGrowthSeq_iff.mp hq
    have hℓ5 : 5 ≤ ℓ := hq.five_le hh (by omega) (by omega)
    have hsub_k1 : Finset.Icc 1 (k + 1) ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega)
    have hcop : Nat.Coprime Q ℓ := coprime_primeProd_succ
      (fun i hi ↦ hq_iff.1 i (hsub_k1 hi))
      (fun i hi j hj hij ↦ hq_iff.2.1 i (hsub_k1 hi) j (hsub_k1 hj) hij)
    have hxs_distinct : ∀ {r s : ℤ}, 1 ≤ s - r → s - r ≤ 2 →
        ¬ (xs s ≡ xs r [ZMOD (ℓ : ℤ)]) := by
      intro r s hsr1 hsr2 hmod
      let d_nat : ℕ := (s - r).toNat
      have hd_cast : (d_nat : ℤ) = s - r := Int.toNat_of_nonneg (by omega)
      have hdvd_int : (ℓ : ℤ) ∣ ((d_nat * Q : ℕ) : ℤ) := by
        have hdiff : xs s - xs r = ((d_nat * Q : ℕ) : ℤ) := by
          rw [Nat.cast_mul, hd_cast]; dsimp [xs]; ring
        exact hdiff ▸ hmod.symm.dvd
      have hdvd_nat : ℓ ∣ d_nat :=
        hcop.symm.dvd_of_dvd_mul_right (Int.ofNat_dvd.mp hdvd_int)
      have hle : ℓ ≤ d_nat := Nat.le_of_dvd (by omega) hdvd_nat
      omega
    have hys_distinct : ∀ {r s : ℤ}, 1 ≤ s - r → s - r ≤ 2 →
        ¬ (ys s ≡ ys r [ZMOD (ℓ : ℤ)]) := by
      intro r s hsr1 hsr2 hmod
      apply hxs_distinct hsr1 hsr2
      have hneg : n - ys s ≡ n - ys r [ZMOD (ℓ : ℤ)] := (Int.ModEq.refl n).sub hmod
      simpa only [ys, sub_sub_cancel] using hneg
    have hex_s : ∃ s : ℤ, 0 ≤ s ∧ s ≤ 2 ∧
        ¬ (xs s ≡ b [ZMOD (ℓ : ℤ)]) ∧ ¬ (ys s ≡ b [ZMOD (ℓ : ℤ)]) := by
      by_cases h0 : ¬ (xs 0 ≡ b [ZMOD (ℓ : ℤ)]) ∧ ¬ (ys 0 ≡ b [ZMOD (ℓ : ℤ)])
      · exact ⟨0, le_rfl, by decide, h0.1, h0.2⟩
      · by_cases h1 : ¬ (xs 1 ≡ b [ZMOD (ℓ : ℤ)]) ∧ ¬ (ys 1 ≡ b [ZMOD (ℓ : ℤ)])
        · exact ⟨1, by decide, by decide, h1.1, h1.2⟩
        · refine ⟨2, by decide, le_rfl, ?_, ?_⟩
          · intro hx2
            have hx0 : ¬ (xs 0 ≡ b [ZMOD (ℓ : ℤ)]) := fun hx0 ↦
              hxs_distinct (r := 0) (s := 2) (by decide) (by decide) (hx2.trans hx0.symm)
            have hx1 : ¬ (xs 1 ≡ b [ZMOD (ℓ : ℤ)]) := fun hx1 ↦
              hxs_distinct (r := 1) (s := 2) (by decide) (by decide) (hx2.trans hx1.symm)
            have hy0 : ys 0 ≡ b [ZMOD (ℓ : ℤ)] := by
              by_contra hy0; exact h0 ⟨hx0, hy0⟩
            have hy1 : ys 1 ≡ b [ZMOD (ℓ : ℤ)] := by
              by_contra hy1; exact h1 ⟨hx1, hy1⟩
            exact hys_distinct (r := 0) (s := 1) (by decide) (by decide) (hy1.trans hy0.symm)
          · intro hy2
            have hy0 : ¬ (ys 0 ≡ b [ZMOD (ℓ : ℤ)]) := fun hy0 ↦
              hys_distinct (r := 0) (s := 2) (by decide) (by decide) (hy2.trans hy0.symm)
            have hy1 : ¬ (ys 1 ≡ b [ZMOD (ℓ : ℤ)]) := fun hy1 ↦
              hys_distinct (r := 1) (s := 2) (by decide) (by decide) (hy2.trans hy1.symm)
            have hx0 : xs 0 ≡ b [ZMOD (ℓ : ℤ)] := by
              by_contra hx0; exact h0 ⟨hx0, hy0⟩
            have hx1 : xs 1 ≡ b [ZMOD (ℓ : ℤ)] := by
              by_contra hx1; exact h1 ⟨hx1, hy1⟩
            exact hxs_distinct (r := 0) (s := 1) (by decide) (by decide) (hx1.trans hx0.symm)
    obtain ⟨s, hs0, hs2, hxs_ℓ, hys_ℓ⟩ := hex_s
    obtain ⟨hx_mem, hy_mem, hsum, hx_mod, hy_mod, hx_av, hy_av⟩ := hbase s hs0 hs2
    exact ⟨xs s, hx_mem, ys s, hy_mem, hsum, hx_mod, hy_mod,
      avoidsPrefixResidues_iff.mpr ⟨hx_av, fun _ _ ↦ hxs_ℓ⟩,
      avoidsPrefixResidues_iff.mpr ⟨hy_av, fun _ _ ↦ hys_ℓ⟩⟩
  · obtain ⟨hx_mem, hy_mem, hsum, hx_mod, hy_mod, hx_av, hy_av⟩ :=
      hbase 0 le_rfl (by decide)
    have htail : k < N → (q (k + 1) : ℝ) ≤ 2 * L → False := fun hk_lt hq2L ↦
      hk_case ⟨hk_lt, hq2L⟩
    exact ⟨xs 0, hx_mem, ys 0, hy_mem, hsum, hx_mod, hy_mod,
      avoidsPrefixResidues_iff.mpr ⟨hx_av, fun h1 h2 ↦ False.elim (htail h1 h2)⟩,
      avoidsPrefixResidues_iff.mpr ⟨hy_av, fun h1 h2 ↦ False.elim (htail h1 h2)⟩⟩

end Papers.arxiv_2609_38865
