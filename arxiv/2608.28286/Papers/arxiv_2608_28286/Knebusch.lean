module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyabrata Mandal, "Norm Principles for
   ${\rm Go}(q)$ and ${\rm Spin}(q)$", arXiv:2608.28286, https://arxiv.org/abs/2608.28286, DOI:
   https://doi.org/10.64837/GSA.11.3.5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_28286.Preliminaries
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.ReverseNorm
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange

import PaperLib.FieldTheory.QuadraticForm.Springer.OddDegree
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.CliffordAlgebra.Lipschitz.Generators
import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Basic

/-!
# Section 3.2: Knebusch's Norm Principle and the Spinor Norm

This module formalizes Section 3.2 of Priyabrata Mandal, *"Norm Principles for ${\rm GO}(q)$ and
${\rm Spin}(q)$"* (`arXiv:2608.28286`) under standard Lean axioms:

* The non-group-form example $q = \langle 1, 1, 1 \rangle_\mathbb{Q}$ (`sumThreeSquaresRat`),
  showing $1, 2, 2^{-1}, 14 \in D(q)$ while $7 = 2^{-1} \cdot 14 \notin D(q)$, hence $q$ is not a
  group form.
* **Theorem 3.4** (`knebusch_norm_principle`): Knebusch's norm principle for a regular quadratic
  form $q$ over a field $F$ ($\mathrm{char}\,F \ne 2$) and a finite extension $K/F$ of degree $n$,
  asserting $N_{K/F}(x) \in D^n(q)$ for every $x \in D(q_K)$.
* **Remark 3.5**: the even Clifford group $\Gamma^+(V, q)$ (`evenCliffordGroup`), the spinor norm
  homomorphism $\mathrm{Sn} : \Gamma^+(V, q) \to F^\times$ (`evenCliffordSpinorNorm`), the
  identification $\ker(\mathrm{Sn}) \cong \mathrm{Spin}(V, q)$
  (`ker_evenCliffordSpinorNorm_equiv_spinGroup`), the exact image characterization
  $\mathrm{im}(\mathrm{Sn}_F) = \bigcup_{k \ge 0} D^{2k}(q)$ (`range_evenCliffordSpinorNorm`),
  the counterexample $\langle -1 \rangle_\mathbb{R}$ showing odd-length products of values need not
  lie in $\mathrm{im}(\mathrm{Sn}_F)$ (`neg_one_not_mem_range_evenCliffordSpinorNorm_negSq`), and
  the resulting norm principle for $\mathrm{Sn}$ (`normPrincipleHolds_evenCliffordSpinorNorm`).
-/

public section

namespace Papers.arxiv_2608_28286

universe u v w

open Polynomial TauCeti
open scoped TensorProduct

/-! ### Non-group-form example: $\langle 1, 1, 1 \rangle_\mathbb{Q}$ -/

/-- The ternary sum-of-squares form $q = \langle 1, 1, 1 \rangle = x^2 + y^2 + z^2$ over
$\mathbb{Q}$ (`sn-article.tex:398`). -/
def sumThreeSquaresRat : QuadraticForm ℚ (Fin 3 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ ![1, 1, 1]

lemma sumThreeSquaresRat_def :
    sumThreeSquaresRat = QuadraticMap.weightedSumSquares ℚ ![1, 1, 1] := by
  rfl

@[simp]
theorem sumThreeSquaresRat_apply (v : Fin 3 → ℚ) :
    sumThreeSquaresRat v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [sumThreeSquaresRat_def, QuadraticMap.weightedSumSquares_apply]
  simp [Fin.sum_univ_three, sq, add_assoc]

/-- The values $1, 2, 2^{-1}, 14$ all lie in $D(\langle 1, 1, 1 \rangle_\mathbb{Q})$
(`sn-article.tex:398`). -/
theorem one_two_invTwo_fourteen_mem_unitValueSet_sumThreeSquaresRat :
    (1 : ℚˣ) ∈ sumThreeSquaresRat.unitValueSet ∧
      Units.mk0 (2 : ℚ) (by norm_num) ∈ sumThreeSquaresRat.unitValueSet ∧
      (Units.mk0 (2 : ℚ) (by norm_num))⁻¹ ∈ sumThreeSquaresRat.unitValueSet ∧
      Units.mk0 (14 : ℚ) (by norm_num) ∈ sumThreeSquaresRat.unitValueSet := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨![1, 0, 0], by simp⟩
  · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨![1, 1, 0], by norm_num⟩
  · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨![1 / 2, 1 / 2, 0], by norm_num⟩
  · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨![3, 2, 1], by norm_num⟩

private lemma int_sq_mod_eight (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hsq : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  have h1 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases (x % 8) <;> norm_num

private lemma int_sq_mod_four (x : ℤ) :
    x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hsq : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq]
  have h1 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases (x % 4) <;> norm_num

private lemma not_sum_three_sq_eq_seven_mul_sq :
    ∀ (n : ℕ), 0 < n → ∀ (a b c : ℤ), a ^ 2 + b ^ 2 + c ^ 2 ≠ 7 * (n : ℤ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a b c h
    by_cases hodd : n % 2 = 1
    · have hmod7 : (7 * (n : ℤ) ^ 2) % 8 = 7 := by
        have hn8 : ((n : ℤ) % 8) % 2 = 1 := by omega
        have h1 : 0 ≤ (n : ℤ) % 8 := Int.emod_nonneg _ (by norm_num)
        have h2 : (n : ℤ) % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
        have hnsq : (n : ℤ) ^ 2 % 8 = ((n : ℤ) % 8) ^ 2 % 8 := by
          rw [sq, sq, Int.mul_emod]
        have hmul : (7 * (n : ℤ) ^ 2) % 8 = (7 * ((n : ℤ) ^ 2 % 8)) % 8 := by
          simp [Int.mul_emod]
        rw [hmul, hnsq]
        interval_cases ((n : ℤ) % 8) <;> omega
      have hsum : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 7 := by rw [h, hmod7]
      have ha := int_sq_mod_eight a
      have hb := int_sq_mod_eight b
      have hc := int_sq_mod_eight c
      omega
    · have heven : n % 2 = 0 := by omega
      have h4 : (7 * (n : ℤ) ^ 2) % 4 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k : ℕ, n = 2 * k := ⟨n / 2, by omega⟩
        subst hk
        have : (7 * ((2 * k : ℕ) : ℤ) ^ 2) = 4 * (7 * (k : ℤ) ^ 2) := by push_cast; ring
        rw [this]
        omega
      have hsum4 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := by rw [h, h4]
      have ha4 := int_sq_mod_four a
      have hb4 := int_sq_mod_four b
      have hc4 := int_sq_mod_four c
      have ha0 : a ^ 2 % 4 = 0 := by omega
      have hb0 : b ^ 2 % 4 = 0 := by omega
      have hc0 : c ^ 2 % 4 = 0 := by omega
      have even_of_sq_mod_four : ∀ x : ℤ, x ^ 2 % 4 = 0 → ∃ y : ℤ, x = 2 * y := fun x hx => by
        have hsq : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by
          rw [sq, sq, Int.mul_emod]
        rw [hsq] at hx
        have h1 : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
        have h2 : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
        have hmod2 : x % 2 = 0 := by
          interval_cases h4x : x % 4 <;> simp_all <;> omega
        exact ⟨x / 2, by omega⟩
      obtain ⟨a', rfl⟩ := even_of_sq_mod_four a ha0
      obtain ⟨b', rfl⟩ := even_of_sq_mod_four b hb0
      obtain ⟨c', rfl⟩ := even_of_sq_mod_four c hc0
      obtain ⟨n', rfl⟩ : ∃ n' : ℕ, n = 2 * n' := ⟨n / 2, by omega⟩
      have hn'_lt : n' < 2 * n' := by omega
      have hn'_pos : 0 < n' := by omega
      refine ih n' hn'_lt hn'_pos a' b' c' ?_
      have h' : 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * (7 * (n' : ℤ) ^ 2) := by
        push_cast at h
        linarith
      linarith

/-- $7 \notin D(\langle 1, 1, 1 \rangle_\mathbb{Q})$: $7$ cannot be expressed as a sum of three
rational squares (`sn-article.tex:398`). -/
theorem seven_not_mem_unitValueSet_sumThreeSquaresRat :
    Units.mk0 (7 : ℚ) (by norm_num) ∉ sumThreeSquaresRat.unitValueSet := by
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
  rintro ⟨v, hv⟩
  rw [sumThreeSquaresRat_apply] at hv
  simp only [Units.val_mk0] at hv
  let d0 : ℕ := (v 0).den
  let d1 : ℕ := (v 1).den
  let d2 : ℕ := (v 2).den
  let n : ℕ := d0 * d1 * d2
  have hd0 : (d0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v 0).den_nz
  have hd1 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v 1).den_nz
  have hd2 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v 2).den_nz
  have hn_pos : 0 < n := Nat.mul_pos (Nat.mul_pos (v 0).pos (v 1).pos) (v 2).pos
  let a : ℤ := (v 0).num * (d1 : ℤ) * (d2 : ℤ)
  let b : ℤ := (v 1).num * (d0 : ℤ) * (d2 : ℤ)
  let c : ℤ := (v 2).num * (d0 : ℤ) * (d1 : ℤ)
  have hv0 : v 0 = ((v 0).num : ℚ) / (d0 : ℚ) := (Rat.num_div_den (v 0)).symm
  have hv1 : v 1 = ((v 1).num : ℚ) / (d1 : ℚ) := (Rat.num_div_den (v 1)).symm
  have hv2 : v 2 = ((v 2).num : ℚ) / (d2 : ℚ) := (Rat.num_div_den (v 2)).symm
  have hrat : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 = 7 * ((n : ℤ) : ℚ) ^ 2 := by
    have hmul := congrArg (fun t : ℚ => t * ((d0 : ℚ) * (d1 : ℚ) * (d2 : ℚ)) ^ 2) hv
    rw [hv0, hv1, hv2] at hmul
    simp only [a, b, c, n]
    push_cast
    field_simp [hd0, hd1, hd2] at hmul
    linarith
  have hint : a ^ 2 + b ^ 2 + c ^ 2 = 7 * (n : ℤ) ^ 2 := by
    exact_mod_cast hrat
  exact not_sum_three_sq_eq_seven_mul_sq n hn_pos a b c hint

/-- The quadratic form $\langle 1, 1, 1 \rangle_\mathbb{Q}$ is not a group form
(`sn-article.tex:398`). -/
theorem not_isGroupForm_sumThreeSquaresRat : ¬IsGroupForm sumThreeSquaresRat := by
  rw [isGroupForm_iff_nonempty_and_mul_mem]
  rintro ⟨_, hmul⟩
  obtain ⟨_, _, hinv2, h14⟩ := one_two_invTwo_fourteen_mem_unitValueSet_sumThreeSquaresRat
  have h7eq :
      (Units.mk0 (2 : ℚ) (by norm_num))⁻¹ * Units.mk0 (14 : ℚ) (by norm_num) =
        Units.mk0 (7 : ℚ) (by norm_num) := by
    ext
    norm_num
  have h7 : Units.mk0 (7 : ℚ) (by norm_num) ∈ sumThreeSquaresRat.unitValueSet := by
    rw [← h7eq]
    exact hmul hinv2 h14
  exact seven_not_mem_unitValueSet_sumThreeSquaresRat h7

/-! ### Theorem 3.4: Knebusch's norm principle -/

private theorem prod_mem_unitValueSetPow {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} {m k : ℕ} {z : Fin m → Fˣ}
    (hz : ∀ i : Fin m, z i ∈ unitValueSetPow q k) :
    ∏ i : Fin m, z i ∈ unitValueSetPow q (m * k) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have h1 : ∏ i : Fin m, z i.castSucc ∈ unitValueSetPow q (m * k) :=
      ih fun i => hz i.castSucc
    have h2 : z (Fin.last m) ∈ unitValueSetPow q k := hz (Fin.last m)
    have hmul := mul_mem_unitValueSetPow h1 h2
    have hdim : m * k + k = (m + 1) * k := by ring
    rwa [hdim] at hmul

private theorem unitValueSet_nonempty_of_baseChange_nonempty {F K V : Type*} [Field F]
    [Invertible (2 : F)] [Field K] [Algebra F K] [AddCommGroup V] [Module F V]
    {q : QuadraticForm F V} (hq : q.Anisotropic) {x : Kˣ}
    (hx : x ∈ (q.baseChange K).unitValueSet) :
    q.unitValueSet.Nonempty := by
  by_cases hsub : Subsingleton V
  · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff] at hx
    rcases hx with ⟨w, hw⟩
    have hw0 : w = 0 := Subsingleton.elim w 0
    rw [hw0, map_zero] at hw
    exact (x.ne_zero hw.symm).elim
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hqv : q v ≠ 0 := fun h0 => hv (hq v h0)
    refine ⟨Units.mk0 (q v) hqv, ?_⟩
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
    exact ⟨v, rfl⟩

/-- Case i of Knebusch's norm principle (`sn-article.tex:413-416`): when $x \in F^\times$ is
represented by $q_K$, $N_{K/F}(x) \in D^{[K:F]}(q)$. -/
private theorem knebusch_case_i {F K V : Type*} [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) (a : Fˣ)
    (ha : Units.map (algebraMap F K).toMonoidHom a ∈ (q.baseChange K).unitValueSet) :
    fieldNormUnit F K (Units.map (algebraMap F K).toMonoidHom a) ∈
      unitValueSetPow q (Module.finrank F K) := by
  by_cases haniso : q.Anisotropic
  · have hne : q.unitValueSet.Nonempty :=
      unitValueSet_nonempty_of_baseChange_nonempty haniso ha
    rw [fieldNormUnit_algebraMap]
    rcases Nat.even_or_odd (Module.finrank F K) with ⟨m, hm⟩ | hodd
    · have h2m : Module.finrank F K = 2 * m := by omega
      rw [h2m]
      exact even_pow_mem_unitValueSetPow hne a m
    · rcases hodd with ⟨m, hm⟩
      have hodd' : Odd (Module.finrank F K) := ⟨m, hm⟩
      have hrepK : (q.baseChange K).Represents (algebraMap F K (a : F)) := by
        simpa [QuadraticMap.mem_unitValueSet] using ha
      have hrepF : q.Represents (a : F) :=
        (QuadraticForm.represents_baseChange_iff_of_odd_finrank hodd' q hq a).mp hrepK
      have haD : a ∈ unitValueSetPow q 1 := by
        rw [unitValueSetPow_one, QuadraticMap.mem_unitValueSet]
        exact hrepF
      have h2m : a ^ (2 * m) ∈ unitValueSetPow q (2 * m) :=
        even_pow_mem_unitValueSetPow hne a m
      have hmul := mul_mem_unitValueSetPow haD h2m
      have hpow : a * a ^ (2 * m) = a ^ (Module.finrank F K) := by
        rw [hm, pow_succ']
      have hdim : 1 + 2 * m = Module.finrank F K := by omega
      rwa [hpow, hdim] at hmul
  · have hpos : 1 ≤ Module.finrank F K := Module.finrank_pos
    rw [unitValueSetPow_eq_univ_of_not_anisotropic hq haniso hpos]
    exact Set.mem_univ _

private theorem coeff_sq_two_mul_of_natDegree_le {F : Type*} [CommSemiring F]
    {f : F[X]} {r : ℕ} (hf : f.natDegree ≤ r) :
    (f ^ 2).coeff (2 * r) = (f.coeff r) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (r, r)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : r < a
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf ha), zero_mul]
    · have hb : r < b := by
        by_contra hble
        apply hne
        ext <;> dsimp <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hb), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]
    omega

private theorem mem_unitValueSet_baseChange_presentedForm_iff {F K : Type*} [Field F]
    [Invertible (2 : F)] [Field K] [Algebra F K] (p : RegularFormPresentation F) (x : Kˣ) :
    x ∈ ((presentedForm p).baseChange K).unitValueSet ↔
      ∃ v : Fin p.1 → K,
        (∑ i : Fin p.1, algebraMap F K (p.2 i : F) * (v i) ^ 2) = (x : K) := by
  have heq : ((presentedForm p).baseChange K).Equivalent
      (QuadraticMap.weightedSumSquares K (fun i : Fin p.1 => algebraMap F K (p.2 i : F))) := by
    rw [presentedForm_eq_weightedSumSquares p]
    exact ⟨QuadraticForm.baseChangeWeightedSumSquares (A := K) (fun i : Fin p.1 => (p.2 i : F))⟩
  rw [heq.unitValueSet_eq, QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
  refine exists_congr fun v => ?_
  simp [QuadraticMap.weightedSumSquares_apply, sq]

private theorem pow_neg_one_eq_of_even_add {F : Type*} [Field F] {a b : ℕ}
    (h : Even (a + b)) : (-1 : F) ^ a = (-1 : F) ^ b := by
  have hprod : (-1 : F) ^ a * (-1 : F) ^ b = 1 := by
    rw [← pow_add]
    exact h.neg_one_pow
  have hsq : (-1 : F) ^ b * (-1 : F) ^ b = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨b, rfl⟩
  calc
    (-1 : F) ^ a = (-1 : F) ^ a * ((-1 : F) ^ b * (-1 : F) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : F) ^ a * (-1 : F) ^ b) * (-1 : F) ^ b := by ring
    _ = (-1 : F) ^ b := by rw [hprod, one_mul]

private theorem knebusch_norm_principle_presentedForm_same_univ
    {F : Type u} [Field F] [Invertible (2 : F)]
    (p : RegularFormPresentation F) (hp : (presentedForm p).Anisotropic) :
    ∀ (n : ℕ) (K : Type u) [Field K] [Algebra F K] [FiniteDimensional F K],
      Module.finrank F K = n →
      ∀ x : Kˣ, x ∈ ((presentedForm p).baseChange K).unitValueSet →
        fieldNormUnit F K x ∈ unitValueSetPow (presentedForm p) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hn x hx
    have hq_nd : (presentedForm p).Nondegenerate := nondegenerate_presentedForm p
    have hne : (presentedForm p).unitValueSet.Nonempty :=
      unitValueSet_nonempty_of_baseChange_nonempty hp hx
    by_cases hmemF : (x : K) ∈ Set.range (algebraMap F K)
    · rcases hmemF with ⟨a₀, ha₀⟩
      have ha0_ne : a₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at ha₀
        exact x.ne_zero ha₀.symm
      let a : Fˣ := Units.mk0 a₀ ha0_ne
      have hx_eq : x = Units.map (algebraMap F K).toMonoidHom a := by
        ext
        exact ha₀.symm
      rw [hx_eq, ← hn]
      exact knebusch_case_i (presentedForm p) hq_nd a (hx_eq ▸ hx)
    · -- Case ii: x ∉ F
      let E : IntermediateField F K := IntermediateField.adjoin F {(x : K)}
      let m : ℕ := Module.finrank E K
      let m' : ℕ := Module.finrank F E
      have hmul_dim : m' * m = n := by
        simpa [m, m', hn] using Module.finrank_mul_finrank F E K
      have hm_pos : 0 < m := Module.finrank_pos
      have hm'_pos : 0 < m' := Module.finrank_pos
      by_cases hm_gt : 1 < m
      · -- Subcase E ⊊ K (1 < m, m' < n)
        have hm'_lt : m' < n := by
          have : m' * 1 < m' * m := Nat.mul_lt_mul_of_pos_left hm_gt hm'_pos
          omega
        let : Invertible (2 : E) :=
          ⟨algebraMap F E ⅟(2 : F),
            by rw [← map_ofNat (algebraMap F E) 2, ← map_mul, invOf_mul_self, map_one],
            by rw [← map_ofNat (algebraMap F E) 2, ← map_mul, mul_invOf_self, map_one]⟩
        let xE_val : E := ⟨(x : K), IntermediateField.mem_adjoin_simple_self F (x : K)⟩
        have hxE_ne : xE_val ≠ 0 := by
          intro h0
          have : (x : K) = 0 := congrArg Subtype.val h0
          exact x.ne_zero this
        let xE : Eˣ := Units.mk0 xE_val hxE_ne
        have hx_map : Units.map (algebraMap E K).toMonoidHom xE = x := by
          ext
          rfl
        let qE : QuadraticForm E (E ⊗[F] (Fin p.1 → F)) := (presentedForm p).baseChange E
        have hqE_nd : qE.Nondegenerate := QuadraticForm.Nondegenerate.baseChange hq_nd
        have hbb : (qE.baseChange K).Equivalent ((presentedForm p).baseChange K) :=
          ⟨(QuadraticForm.baseChangeBaseChange (A := E) (B := K) (presentedForm p)).symm⟩
        have hxE_rep :
            Units.map (algebraMap E K).toMonoidHom xE ∈ (qE.baseChange K).unitValueSet := by
          rw [hbb.unitValueSet_eq, hx_map]
          exact hx
        have hnormEK : fieldNormUnit E K x ∈ unitValueSetPow qE m := by
          rw [← hx_map]
          exact knebusch_case_i qE hqE_nd xE hxE_rep
        rcases (mem_unitValueSetPow_iff qE m (fieldNormUnit E K x)).mp hnormEK with
          ⟨y, hy_mem, hy_prod⟩
        have hnorm_each : ∀ i : Fin m,
            fieldNormUnit F E (y i) ∈ unitValueSetPow (presentedForm p) m' :=
          fun i => ih m' hm'_lt E rfl (y i) (hy_mem i)
        have hprod_mem : ∏ i : Fin m, fieldNormUnit F E (y i) ∈
            unitValueSetPow (presentedForm p) (m * m') :=
          prod_mem_unitValueSetPow hnorm_each
        have hnorm_eq : fieldNormUnit F K x = ∏ i : Fin m, fieldNormUnit F E (y i) := by
          rw [← fieldNormUnit_trans (F := F) (E := E) (K := K) x, ← hy_prod, map_prod]
        have hdim_eq : m * m' = n := by rw [Nat.mul_comm, hmul_dim]
        rw [hnorm_eq, ← hdim_eq]
        exact hprod_mem
      · -- Subcase E = K (m = 1, so K = F(x))
        have hm_eq : m = 1 := by omega
        have hm'_eq : m' = n := by simpa [hm_eq] using hmul_dim
        have hn_pos : 0 < n := by omega
        have hE_top : E = ⊤ := by
          have hsub : E.toSubmodule = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by simpa [m', hn] using hm'_eq)
          ext y
          simp only [IntermediateField.mem_top, iff_true]
          have : y ∈ E.toSubmodule := by rw [hsub]; trivial
          exact this
        let eTop : E ≃ₐ[F] K :=
          (IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv
        have hint : IsIntegral F (x : K) := Algebra.IsIntegral.isIntegral (x : K)
        let pbE : PowerBasis F E := IntermediateField.adjoin.powerBasis hint
        let pb : PowerBasis F K := pbE.map eTop
        have hpb_gen : pb.gen = (x : K) := by
          change eTop pbE.gen = (x : K)
          simp [pbE, eTop]
        have hpb_dim : pb.dim = n := by
          have := pb.finrank
          omega
        let p_min : F[X] := minpoly F (x : K)
        have hp_monic : p_min.Monic := minpoly.monic hint
        have hp_ne : p_min ≠ 0 := hp_monic.ne_zero
        have hp_deg : p_min.natDegree = n := by
          have h1 : pbE.dim = p_min.natDegree := IntermediateField.adjoin.powerBasis_dim hint
          have h2 : pb.dim = pbE.dim := rfl
          omega
        have hnorm_x : Algebra.norm F (x : K) = (-1 : F) ^ n * p_min.eval 0 := by
          have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
          rw [hpb_gen, hpb_dim, Polynomial.coeff_zero_eq_eval_zero] at h1
          exact h1
        -- Represent x⁻¹ by polynomials of degree < n
        have hx_inv : x⁻¹ ∈ ((presentedForm p).baseChange K).unitValueSet :=
          inv_mem_unitValueSet hx
        obtain ⟨v, hv⟩ := (mem_unitValueSet_baseChange_presentedForm_iff p x⁻¹).mp hx_inv
        let f : Fin p.1 → F[X] := fun i =>
          ∑ j : Fin pb.dim, C (pb.basis.repr (v i) j) * X ^ (j : ℕ)
        have hf_eval : ∀ i : Fin p.1, aeval (x : K) (f i) = v i := fun i => by
          simp only [f, map_sum, map_mul, aeval_C, map_pow, aeval_X, ← hpb_gen]
          have hlin := pb.basis.sum_repr (v i)
          simpa [PowerBasis.coe_basis, Algebra.smul_def] using hlin
        have hf_deg : ∀ i : Fin p.1, (f i).natDegree < n := fun i => by
          by_cases h0 : f i = 0
          · rw [h0, natDegree_zero]; exact hn_pos
          · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            change Finset.univ.sup (fun j : Fin pb.dim =>
              (C (pb.basis.repr (v i) j) * X ^ (j : ℕ)).natDegree) < n
            rw [Finset.sup_lt_iff hn_pos]
            intro j _
            by_cases hc : pb.basis.repr (v i) j = 0
            · simp [hc, hn_pos]
            · rw [Polynomial.natDegree_C_mul_X_pow _ _ hc]
              exact hpb_dim ▸ j.isLt
        let Q_poly : F[X] := ∑ i : Fin p.1, C (p.2 i : F) * (f i) ^ 2
        have hQ_eval : aeval (x : K) Q_poly = ((x⁻¹ : Kˣ) : K) := by
          simp only [Q_poly, map_sum, map_mul, aeval_C, map_pow, hf_eval]
          exact hv
        have hXQ_eval : aeval (x : K) (X * Q_poly - 1) = 0 := by
          simp only [map_sub, map_mul, aeval_X, hQ_eval, map_one, Units.val_inv_eq_inv_val]
          rw [mul_inv_cancel₀ x.ne_zero, sub_self]
        have hdvd : p_min ∣ X * Q_poly - 1 := minpoly.dvd F (x : K) hXQ_eval
        obtain ⟨h, hh⟩ := hdvd
        -- Analyze degree and leading coefficient of Q_poly using anisotropy
        let r : ℕ := Finset.univ.sup (fun i : Fin p.1 => (f i).natDegree)
        have hr_lt : r < n := by
          rw [Finset.sup_lt_iff hn_pos]
          intro i _
          exact hf_deg i
        have hf_le_r : ∀ i : Fin p.1, (f i).natDegree ≤ r := fun i =>
          Finset.le_sup (f := fun i : Fin p.1 => (f i).natDegree) (Finset.mem_univ i)
        have hQ_coeff_gt : ∀ k : ℕ, 2 * r < k → Q_poly.coeff k = 0 := fun k hk => by
          change Polynomial.lcoeff F k Q_poly = 0
          simp only [Q_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hdeg2 : ((f i) ^ 2).natDegree ≤ 2 * r := by
            calc ((f i) ^ 2).natDegree ≤ 2 * (f i).natDegree := Polynomial.natDegree_pow_le
              _ ≤ 2 * r := Nat.mul_le_mul_left 2 (hf_le_r i)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg2 hk), mul_zero]
        let v_lead : Fin p.1 → F := fun i => (f i).coeff r
        have hQ_coeff_2r : Q_poly.coeff (2 * r) = presentedForm p v_lead := by
          change Polynomial.lcoeff F (2 * r) Q_poly = presentedForm p v_lead
          simp only [Q_poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
            presentedForm_apply, v_lead]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [coeff_sq_two_mul_of_natDegree_le (hf_le_r i), sq]
        have hf_exists_ne : ∃ i : Fin p.1, f i ≠ 0 := by
          by_contra hall
          push Not at hall
          have hQ0 : Q_poly = 0 := by
            simp [Q_poly, hall]
          rw [hQ0, map_zero] at hQ_eval
          exact x⁻¹.ne_zero hQ_eval.symm
        have hv_lead_ne : v_lead ≠ 0 := by
          intro hv0
          obtain ⟨i0, hi0⟩ := hf_exists_ne
          by_cases hr0 : r = 0
          · have hdeg0 : (f i0).natDegree = 0 := Nat.eq_zero_of_le_zero (hr0 ▸ hf_le_r i0)
            have hlc : (f i0).coeff r = (f i0).leadingCoeff := by
              rw [hr0, Polynomial.leadingCoeff, hdeg0]
            have : (f i0).coeff r = 0 := congrFun hv0 i0
            rw [hlc] at this
            exact hi0 (Polynomial.leadingCoeff_eq_zero.mp this)
          · have huniv : (Finset.univ : Finset (Fin p.1)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
            obtain ⟨i1, _, hi1⟩ :=
              Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin p.1)) huniv
                (fun i : Fin p.1 => (f i).natDegree)
            have hdeg1 : (f i1).natDegree = r := hi1.symm
            have hfi1_ne : f i1 ≠ 0 := by
              intro h0
              rw [h0, natDegree_zero] at hdeg1
              exact hr0 hdeg1.symm
            have hlc : (f i1).coeff r = (f i1).leadingCoeff := by
              rw [Polynomial.leadingCoeff, hdeg1]
            have : (f i1).coeff r = 0 := congrFun hv0 i1
            rw [hlc] at this
            exact hfi1_ne (Polynomial.leadingCoeff_eq_zero.mp this)
        let c : F := presentedForm p v_lead
        have hc_ne : c ≠ 0 := fun h0 => hv_lead_ne (hp v_lead h0)
        let cU : Fˣ := Units.mk0 c hc_ne
        have hcU_mem : cU ∈ (presentedForm p).unitValueSet := by
          rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
          exact ⟨v_lead, rfl⟩
        have hQ_ne : Q_poly ≠ 0 := by
          intro h0
          rw [h0, Polynomial.coeff_zero] at hQ_coeff_2r
          exact hc_ne hQ_coeff_2r.symm
        have hQ_deg : Q_poly.natDegree = 2 * r := by
          refine le_antisymm ?_ ?_
          · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => hQ_coeff_gt k hk
          · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff_2r]; exact hc_ne)
        have hQ_lc : Q_poly.leadingCoeff = c := by
          rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff_2r]
        have hXQ_ne : X * Q_poly ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ_ne
        have hXQ_deg : (X * Q_poly).natDegree = 2 * r + 1 := by
          rw [Polynomial.natDegree_X_mul hQ_ne, hQ_deg]
        have hXQ_lc : (X * Q_poly).leadingCoeff = c := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul, hQ_lc]
        have hXQ1_deg : (X * Q_poly - 1).natDegree = 2 * r + 1 := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact hXQ_deg
          · rw [Polynomial.natDegree_one, hXQ_deg]; omega
        have hXQ1_lc : (X * Q_poly - 1).leadingCoeff = c := by
          rw [Polynomial.leadingCoeff_sub_of_degree_lt]
          · exact hXQ_lc
          · rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hXQ_ne, hXQ_deg]
            exact_mod_cast Nat.succ_pos (2 * r)
        have hXQ1_ne : X * Q_poly - 1 ≠ 0 := by
          intro h0
          rw [h0, Polynomial.leadingCoeff_zero] at hXQ1_lc
          exact hc_ne hXQ1_lc.symm
        have hh_ne : h ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hh
          exact hXQ1_ne hh
        have hh_lc : h.leadingCoeff = c := by
          have h1 := congrArg Polynomial.leadingCoeff hh
          rw [Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff, one_mul, hXQ1_lc] at h1
          exact h1.symm
        let n₀ : ℕ := h.natDegree
        have hn₀_add : n + n₀ = 2 * r + 1 := by
          have h1 := congrArg Polynomial.natDegree hh
          rw [Polynomial.natDegree_mul hp_ne hh_ne, hp_deg, hXQ1_deg] at h1
          exact h1.symm
        have hn₀_lt : n₀ < n := by omega
        have heval0 : p_min.eval 0 * h.eval 0 = -1 := by
          have h1 := congrArg (Polynomial.eval 0) hh
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
            Polynomial.eval_one, zero_sub] at h1
          exact h1.symm
        have hh_eval0_ne : h.eval 0 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heval0
          exact one_ne_zero (neg_eq_zero.mp heval0.symm)
        -- Inner strong induction on degree of divisors g of X * Q_poly - 1 with deg(g) < n
        have hdiv : ∀ (d : ℕ), d < n → ∀ (g : F[X]), g ≠ 0 → g.natDegree = d →
            g ∣ X * Q_poly - 1 →
            ∀ (hu : (-1 : F) ^ d * g.eval 0 * g.leadingCoeff⁻¹ ≠ 0),
              Units.mk0 ((-1 : F) ^ d * g.eval 0 * g.leadingCoeff⁻¹) hu ∈
                unitValueSetPow (presentedForm p) d := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro hd_lt g hg_ne hg_deg hg_dvd hu
            by_cases hd0 : d = 0
            · subst hd0
              have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
              have hval : (-1 : F) ^ 0 * g.eval 0 * g.leadingCoeff⁻¹ = 1 := by
                rw [pow_zero, one_mul, ← Polynomial.coeff_zero_eq_eval_zero,
                  Polynomial.leadingCoeff, hg_deg, mul_inv_cancel₀]
                intro h0
                rw [h0, map_zero] at hgC
                exact hg_ne hgC
              have hu1 : Units.mk0 _ hu = (1 : Fˣ) := by
                ext; exact hval
              rw [hu1, unitValueSetPow_zero]
              exact Set.mem_singleton 1
            · have hd_pos : 0 < g.natDegree := by omega
              obtain ⟨q0, hq0_irr, hq0_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hd_pos
              have hq0_ne : q0 ≠ 0 := hq0_irr.ne_zero
              let q_irr : F[X] := C q0.leadingCoeff⁻¹ * q0
              have hq_monic : q_irr.Monic := by
                rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
                  inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0_ne)]
              have hq_irr : Irreducible q_irr := by
                have hunit : IsUnit (C q0.leadingCoeff⁻¹ : F[X]) :=
                  Polynomial.isUnit_C.mpr
                    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0_ne)).isUnit
                have hassoc : Associated q0 q_irr :=
                  ⟨hunit.unit, by rw [hunit.unit_spec, mul_comm]⟩
                exact hassoc.irreducible hq0_irr
              have hq_ne : q_irr ≠ 0 := hq_monic.ne_zero
              have hq_dvd_g : q_irr ∣ g := by
                rcases hq0_dvd with ⟨t, rfl⟩
                refine ⟨C q0.leadingCoeff * t, ?_⟩
                simp only [q_irr]
                rw [← mul_assoc, mul_comm (C q0.leadingCoeff⁻¹ * q0), ← mul_assoc,
                  ← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0_ne),
                  map_one, one_mul, mul_comm]
              rcases hq_dvd_g with ⟨g', hg_eq⟩
              have hg'_ne : g' ≠ 0 := by
                intro h0
                rw [h0, mul_zero] at hg_eq
                exact hg_ne hg_eq
              have hq_deg_pos : 0 < q_irr.natDegree := hq_irr.natDegree_pos
              have hdeg_add : q_irr.natDegree + g'.natDegree = d := by
                rw [← hg_deg, hg_eq, Polynomial.natDegree_mul hq_ne hg'_ne]
              have hd1_lt : q_irr.natDegree < n := by omega
              have hg'_deg_lt : g'.natDegree < d := by omega
              have hg'_deg_lt_n : g'.natDegree < n := by omega
              have hq_dvd_XQ1 : q_irr ∣ X * Q_poly - 1 :=
                dvd_trans ⟨g', hg_eq⟩ hg_dvd
              have hg'_dvd_XQ1 : g' ∣ X * Q_poly - 1 :=
                dvd_trans ⟨q_irr, by rw [hg_eq, mul_comm]⟩ hg_dvd
              -- Construct L = AdjoinRoot q_irr (in universe u!)
              let : Fact (Irreducible q_irr) := ⟨hq_irr⟩
              let L : Type u := AdjoinRoot q_irr
              let pbL : PowerBasis F L := AdjoinRoot.powerBasis' hq_monic
              let y : L := AdjoinRoot.root q_irr
              have hpbL_gen : pbL.gen = y := AdjoinRoot.powerBasis'_gen hq_monic
              have hpbL_dim : pbL.dim = q_irr.natDegree := AdjoinRoot.powerBasis'_dim hq_monic
              have hL_finrank : Module.finrank F L = q_irr.natDegree := by
                rw [pbL.finrank, hpbL_dim]
              have hy_root : aeval y q_irr = 0 := by
                rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
              have hmin_y : minpoly F y = q_irr :=
                (minpoly.eq_of_irreducible_of_monic hq_irr hy_root hq_monic).symm
              have hy_XQ1 : aeval y (X * Q_poly - 1) = 0 := by
                rcases hq_dvd_XQ1 with ⟨t, ht⟩
                rw [ht, map_mul, hy_root, zero_mul]
              have hy_mul : y * aeval y Q_poly = 1 := by
                simp only [map_sub, map_mul, aeval_X, map_one, sub_eq_zero] at hy_XQ1
                exact hy_XQ1
              have hy_ne : y ≠ 0 := by
                intro h0
                rw [h0, zero_mul] at hy_mul
                exact zero_ne_one hy_mul
              let yU : Lˣ := Units.mk0 y hy_ne
              have hy_inv_eq : ((yU⁻¹ : Lˣ) : L) = aeval y Q_poly := by
                have : y * ((yU⁻¹ : Lˣ) : L) = y * aeval y Q_poly := by
                  rw [Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ hy_ne, hy_mul]
                exact mul_left_cancel₀ hy_ne this
              have hy_inv_mem : yU⁻¹ ∈ ((presentedForm p).baseChange L).unitValueSet := by
                rw [mem_unitValueSet_baseChange_presentedForm_iff]
                refine ⟨fun i => aeval y (f i), ?_⟩
                rw [hy_inv_eq]
                simp [Q_poly]
              have hy_mem : yU ∈ ((presentedForm p).baseChange L).unitValueSet :=
                inv_mem_unitValueSet hy_inv_mem
              have : FiniteDimensional F L := pbL.finite
              have hnorm_y_mem :
                  fieldNormUnit F L yU ∈ unitValueSetPow (presentedForm p) q_irr.natDegree :=
                ih q_irr.natDegree hd1_lt L hL_finrank yU hy_mem
              have hnorm_y_val :
                  ((fieldNormUnit F L yU : Fˣ) : F) =
                    (-1 : F) ^ q_irr.natDegree * q_irr.eval 0 := by
                rw [coe_fieldNormUnit]
                have h1 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pbL
                rw [hpbL_gen, hpbL_dim, hmin_y, Polynomial.coeff_zero_eq_eval_zero] at h1
                exact h1
              -- Apply inner IH to g'
              have hg'_eval0_ne : g'.eval 0 ≠ 0 := by
                rcases hg'_dvd_XQ1 with ⟨t, ht⟩
                have h1 := congrArg (Polynomial.eval 0) ht
                simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, zero_mul,
                  Polynomial.eval_one, zero_sub] at h1
                intro h0
                rw [h0, zero_mul] at h1
                exact one_ne_zero (neg_eq_zero.mp h1)
              have hu' : (-1 : F) ^ g'.natDegree * g'.eval 0 * g'.leadingCoeff⁻¹ ≠ 0 := by
                refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hg'_eval0_ne)
                  (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg'_ne))
              have hg'_mem := ihd g'.natDegree hg'_deg_lt hg'_deg_lt_n g' hg'_ne rfl hg'_dvd_XQ1 hu'
              have hprod := mul_mem_unitValueSetPow hnorm_y_mem hg'_mem
              rw [hdeg_add] at hprod
              have hmul_eq :
                  fieldNormUnit F L yU * Units.mk0 _ hu' = Units.mk0 _ hu := by
                ext
                simp only [Units.val_mul, hnorm_y_val, Units.val_mk0]
                have hlc_eq : g.leadingCoeff = g'.leadingCoeff := by
                  rw [hg_eq, Polynomial.leadingCoeff_mul, hq_monic.leadingCoeff, one_mul]
                have hev_eq : g.eval 0 = q_irr.eval 0 * g'.eval 0 := by
                  rw [hg_eq, Polynomial.eval_mul]
                rw [hlc_eq, hev_eq, ← hdeg_add, pow_add]
                ring
              rwa [hmul_eq] at hprod
        -- Apply inner induction to g = h
        have hu_h : (-1 : F) ^ n₀ * h.eval 0 * h.leadingCoeff⁻¹ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hh_eval0_ne)
            (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh_ne))
        have hh_mem : Units.mk0 ((-1 : F) ^ n₀ * h.eval 0 * h.leadingCoeff⁻¹) hu_h ∈
            unitValueSetPow (presentedForm p) n₀ :=
          hdiv n₀ hn₀_lt h hh_ne rfl ⟨p_min, by rw [hh, mul_comm]⟩ hu_h
        have hcU_mem1 : cU ∈ unitValueSetPow (presentedForm p) 1 := by
          rwa [unitValueSetPow_one]
        have hmul_c := mul_mem_unitValueSetPow hh_mem hcU_mem1
        have hu_hc : (-1 : F) ^ n₀ * h.eval 0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) hh_eval0_ne
        have hmul_c_eq : Units.mk0 _ hu_h * cU = Units.mk0 ((-1 : F) ^ n₀ * h.eval 0) hu_hc := by
          ext
          simp only [Units.val_mul, Units.val_mk0, hh_lc, cU]
          rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
        rw [hmul_c_eq] at hmul_c
        -- Pad from n₀ + 1 to n (same parity, n₀ + 1 ≤ n)
        have hpad : n₀ + 1 + 2 * (n - 1 - r) = n := by omega
        have hmem_n : Units.mk0 ((-1 : F) ^ n₀ * h.eval 0) hu_hc ∈
            unitValueSetPow (presentedForm p) n := by
          rw [← hpad]
          exact mem_unitValueSetPow_add_two_mul hne hmul_c (n - 1 - r)
        have hmem_inv := inv_mem_unitValueSetPow hmem_n
        have hfinal : (Units.mk0 ((-1 : F) ^ n₀ * h.eval 0) hu_hc)⁻¹ = fieldNormUnit F K x := by
          ext
          rw [Units.val_inv_eq_inv_val, Units.val_mk0, coe_fieldNormUnit, hnorm_x]
          have hsign : (-1 : F) ^ n₀ = (-1 : F) ^ (n + 1) :=
            pow_neg_one_eq_of_even_add ⟨r + 1, by omega⟩
          have hp0 : p_min.eval 0 = -(h.eval 0)⁻¹ := by
            apply mul_right_cancel₀ hh_eval0_ne
            rw [heval0, neg_mul, inv_mul_cancel₀ hh_eval0_ne]
          rw [hsign, hp0, mul_inv, pow_succ, mul_inv, ← inv_pow, inv_neg, inv_one]
          ring
        rwa [hfinal] at hmem_inv

private structure FinVecCopy (F : Type u) (n : ℕ) : Type u where
  val : Fin n → F

/-- **Theorem 3.4 (Knebusch's norm principle)** (,
`sn-article.tex:402-454`):
Let $K/F$ be a finite field extension of degree $n$ with $\mathrm{char}\,F \ne 2$, and let $q$ be a
regular quadratic form over $F$. For any $x \in K^\times$, if $x \in D(q_K)$, then
$N_{K/F}(x) \in D^n(q)$. -/
theorem knebusch_norm_principle {F : Type u} {K : Type v} {V : Type w}
    [Field F] [Invertible (2 : F)]
    [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) (x : Kˣ)
    (hx : x ∈ (q.baseChange K).unitValueSet) :
    fieldNormUnit F K x ∈ unitValueSetPow q (Module.finrank F K) := by
  by_cases haniso : q.Anisotropic
  · obtain ⟨p, hp_eq⟩ := exists_presentedForm_equivalent q hq
    have hp_aniso : (presentedForm p).Anisotropic := by
      rcases hp_eq with ⟨e⟩
      intro v hv
      have h0 : e.symm v = 0 := haniso (e.symm v) (by simpa [e.symm.map_app] using hv)
      simpa using congrArg e h0
    rw [unitValueSetPow_eq_of_equivalent hp_eq]
    have hx_p : x ∈ ((presentedForm p).baseChange K).unitValueSet := by
      rwa [← (hp_eq.baseChange K).unitValueSet_eq]
    -- Transfer K : Type v to K' : Type u using a finite F-basis of K
    let b := Module.finBasis F K
    let K' : Type u := FinVecCopy F (Module.finrank F K)
    let e : K' ≃ K :=
      { toFun := fun z => b.equivFun.symm z.val
        invFun := fun y => ⟨b.equivFun y⟩
        left_inv := fun ⟨z⟩ => congrArg FinVecCopy.mk (b.equivFun.apply_symm_apply z)
        right_inv := fun y => by simp }
    let : Field K' := e.field
    let eRing : K' ≃+* K :=
      { toEquiv := e
        map_mul' := fun x y => e.apply_symm_apply _
        map_add' := fun x y => e.apply_symm_apply _ }
    let : Algebra F K' := RingHom.toAlgebra (eRing.symm.toRingHom.comp (algebraMap F K))
    let eAlg : K ≃ₐ[F] K' :=
      { toRingEquiv := eRing.symm
        commutes' := fun _ => rfl }
    have : FiniteDimensional F K' := eAlg.toLinearEquiv.finiteDimensional
    have hfinrank : Module.finrank F K' = Module.finrank F K :=
      eAlg.toLinearEquiv.finrank_eq.symm
    let x' : K'ˣ := Units.map eAlg.toMonoidHom x
    have hx'_mem : x' ∈ ((presentedForm p).baseChange K').unitValueSet := by
      rw [mem_unitValueSet_baseChange_presentedForm_iff] at hx_p ⊢
      rcases hx_p with ⟨v, hv⟩
      refine ⟨fun i => eAlg (v i), ?_⟩
      have hmap := congrArg eAlg hv
      simp only [map_sum, map_mul, map_pow, AlgEquiv.commutes] at hmap
      simpa [x'] using hmap
    have hres :=
      knebusch_norm_principle_presentedForm_same_univ p hp_aniso
        (Module.finrank F K) K' hfinrank x' hx'_mem
    have hnorm_eq : fieldNormUnit F K' x' = fieldNormUnit F K x := by
      ext
      simp only [coe_fieldNormUnit, x', Units.coe_map]
      exact Algebra.norm_eq_of_algEquiv eAlg (x : K)
    rwa [hnorm_eq] at hres
  · have hpos : 1 ≤ Module.finrank F K := Module.finrank_pos
    rw [unitValueSetPow_eq_univ_of_not_anisotropic hq haniso hpos]
    exact Set.mem_univ _

/-! ### Remark 3.5: Even Clifford group $\Gamma^+(V, q)$, spinor norm $\mathrm{Sn}$, and
$\mathrm{Spin}(V, q)$ -/

/-- The even Clifford group $\Gamma^+(V, q)$ as the even subgroup of the Lipschitz group
`lipschitzGroup q` (`sn-article.tex:457-458`). -/
def evenCliffordGroup {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) :
    Subgroup (lipschitzGroup q) where
  carrier := { g | ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ CliffordAlgebra.evenOdd q 0 }
  one_mem' := by
    change (1 : CliffordAlgebra q) ∈ CliffordAlgebra.evenOdd q 0
    exact (CliffordAlgebra.involute_eq_self_iff (Q := q)).mp (map_one _)
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb
    change (((a : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
      ((b : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)) ∈ CliffordAlgebra.evenOdd q 0
    rw [← CliffordAlgebra.involute_eq_self_iff] at ha hb ⊢
    rw [map_mul, ha, hb]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha
    change (((a⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)) ∈ CliffordAlgebra.evenOdd q 0
    rw [← CliffordAlgebra.involute_eq_self_iff] at ha ⊢
    let u : (CliffordAlgebra q)ˣ := (a : (CliffordAlgebra q)ˣ)
    have h1 : CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
        (u : CliffordAlgebra q) = 1 := by
      calc
        CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
            (u : CliffordAlgebra q)
            = CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
                CliffordAlgebra.involute (u : CliffordAlgebra q) := by rw [ha]
        _ = CliffordAlgebra.involute
              (((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) * (u : CliffordAlgebra q)) := by
            rw [← map_mul]
        _ = 1 := by simp
    calc
      CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)
          = CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
              ((u : CliffordAlgebra q) * ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)) := by
            simp
      _ = (CliffordAlgebra.involute ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
            (u : CliffordAlgebra q)) * ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by
            rw [mul_assoc]
      _ = ((u⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by rw [h1, one_mul]

lemma evenCliffordGroup_def {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) :
    (evenCliffordGroup q : Set (lipschitzGroup q)) =
      { g : lipschitzGroup q |
          ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ CliffordAlgebra.evenOdd q 0 } := by
  rfl

@[simp]
lemma mem_evenCliffordGroup_iff {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V)
    (g : lipschitzGroup q) :
    g ∈ evenCliffordGroup q ↔
      ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ CliffordAlgebra.evenOdd q 0 := by
  rfl

/-- The spinor norm homomorphism $\mathrm{Sn} : \Gamma^+(V, q) \to F^\times$ obtained by
restricting `CliffordAlgebra.cliffordNorm q` to `evenCliffordGroup q` (`sn-article.tex:458`). -/
noncomputable def evenCliffordSpinorNorm {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) :
    evenCliffordGroup q →* Fˣ :=
  (CliffordAlgebra.cliffordNorm q).comp (evenCliffordGroup q).subtype

lemma evenCliffordSpinorNorm_def {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) :
    evenCliffordSpinorNorm q =
      (CliffordAlgebra.cliffordNorm q).comp (evenCliffordGroup q).subtype := by
  rfl

@[simp]
theorem evenCliffordSpinorNorm_apply {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) (g : evenCliffordGroup q) :
    evenCliffordSpinorNorm q g = CliffordAlgebra.cliffordNorm q g.1 := by
  rfl

/-- **Remark 3.5** (`sn-article.tex:458`): the kernel of the spinor norm homomorphism
$\mathrm{Sn} : \Gamma^+(V, q) \to F^\times$ is canonically isomorphic to $\mathrm{Spin}(V, q)$. -/
noncomputable def ker_evenCliffordSpinorNorm_equiv_spinGroup {F V : Type*} [Field F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] (q : QuadraticForm F V) :
    (evenCliffordSpinorNorm q).ker ≃* spinGroup q where
  toFun g :=
    ⟨((g.1.1 : (CliffordAlgebra q)ˣ) : CliffordAlgebra q),
      (CliffordAlgebra.mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one g.1.1).mpr
        ⟨g.1.2, g.2⟩⟩
  invFun s :=
    ⟨⟨CliffordAlgebra.pinToLipschitz q (CliffordAlgebra.spinToPin q s), by
        rw [mem_evenCliffordGroup_iff]
        have hmem :
            ((CliffordAlgebra.pinToLipschitz q (CliffordAlgebra.spinToPin q s) :
              (CliffordAlgebra q)ˣ) : CliffordAlgebra q) ∈ spinGroup q := by
          rw [CliffordAlgebra.coe_pinToLipschitz_apply, CliffordAlgebra.coe_spinToPin_apply]
          exact s.2
        exact ((CliffordAlgebra.mem_spinGroup_iff_mem_even_and_cliffordNorm_eq_one _).mp hmem).1⟩,
      CliffordAlgebra.cliffordNorm_pinToLipschitz_spinToPin s⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    simp [CliffordAlgebra.coe_pinToLipschitz_apply, CliffordAlgebra.coe_spinToPin_apply]
  right_inv s := by
    apply Subtype.ext
    simp [CliffordAlgebra.coe_pinToLipschitz_apply, CliffordAlgebra.coe_spinToPin_apply]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    rfl

@[simp]
theorem coe_ker_evenCliffordSpinorNorm_equiv_spinGroup_apply {F V : Type*} [Field F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] (q : QuadraticForm F V)
    (g : (evenCliffordSpinorNorm q).ker) :
    (ker_evenCliffordSpinorNorm_equiv_spinGroup q g : CliffordAlgebra q) =
      ((g.1.1 : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by
  rfl

private theorem cliffordNorm_prod_of_list {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) (l : List V)
    (hl : ∀ v ∈ l, IsUnit (q v)) (g : lipschitzGroup q)
    (hg : ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) = (l.map (CliffordAlgebra.ι q)).prod) :
    ((CliffordAlgebra.cliffordNorm q g : Fˣ) : F) = (l.map q).prod := by
  induction l generalizing g with
  | nil =>
    have hg1 : g = 1 := by
      apply Subtype.ext
      apply Units.ext
      simpa using hg
    simp [hg1]
  | cons v l ih =>
    have hv : IsUnit (q v) := hl v (by simp)
    have hqv : q v ≠ 0 := hv.ne_zero
    let : Invertible (q v) := invertibleOfNonzero hqv
    let u_v : lipschitzGroup q :=
      ⟨CliffordAlgebra.unitι q v, CliffordAlgebra.unitι_mem_lipschitzGroup v⟩
    let g' : lipschitzGroup q := u_v⁻¹ * g
    have hg' :
        ((g' : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) = (l.map (CliffordAlgebra.ι q)).prod := by
      have hmul : ((u_v : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
          ((g' : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) =
          ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) := by
        change (((u_v * g' : lipschitzGroup q) : (CliffordAlgebra q)ˣ) :
          CliffordAlgebra q) = _
        simp [g']
      have hu_coe : ((u_v : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) = CliffordAlgebra.ι q v :=
        CliffordAlgebra.coe_unitι v
      have hmul2 : ((u_v : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
            ((g' : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) =
          ((u_v : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) *
            (l.map (CliffordAlgebra.ι q)).prod := by
        rw [hmul, hg, List.map_cons, List.prod_cons, hu_coe]
      have hmul3 := congrArg (fun z =>
        (((u_v : (CliffordAlgebra q)ˣ)⁻¹ : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) * z) hmul2
      simpa [← mul_assoc] using hmul3
    have hih := ih (fun w hw => hl w (by simp [hw])) g' hg'
    have hg_eq : g = u_v * g' := by simp [g']
    rw [hg_eq, map_mul, Units.val_mul, CliffordAlgebra.cliffordNorm_unitι,
      val_unitOfInvertible, hih]
    simp

/-- **Remark 3.5 (exact image characterization)** (`sn-article.tex:458`):
The image of the spinor norm $\mathrm{Sn}_F : \Gamma^+(V, q) \to F^\times$ consists precisely of
the **even-length** products of nonzero values of $q$, i.e. $\bigcup_{k \ge 0} D^{2k}(q)$. -/
theorem range_evenCliffordSpinorNorm {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (q : QuadraticForm F V) (x : Fˣ) :
    x ∈ (evenCliffordSpinorNorm q).range ↔ ∃ k : ℕ, x ∈ unitValueSetPow q (2 * k) := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨l, hl, hg⟩ :=
      (CliffordAlgebra.mem_lipschitzGroup_iff_exists_list (Q := q)).mp g.1.2
    have heven_len : Even l.length := by
      rcases Nat.even_or_odd l.length with h | hodd
      · exact h
      · exfalso
        have hmem0 : (l.map (CliffordAlgebra.ι q)).prod ∈ CliffordAlgebra.evenOdd q 0 := by
          rw [← hg]
          exact g.2
        have hmem1 : (l.map (CliffordAlgebra.ι q)).prod ∈ CliffordAlgebra.evenOdd q 1 :=
          CliffordAlgebra.prod_map_ι_mem_evenOdd_one_of_odd_length hodd
        have h0 := (CliffordAlgebra.involute_eq_self_iff (Q := q)).mpr hmem0
        have h1 := (CliffordAlgebra.involute_eq_neg_iff (Q := q)).mpr hmem1
        have hneg : (l.map (CliffordAlgebra.ι q)).prod = -(l.map (CliffordAlgebra.ι q)).prod :=
          h0.symm.trans h1
        have h2 : (2 : F) • (l.map (CliffordAlgebra.ι q)).prod = 0 := by
          calc
            (2 : F) • (l.map (CliffordAlgebra.ι q)).prod
                = (l.map (CliffordAlgebra.ι q)).prod + (l.map (CliffordAlgebra.ι q)).prod :=
                  two_smul F _
            _ = (l.map (CliffordAlgebra.ι q)).prod + -(l.map (CliffordAlgebra.ι q)).prod := by
                  nth_rw 2 [hneg]
            _ = 0 := add_neg_cancel _
        have hzero : (l.map (CliffordAlgebra.ι q)).prod = 0 := by
          have := congrArg (fun z : CliffordAlgebra q => (⅟(2 : F)) • z) h2
          simpa [smul_smul] using this
        rw [← hg] at hzero
        have : Nontrivial (CliffordAlgebra q) :=
          (CliffordAlgebra.algebraMap_injective q).nontrivial
        exact (g.1 : (CliffordAlgebra q)ˣ).ne_zero hzero
    rcases heven_len with ⟨k, hk⟩
    have hlen : l.length = 2 * k := by omega
    refine ⟨k, ?_⟩
    rw [mem_unitValueSetPow_iff]
    let f : Fin (2 * k) → Fˣ := fun i =>
      Units.mk0 (q (l[i.1]'(by omega))) (hl _ (List.getElem_mem _)).ne_zero
    refine ⟨f, fun i => ?_, ?_⟩
    · rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
      exact ⟨l[i.1]'(by omega), rfl⟩
    · ext
      rw [evenCliffordSpinorNorm_apply, cliffordNorm_prod_of_list q l hl g.1 hg]
      have hprod_coe : ((∏ i : Fin (2 * k), f i : Fˣ) : F) = ∏ i : Fin (2 * k), (f i : F) := by
        simp
      rw [hprod_coe]
      have hlist : (l.map q).prod = ∏ i : Fin l.length, q l[i.1] := by
        rw [← Fin.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (by simp)
      rw [hlist]
      let eFin : Fin (2 * k) ≃ Fin l.length := finCongr hlen.symm
      rw [← Equiv.prod_comp eFin]
      refine Finset.prod_congr rfl fun i _ => rfl
  · rintro ⟨k, hx⟩
    rcases (mem_unitValueSetPow_iff q (2 * k) x).mp hx with ⟨f, hf, rfl⟩
    have hv_exists : ∀ i : Fin (2 * k), ∃ v : V, q v = (f i : F) := fun i =>
      (QuadraticMap.represents_iff q (f i : F)).mp ((QuadraticMap.mem_unitValueSet).mp (hf i))
    choose v hv using hv_exists
    let u : Fin (2 * k) → lipschitzGroup q := fun i =>
      let : Invertible (q (v i)) := invertibleOfNonzero (by rw [hv i]; exact (f i).ne_zero)
      ⟨CliffordAlgebra.unitι q (v i), CliffordAlgebra.unitι_mem_lipschitzGroup (v i)⟩
    let g : lipschitzGroup q := (List.ofFn u).prod
    have hg_coe :
        ((g : (CliffordAlgebra q)ˣ) : CliffordAlgebra q) =
          ((List.ofFn v).map (CliffordAlgebra.ι q)).prod := by
      let toAlg : lipschitzGroup q → CliffordAlgebra q :=
        fun a => ((a : (CliffordAlgebra q)ˣ) : CliffordAlgebra q)
      have hhom : ∀ l : List (lipschitzGroup q),
          toAlg l.prod = (List.map toAlg l).prod := fun l => by
        induction l with
        | nil =>
          rw [List.prod_nil, List.map_nil, List.prod_nil]
          rfl
        | cons a l ih =>
          rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
          rfl
      change toAlg (List.ofFn u).prod = ((List.ofFn v).map (CliffordAlgebra.ι q)).prod
      rw [hhom, List.map_ofFn, List.map_ofFn]
      congr 1
      congr 1
      ext i
      simp only [Function.comp_apply, toAlg, u]
      let : Invertible (q (v i)) := invertibleOfNonzero (by rw [hv i]; exact (f i).ne_zero)
      exact CliffordAlgebra.coe_unitι (v i)
    have hg_even : g ∈ evenCliffordGroup q := by
      rw [mem_evenCliffordGroup_iff, hg_coe]
      apply CliffordAlgebra.prod_map_ι_mem_evenOdd_zero_of_even_length
      simp [List.length_ofFn]
    refine ⟨⟨g, hg_even⟩, ?_⟩
    ext
    rw [evenCliffordSpinorNorm_apply]
    have hnorm : ((CliffordAlgebra.cliffordNorm q g : Fˣ) : F) = ((List.ofFn v).map q).prod :=
      cliffordNorm_prod_of_list q (List.ofFn v)
        (fun w hw => by
          rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
          rw [hv i]
          exact (f i).isUnit)
        g hg_coe
    rw [hnorm, List.map_ofFn]
    have hfn : (q ∘ v) = fun i => (f i : F) := funext hv
    rw [hfn, Fin.prod_ofFn]
    simp

/-- The negative-definite rank-1 real quadratic form $\langle -1 \rangle_\mathbb{R}$ used to
witness that odd-length products of values need not lie in $\mathrm{im}(\mathrm{Sn}_\mathbb{R})$
(`sn-article.tex:458`). -/
def negSqReal : QuadraticForm ℝ ℝ :=
  (-1 : ℝ) • QuadraticMap.sq

lemma negSqReal_def : negSqReal = (-1 : ℝ) • QuadraticMap.sq := by
  rfl

@[simp]
theorem negSqReal_apply (x : ℝ) : negSqReal x = -(x ^ 2) := by
  rw [negSqReal_def]
  simp [sq]

/-- The real rank-1 form $\langle -1 \rangle_\mathbb{R}$ is regular (nondegenerate). -/
theorem nondegenerate_negSqReal : negSqReal.Nondegenerate := by
  rw [negSqReal_def]
  exact QuadraticMap.nondegenerate_smul_sq (by norm_num)

/-- $-1$ is represented by $\langle -1 \rangle_\mathbb{R}$ (a length-1 product of nonzero
values). -/
theorem neg_one_mem_unitValueSet_negSqReal : (-1 : ℝˣ) ∈ negSqReal.unitValueSet := by
  rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
  exact ⟨1, by norm_num⟩

/-- **Counterexample to the literal phrasing of Remark 3.5** (`sn-article.tex:458`):
for $q = \langle -1 \rangle_\mathbb{R}$, $-1 \in D(q)$ is a product of nonzero values of $q$ (of
length $1$), yet $-1 \notin \mathrm{im}(\mathrm{Sn}_\mathbb{R})$ since every even-length product
of negative real numbers is positive. -/
theorem neg_one_not_mem_range_evenCliffordSpinorNorm_negSq :
    (-1 : ℝˣ) ∉ (evenCliffordSpinorNorm negSqReal).range := by
  rw [range_evenCliffordSpinorNorm]
  rintro ⟨k, hk⟩
  have hneg : ∀ a : ℝˣ, a ∈ negSqReal.unitValueSet → (a : ℝ) < 0 := by
    intro a ha
    rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff] at ha
    rcases ha with ⟨x, hx⟩
    rw [negSqReal_apply] at hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num), neg_zero] at hx
      exact a.ne_zero hx.symm
    have hpos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    linarith
  have hpos_even :
      ∀ m : ℕ, ∀ y : ℝˣ, y ∈ unitValueSetPow negSqReal (2 * m) → (0 : ℝ) < (y : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [mul_zero, unitValueSetPow_zero, Set.mem_singleton_iff] at hy
      rw [hy]
      norm_num
    | succ m ih =>
      intro y hy
      rcases (mem_unitValueSetPow_iff _ _ _).mp hy with ⟨f, hf, rfl⟩
      have hlen : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      let f' : Fin (2 * m + 1 + 1) → ℝˣ := fun i => f (finCongr hlen.symm i)
      have hprod_eq : ∏ i : Fin (2 * (m + 1)), f i = ∏ i : Fin (2 * m + 1 + 1), f' i := by
        rw [← Equiv.prod_comp (finCongr hlen.symm)]
      rw [hprod_eq, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have h1 : (0 : ℝ) < ((∏ i : Fin (2 * m), f' i.castSucc.castSucc : ℝˣ) : ℝ) := by
        apply ih
        rw [mem_unitValueSetPow_iff]
        exact ⟨fun i => f' i.castSucc.castSucc, fun i => hf _, rfl⟩
      have h2 : (f' (Fin.last (2 * m)).castSucc : ℝ) < 0 := hneg _ (hf _)
      have h3 : (f' (Fin.last (2 * m + 1)) : ℝ) < 0 := hneg _ (hf _)
      simp only [Units.val_mul]
      have h23 : 0 < (f' (Fin.last (2 * m)).castSucc : ℝ) * (f' (Fin.last (2 * m + 1)) : ℝ) :=
        mul_pos_of_neg_of_neg h2 h3
      have := mul_pos h1 h23
      linarith
  have hlt := hpos_even k (-1 : ℝˣ) hk
  norm_num at hlt

/-- **Remark 3.5 (norm principle for the spinor norm)** (`sn-article.tex:458-459`):
For any regular quadratic space $(V, q)$ over $F$ ($\mathrm{char}\,F \ne 2$) and any finite
extension $K/F$, the norm principle holds for $\mathrm{Sn} : \Gamma^+(V, q) \to F^\times$:
$N_{K/F}(\mathrm{Sn}_K(\Gamma^+(V_K, q_K))) \subseteq \mathrm{Sn}_F(\Gamma^+(V, q))$. -/
theorem normPrincipleHolds_evenCliffordSpinorNorm {F : Type u} {K : Type v} {V : Type w}
    [Field F] [Invertible (2 : F)] [Field K] [Invertible (2 : K)]
    [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : QuadraticForm F V) (hq : q.Nondegenerate) :
    NormPrincipleHolds (evenCliffordSpinorNorm q)
      (evenCliffordSpinorNorm (q.baseChange K)) (fieldNormUnit F K) := by
  rw [normPrincipleHolds_iff]
  intro g
  change fieldNormUnit F K (evenCliffordSpinorNorm (q.baseChange K) g) ∈
    (evenCliffordSpinorNorm q).range
  have hg_mem : evenCliffordSpinorNorm (q.baseChange K) g ∈
      (evenCliffordSpinorNorm (q.baseChange K)).range := ⟨g, rfl⟩
  rw [range_evenCliffordSpinorNorm] at hg_mem ⊢
  rcases hg_mem with ⟨k, hk⟩
  rcases (mem_unitValueSetPow_iff (q.baseChange K) (2 * k) _).mp hk with ⟨f, hf, hprod⟩
  have hnorm_each : ∀ i : Fin (2 * k),
      fieldNormUnit F K (f i) ∈ unitValueSetPow q (Module.finrank F K) :=
    fun i => knebusch_norm_principle q hq (f i) (hf i)
  have hprod_mem := prod_mem_unitValueSetPow hnorm_each
  refine ⟨k * Module.finrank F K, ?_⟩
  have hnorm_eq : fieldNormUnit F K (evenCliffordSpinorNorm (q.baseChange K) g) =
      ∏ i : Fin (2 * k), fieldNormUnit F K (f i) := by
    rw [← hprod, map_prod]
  have hdim : 2 * k * Module.finrank F K = 2 * (k * Module.finrank F K) := by ring
  rw [hnorm_eq, ← hdim]
  exact hprod_mem

end Papers.arxiv_2608_28286
