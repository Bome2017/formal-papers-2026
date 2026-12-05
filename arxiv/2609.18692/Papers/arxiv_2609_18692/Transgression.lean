module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.TransgressionKernel
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transgression Potentials and Denominator Control (Lemma 4.3, Existence Half)

This module constructs the centered-coordinate potentials `Φ_a, Ψ_a ∈ 𝒱_a` from the
transgression density `H_a` (`TransgressionKernel`), proves `T_map Φ_a Ψ_a = x^{2a+1}`,
and establishes `CoeffsInDenomLe (2 * a + 1)` over `ℚ` in both centered and `y`-coordinates.
-/

public section

namespace Papers.arxiv_2609_18692

section TransgressionPotentials

variable (K : Type*) [Field K] [CharZero K]

/-! ### Weighted degree, `c`-degree, and membership in `potentialSpace` -/

/-- Weighted degree of an exponent vector `d : Fin a →₀ ℕ`: `wt(h) = 1`, `wt(c_k) = k`. -/
def wtDeg {a : ℕ} (d : Fin a →₀ ℕ) : ℕ :=
  ∑ i : Fin a, (i.1 + 1) * d i

omit [Field K] [CharZero K] in
theorem wtDeg_def {a : ℕ} (d : Fin a →₀ ℕ) :
    wtDeg d = ∑ i : Fin a, (i.1 + 1) * d i := by rfl

/-- Total `c`-degree of an exponent vector `d : Fin a →₀ ℕ` (ignoring `h = X 0`). -/
def cDeg {a : ℕ} (d : Fin a →₀ ℕ) : ℕ :=
  ∑ i : Fin a, if i.1 = 0 then 0 else d i

omit [Field K] [CharZero K] in
theorem cDeg_def {a : ℕ} (d : Fin a →₀ ℕ) :
    cDeg d = ∑ i : Fin a, if i.1 = 0 then 0 else d i := by rfl

omit [Field K] [CharZero K] in
theorem wtDeg_add {a : ℕ} (d₁ d₂ : Fin a →₀ ℕ) :
    wtDeg (d₁ + d₂) = wtDeg d₁ + wtDeg d₂ := by
  simp only [wtDeg, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

omit [Field K] [CharZero K] in
theorem cDeg_add {a : ℕ} (d₁ d₂ : Fin a →₀ ℕ) :
    cDeg (d₁ + d₂) = cDeg d₁ + cDeg d₂ := by
  simp only [cDeg, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega

omit [Field K] [CharZero K] in
theorem wtDeg_single {a : ℕ} (i : Fin a) (n : ℕ) :
    wtDeg (Finsupp.single i n) = (i.1 + 1) * n := by
  unfold wtDeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [Field K] [CharZero K] in
theorem cDeg_single {a : ℕ} (i : Fin a) (n : ℕ) :
    cDeg (Finsupp.single i n) = if i.1 = 0 then 0 else n := by
  unfold cDeg
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Predicate: `f` is weighted-homogeneous of weighted degree `W` and `c`-degree `≤ C`. -/
def HasWtCDegLe {R : Type*} [CommRing R] {a : ℕ} (W C : ℕ) (f : MvPolynomial (Fin a) R) : Prop :=
  ∀ d ∈ f.support, wtDeg d = W ∧ cDeg d ≤ C

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_iff {R : Type*} [CommRing R] {a W C : ℕ} {f : MvPolynomial (Fin a) R} :
    HasWtCDegLe W C f ↔ ∀ d ∈ f.support, wtDeg d = W ∧ cDeg d ≤ C := by rfl

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_zero {R : Type*} [CommRing R] {a : ℕ} (W C : ℕ) :
    HasWtCDegLe W C (0 : MvPolynomial (Fin a) R) := by
  intro d hd; simp at hd

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_C {R : Type*} [CommRing R] {a : ℕ} (c : R) (C : ℕ) :
    HasWtCDegLe 0 C (MvPolynomial.C c : MvPolynomial (Fin a) R) := by
  intro d hd
  have h0 : d = 0 := by
    by_contra hne
    have := MvPolynomial.mem_support_iff.mp hd
    rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne)] at this
    exact this rfl
  subst h0; simp [wtDeg, cDeg]

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_X {R : Type*} [CommRing R] {a : ℕ} (i : Fin a) :
    HasWtCDegLe (i.1 + 1) (if i.1 = 0 then 0 else 1)
      (MvPolynomial.X i : MvPolynomial (Fin a) R) := by
  intro d hd
  have hsupp := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_X] at hsupp
  have hEq : Finsupp.single i 1 = d := by
    by_contra hne; exact hsupp (ite_eq_right hne)
  rw [← hEq, wtDeg_single, cDeg_single, mul_one]; exact ⟨rfl, le_rfl⟩

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_mono {R : Type*} [CommRing R] {a W C₁ C₂ : ℕ}
    (hC : C₁ ≤ C₂) {f : MvPolynomial (Fin a) R} (hf : HasWtCDegLe W C₁ f) :
    HasWtCDegLe W C₂ f :=
  fun d hd => ⟨(hf d hd).1, le_trans (hf d hd).2 hC⟩

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_add {R : Type*} [CommRing R] {a W C : ℕ} {f g : MvPolynomial (Fin a) R}
    (hf : HasWtCDegLe W C f) (hg : HasWtCDegLe W C g) : HasWtCDegLe W C (f + g) := by
  intro d hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
  · exact hf d h
  · exact hg d h

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_neg {R : Type*} [CommRing R] {a W C : ℕ} {f : MvPolynomial (Fin a) R}
    (hf : HasWtCDegLe W C f) : HasWtCDegLe W C (-f) := by
  intro d hd
  exact hf d (by simpa [MvPolynomial.mem_support_iff] using hd)

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_sub {R : Type*} [CommRing R] {a W C : ℕ} {f g : MvPolynomial (Fin a) R}
    (hf : HasWtCDegLe W C f) (hg : HasWtCDegLe W C g) : HasWtCDegLe W C (f - g) := by
  rw [sub_eq_add_neg]; exact hasWtCDegLe_add hf (hasWtCDegLe_neg hg)

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_smul {R : Type*} [CommRing R] {a W C : ℕ} (c : R)
    {f : MvPolynomial (Fin a) R} (hf : HasWtCDegLe W C f) : HasWtCDegLe W C (c • f) := by
  intro d hd
  have hne := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hne
  exact hf d (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_sum {R ι : Type*} [CommRing R] {a W C : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial (Fin a) R) (hf : ∀ i ∈ s, HasWtCDegLe W C (f i)) :
    HasWtCDegLe W C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWtCDegLe_zero W C
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact hasWtCDegLe_add (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_mul {R : Type*} [CommRing R] {a W₁ W₂ C₁ C₂ : ℕ}
    {f g : MvPolynomial (Fin a) R}
    (hf : HasWtCDegLe W₁ C₁ f) (hg : HasWtCDegLe W₂ C₂ g) :
    HasWtCDegLe (W₁ + W₂) (C₁ + C₂) (f * g) := by
  intro d hd
  rcases Finset.mem_add.mp (MvPolynomial.support_mul f g hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [wtDeg_add, cDeg_add]
  exact ⟨by rw [(hf d₁ hd₁).1, (hg d₂ hd₂).1], add_le_add (hf d₁ hd₁).2 (hg d₂ hd₂).2⟩

omit [Field K] [CharZero K] in
theorem hasWtCDegLe_pow {R : Type*} [CommRing R] {a W C : ℕ} {f : MvPolynomial (Fin a) R}
    (hf : HasWtCDegLe W C f) (n : ℕ) : HasWtCDegLe (n * W) (n * C) (f ^ n) := by
  induction n with
  | zero =>
    simpa [pow_zero] using (hasWtCDegLe_C (1 : R) 0 : HasWtCDegLe 0 0 (1 : MvPolynomial (Fin a) R))
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact hasWtCDegLe_mul ih hf

omit [CharZero K] in
/-- Exact characterization of `potentialSpace`: weighted degree `2a + 1` and `c`-degree `≤ 2`. -/
theorem mem_potentialSpace_of_hasWtCDegLe {a : ℕ} (ha : 2 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe (2 * a + 1) 2 f) : f ∈ potentialSpace K a ha := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hwt, hcd⟩ := hf d hd
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  let h : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  have hprod : (∏ i ∈ d.support, MvPolynomial.X i ^ d i : MvPolynomial (Fin a) K) =
      h ^ d ⟨0, by omega⟩ *
        ∏ i ∈ Finset.univ.filter (fun i : Fin a => i.1 ≠ 0), MvPolynomial.X i ^ d i := by
    rw [Finset.prod_subset (Finset.subset_univ d.support)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])]
    have hpart : (Finset.univ : Finset (Fin a)) =
        insert ⟨0, by omega⟩ (Finset.univ.filter (fun i : Fin a => i.1 ≠ 0)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : i.1 = 0
      · left; exact Fin.ext h0
      · right; exact h0
    conv_lhs => rw [hpart, Finset.prod_insert (by simp)]
  change (∏ i ∈ d.support, MvPolynomial.X i ^ d i : MvPolynomial (Fin a) K) ∈ potentialSpace K a ha
  rw [hprod]
  let S := Finset.univ.filter (fun i : Fin a => i.1 ≠ 0)
  have hcdS : ∑ i ∈ S, d i = cDeg d := by
    simp only [cDeg, S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : i.1 = 0 <;> simp [h0]
  have hwtS : d ⟨0, by omega⟩ + ∑ i ∈ S, (i.1 + 1) * d i = 2 * a + 1 := by
    rw [← hwt]; unfold wtDeg
    have hpart : (Finset.univ : Finset (Fin a)) = insert ⟨0, by omega⟩ S := by
      ext i
      simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases h0 : i.1 = 0
      · left; exact Fin.ext h0
      · right; exact h0
    rw [hpart, Finset.sum_insert (by simp [S]), zero_add, one_mul]
  interval_cases hc : cDeg d
  · have hzero : ∀ i ∈ S, d i = 0 := fun i hi =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans
        (by omega))
    have hprod1 : ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ d i = 1 :=
      Finset.prod_eq_one fun i hi => by rw [hzero i hi, pow_zero]
    have hsum0 : ∑ i ∈ S, (i.1 + 1) * d i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hzero i hi, mul_zero]
    rw [hprod1, mul_one, show d ⟨0, by omega⟩ = 2 * a + 1 by omega]
    rw [potentialSpace_def]
    exact Submodule.subset_span (Or.inl (Or.inl rfl))
  · have hex : ∃ i ∈ S, d i = 1 ∧ ∀ j ∈ S, j ≠ i → d j = 0 := by
      have hne : ∃ i ∈ S, d i ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ i ∈ S, d i = 0 := Finset.sum_eq_zero hall
        omega
      obtain ⟨i, hiS, hdi⟩ := hne
      have hle : d i ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS).trans (by omega)
      refine ⟨i, hiS, by omega, fun j hjS hji => ?_⟩
      have hpair : d i + d j ≤ ∑ k ∈ S, d k := by
        rw [← Finset.sum_pair hji.symm]
        exact Finset.sum_le_sum_of_subset (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption)
      omega
    obtain ⟨i, hiS, hdi, hrest⟩ := hex
    have hi1 : 1 ≤ i.1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS; omega
    have hprod_i : ∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ d k =
        MvPolynomial.X i := by
      rw [Finset.prod_eq_single i]
      · rw [hdi, pow_one]
      · intro k hk hki; rw [hrest k hk hki, pow_zero]
      · intro hni; exact absurd hiS hni
    have hsum_i : ∑ k ∈ S, (k.1 + 1) * d k = i.1 + 1 := by
      rw [Finset.sum_eq_single i]
      · rw [hdi, mul_one]
      · intro k hk hki; rw [hrest k hk hki, mul_zero]
      · intro hni; exact absurd hiS hni
    rw [hprod_i, mul_comm, show d ⟨0, by omega⟩ = 2 * a + 1 - (i.1 + 1) by omega]
    rw [potentialSpace_def]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨i, hi1, rfl⟩))
  · have hex : ∃ i ∈ S, ∃ j ∈ S, i.1 ≤ j.1 ∧
        (∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ d k =
          MvPolynomial.X i * MvPolynomial.X j) ∧
        (∑ k ∈ S, (k.1 + 1) * d k = (i.1 + 1) + (j.1 + 1)) := by
      by_cases h2 : ∃ i ∈ S, d i = 2
      · obtain ⟨i, hiS, hdi⟩ := h2
        have hrest : ∀ k ∈ S, k ≠ i → d k = 0 := fun k hk hki => by
          have hpair : d i + d k ≤ ∑ m ∈ S, d m := by
            rw [← Finset.sum_pair hki.symm]
            exact Finset.sum_le_sum_of_subset (by
              intro m hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl <;> assumption)
          omega
        refine ⟨i, hiS, i, hiS, le_rfl, ?_, ?_⟩
        · rw [Finset.prod_eq_single i (fun k hk hki => by rw [hrest k hk hki, pow_zero])
            (fun h => absurd hiS h), hdi, sq]
        · rw [Finset.sum_eq_single i (fun k hk hki => by rw [hrest k hk hki, mul_zero])
            (fun h => absurd hiS h), hdi]; ring
      · push Not at h2
        have hle1 : ∀ k ∈ S, d k ≤ 1 := fun k hk => by
          have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk).trans
            (by omega : ∑ m ∈ S, d m ≤ 2)
          have hne2 := h2 k hk; omega
        have hne1 : ∃ i ∈ S, d i = 1 := by
          by_contra hall; push Not at hall
          have : ∑ k ∈ S, d k = 0 := Finset.sum_eq_zero fun k hk => by
            have := hle1 k hk; have := hall k hk; omega
          omega
        obtain ⟨i, hiS, hdi⟩ := hne1
        have hne2 : ∃ j ∈ S, j ≠ i ∧ d j = 1 := by
          by_contra hall; push Not at hall
          have hsum1 : ∑ k ∈ S, d k = 1 := by
            rw [Finset.sum_eq_single i]
            · exact hdi
            · intro k hk hki; have := hle1 k hk; have := hall k hk hki; omega
            · intro h; exact absurd hiS h
          omega
        obtain ⟨j, hjS, hji, hdj⟩ := hne2
        have hrest : ∀ k ∈ S, k ≠ i → k ≠ j → d k = 0 := fun k hk hki hkj => by
          have hsub : ({i, j, k} : Finset (Fin a)) ⊆ S := by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> assumption
          have h3 : d i + d j + d k ≤ ∑ m ∈ S, d m := by
            have hsum3 : ∑ m ∈ ({i, j, k} : Finset (Fin a)), d m = d i + d j + d k := by
              rw [Finset.sum_insert (by simp [hji.symm, hki.symm]),
                Finset.sum_insert (by simp [hkj.symm]), Finset.sum_singleton]; ring
            rw [← hsum3]; exact Finset.sum_le_sum_of_subset hsub
          omega
        have hprod_ij : ∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ d k =
            MvPolynomial.X i * MvPolynomial.X j := by
          rw [← Finset.prod_subset (show ({i, j} : Finset (Fin a)) ⊆ S by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> assumption)
            (fun k hk hnot => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hrest k hk hnot.1 hnot.2, pow_zero]),
            Finset.prod_pair hji.symm, hdi, hdj, pow_one, pow_one]
        have hsum_ij : ∑ k ∈ S, (k.1 + 1) * d k = (i.1 + 1) + (j.1 + 1) := by
          rw [← Finset.sum_subset (show ({i, j} : Finset (Fin a)) ⊆ S by
            intro m hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> assumption)
            (fun k hk hnot => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              rw [hrest k hk hnot.1 hnot.2, mul_zero]),
            Finset.sum_pair hji.symm, hdi, hdj, mul_one, mul_one]
        rcases le_total i.1 j.1 with hij | hji'
        · exact ⟨i, hiS, j, hjS, hij, hprod_ij, hsum_ij⟩
        · exact ⟨j, hjS, i, hiS, hji', by rw [hprod_ij, mul_comm], by rw [hsum_ij, add_comm]⟩
    obtain ⟨i, hiS, j, hjS, hij, hprod_ij, hsum_ij⟩ := hex
    have hi1 : 1 ≤ i.1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS; omega
    rw [hprod_ij, mul_comm, show d ⟨0, by omega⟩ = 2 * a + 1 - (i.1 + 1) - (j.1 + 1) by omega]
    rw [potentialSpace_def]
    exact Submodule.subset_span (Or.inr ⟨i, j, hi1, hij, rfl⟩)

private theorem eval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- `Q_centered K a ha` has weighted degree `2a` and `c`-degree `≤ 2`. -/
theorem hasWtCDegLe_Q_centered {a : ℕ} (ha : 1 ≤ a) :
    HasWtCDegLe (2 * a) 2 (Q_centered K a ha) := by
  rw [Q_centered_eq_Q_val, Q_val_def]
  let h : MvPolynomial (Fin a) K := MvPolynomial.X ⟨0, by omega⟩
  have hh : HasWtCDegLe 1 0 h := hasWtCDegLe_X ⟨0, by omega⟩
  have hhalf : HasWtCDegLe 1 0 (algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * h) := by
    rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K), ← Algebra.smul_def]
    exact hasWtCDegLe_smul _ hh
  have hev : HasWtCDegLe a 1
      ((centeredToMonicPoly K a ha + Polynomial.X ^ a).eval
        (algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * h)) := by
    rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, centeredToMonicPoly_def,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      centeredStatePoly_def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      eval_finset_sum]
    have hdiff : HasWtCDegLe 1 0 (algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * h - h) :=
      hasWtCDegLe_sub hhalf hh
    refine hasWtCDegLe_add (hasWtCDegLe_add ?_ ?_) ?_
    · simpa using hasWtCDegLe_mono (by omega : 0 ≤ 1) (hasWtCDegLe_pow hdiff a)
    · refine hasWtCDegLe_sum Finset.univ _ fun j _ => ?_
      split_ifs with hj0
      · simp [hasWtCDegLe_zero]
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hXj : HasWtCDegLe (j.1 + 1) 1 (MvPolynomial.X j : MvPolynomial (Fin a) K) := by
          simpa [hj0] using hasWtCDegLe_X (R := K) j
        have hpow := hasWtCDegLe_pow hdiff (a - 1 - j.1)
        simpa [show j.1 + 1 + (a - 1 - j.1) = a by omega] using hasWtCDegLe_mul hXj hpow
    · simpa using hasWtCDegLe_mono (by omega : 0 ≤ 1) (hasWtCDegLe_pow hhalf a)
  have hsq : HasWtCDegLe (2 * a) 2
      (((centeredToMonicPoly K a ha + Polynomial.X ^ a).eval
        (algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * h)) ^ 2) := by
    rw [sq]; simpa [two_mul] using hasWtCDegLe_mul hev hev
  have hint : HasWtCDegLe (2 * a) 1
      (defInt (Polynomial.X ^ (a - 1) * (centeredToMonicPoly K a ha + Polynomial.X ^ a))
        0 (algebraMap ℚ (MvPolynomial (Fin a) K) 2⁻¹ * h)) := by
    have hcoeff_wt : ∀ k ≤ a,
        HasWtCDegLe (a - k) 1 ((centeredToMonicPoly K a ha + Polynomial.X ^ a).coeff k) := by
      intro k hk
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
      refine hasWtCDegLe_add ?_ ?_
      · rw [centeredToMonicPoly_def, centeredStatePoly_def, Polynomial.add_comp,
          Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp, Polynomial.coeff_add,
          poly_coeff_sum]
        refine hasWtCDegLe_add ?_ (hasWtCDegLe_sum Finset.univ _ fun j _ => ?_)
        · rw [sub_eq_add_neg, add_pow, poly_coeff_sum]
          refine hasWtCDegLe_sum _ _ fun m hm => ?_
          rw [← map_neg Polynomial.C, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
            show Polynomial.X ^ m * Polynomial.C ((-h) ^ (a - m)) *
                Polynomial.C (a.choose m : MvPolynomial (Fin a) K) =
              Polynomial.C ((a.choose m : K) • (-h) ^ (a - m)) * Polynomial.X ^ m by
                simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
            Polynomial.coeff_C_mul_X_pow]
          split_ifs with hkm
          · subst hkm
            exact hasWtCDegLe_mono (by omega : 0 ≤ 1)
              (hasWtCDegLe_smul _ (by simpa using hasWtCDegLe_pow (hasWtCDegLe_neg hh) (a - k)))
          · exact hasWtCDegLe_zero _ _
        · split_ifs with hj0
          · simp [hasWtCDegLe_zero]
          · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
              sub_eq_add_neg, add_pow, Finset.mul_sum, poly_coeff_sum]
            refine hasWtCDegLe_sum _ _ fun m hm => ?_
            rw [Finset.mem_range] at hm
            rw [← map_neg Polynomial.C, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
              show Polynomial.C (MvPolynomial.X j) *
                  (Polynomial.X ^ m * Polynomial.C ((-h) ^ (a - 1 - j.1 - m)) *
                    Polynomial.C ((a - 1 - j.1).choose m : MvPolynomial (Fin a) K)) =
                Polynomial.C (((a - 1 - j.1).choose m : K) •
                  (MvPolynomial.X j * (-h) ^ (a - 1 - j.1 - m))) * Polynomial.X ^ m by
                  simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
              Polynomial.coeff_C_mul_X_pow]
            split_ifs with hkm
            · subst hkm
              have hXj : HasWtCDegLe (j.1 + 1) 1 (MvPolynomial.X j : MvPolynomial (Fin a) K) := by
                simpa [hj0] using hasWtCDegLe_X (R := K) j
              have hpow := hasWtCDegLe_pow (hasWtCDegLe_neg hh) (a - 1 - j.1 - k)
              simpa [show j.1 + 1 + (a - 1 - j.1 - k) = a - k by omega] using
                hasWtCDegLe_smul (((a - 1 - j.1).choose k : ℕ) : K) (hasWtCDegLe_mul hXj hpow)
            · exact hasWtCDegLe_zero _ _
      · split_ifs with hka
        · subst hka; simpa using hasWtCDegLe_C (1 : K) 1
        · exact hasWtCDegLe_zero _ _
    have hP_sum : centeredToMonicPoly K a ha + Polynomial.X ^ a =
        ∑ k ∈ Finset.range (a + 1),
          Polynomial.C ((centeredToMonicPoly K a ha + Polynomial.X ^ a).coeff k) *
            Polynomial.X ^ k := by
      refine poly_ext fun m => ?_
      rw [poly_coeff_sum]
      by_cases hlt : m < a + 1
      · rw [Finset.sum_eq_single m]
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro k _ hkm; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hkm)]
        · intro hm; exact absurd (Finset.mem_range.mpr hlt) hm
      · have h0 : ∑ k ∈ Finset.range (a + 1),
            (Polynomial.C ((centeredToMonicPoly K a ha + Polynomial.X ^ a).coeff k) *
              Polynomial.X ^ k).coeff m = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
        rw [h0, Polynomial.coeff_add,
          (isMonicDeg_iff.mp (isMonicDeg_centeredToMonicPoly K a ha)).2 m (by omega),
          Polynomial.coeff_X_pow, ite_eq_right (by omega), add_zero]
    rw [hP_sum, Finset.mul_sum, defInt_sum]
    refine hasWtCDegLe_sum _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hXmul : (Polynomial.X : Polynomial (MvPolynomial (Fin a) K)) ^ (a - 1) *
        (Polynomial.C ((centeredToMonicPoly K a ha + Polynomial.X ^ a).coeff k) *
          Polynomial.X ^ k) =
        Polynomial.C ((centeredToMonicPoly K a ha + Polynomial.X ^ a).coeff k) *
          Polynomial.X ^ (a - 1 + k) := by
      rw [pow_add]; ring
    rw [hXmul, defInt_C_mul, defInt_X_pow, zero_pow (by omega), sub_zero]
    have hpow := hasWtCDegLe_pow hhalf (a - 1 + k + 1)
    have hmul := hasWtCDegLe_mul (hcoeff_wt k (by omega))
      (hasWtCDegLe_smul (algebraMap ℚ K ((a - 1 + k + 1 : ℕ) : ℚ)⁻¹) hpow)
    rw [Algebra.smul_def] at hmul
    have hEq : (a - k) + (a - 1 + k + 1) * 1 = 2 * a := by omega
    rw [hEq, mul_zero, add_zero] at hmul
    rw [show ((a - 1 + k : ℕ) + 1 : ℚ) = ((a - 1 + k + 1 : ℕ) : ℚ) by push_cast; rfl]
    simpa [← IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K)] using hmul
  refine hasWtCDegLe_sub hsq ?_
  rw [IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K), ← Algebra.smul_def]
  exact hasWtCDegLe_mono (by omega : 1 ≤ 2) (hasWtCDegLe_smul _ hint)

/-! ### Termwise `h`-antiderivative `Psi_sol` -/

/-- Termwise formal antiderivative with respect to `h = X 0` in centered coordinates. -/
noncomputable def intH {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) : MvPolynomial (Fin a) K :=
  ∑ d ∈ f.support,
    MvPolynomial.monomial (d + Finsupp.single ⟨0, by omega⟩ 1)
      (((d ⟨0, by omega⟩ + 1 : ℕ) : K)⁻¹ * f.coeff d)

theorem pderiv_zero_intH {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) :
    MvPolynomial.pderiv ⟨0, by omega⟩ (intH K ha f) = f := by
  unfold intH
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.pderiv_monomial]
  have hval : (d + Finsupp.single (⟨0, by omega⟩ : Fin a) (1 : ℕ)) ⟨0, by omega⟩ =
      d ⟨0, by omega⟩ + 1 := by
    simp
  have hsub : d + Finsupp.single (⟨0, by omega⟩ : Fin a) (1 : ℕ) -
      Finsupp.single (⟨0, by omega⟩ : Fin a) (1 : ℕ) = d := by
    ext i; simp
  rw [hval, hsub]
  congr 1
  have hne : ((d ⟨0, by omega⟩ + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hne]

omit [CharZero K] in
theorem hasWtCDegLe_intH {a W C : ℕ} (ha : 1 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W C f) : HasWtCDegLe (W + 1) C (intH K ha f) := by
  unfold intH
  refine hasWtCDegLe_sum _ _ fun d hd => ?_
  intro e he
  have hEq : e = d + Finsupp.single ⟨0, by omega⟩ 1 := by
    by_contra hne
    have h0 := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at h0
    exact h0 rfl
  rw [hEq, wtDeg_add, cDeg_add, wtDeg_single, cDeg_single]
  simp only [zero_add, mul_one, ↓reduceIte, add_zero]
  exact ⟨by rw [(hf d hd).1], (hf d hd).2⟩

/-- Explicit centered-coordinate potential `Ψ_a ∈ 𝒱_a` with `B_centered Ψ_a = H_a`. -/
noncomputable def Psi_sol (a : ℕ) (ha : 1 ≤ a) : MvPolynomial (Fin a) K :=
  intH K ha (H_sol K a ha)

theorem B_centered_Psi_sol {a : ℕ} (ha : 1 ≤ a) :
    B_centered K a ha (Psi_sol K a ha) = H_sol K a ha := by
  rw [B_centered_eq_pderiv]
  exact pderiv_zero_intH K ha (H_sol K a ha)

theorem Psi_sol_mem_potentialSpace {a : ℕ} (ha : 2 ≤ a) :
    Psi_sol K a (by omega) ∈ potentialSpace K a ha := by
  have ha1 : 1 ≤ a := by omega
  refine mem_potentialSpace_of_hasWtCDegLe K ha ?_
  rw [Psi_sol, H_sol_def]
  exact hasWtCDegLe_intH K ha1 (hasWtCDegLe_smul _ (hasWtCDegLe_Q_centered K ha1))

/-! ### Action of `A_centered` on centered coordinates, `Phi_sol`, and `T_map_sol` -/

theorem A_centered_locallyNilpotent (a : ℕ) (ha : 1 ≤ a) :
    IsLocallyNilpotent (A_centered K a ha) := by
  intro f
  obtain ⟨N, hN⟩ := A_deriv_locallyNilpotent K a ((centeredEquiv K a ha).symm f)
  refine ⟨N, ?_⟩
  have hpow : ∀ n g, ((A_centered K a ha).toLinearMap ^ n) g =
      centeredEquiv K a ha (((A_deriv K a).toLinearMap ^ n) ((centeredEquiv K a ha).symm g)) := by
    intro n
    induction n with
    | zero => intro g; simp
    | succ n ih =>
      intro g
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      change ((A_centered K a ha).toLinearMap ^ n) (A_centered K a ha g) = _
      rw [ih, A_centered_apply, AlgEquiv.symm_apply_apply]
      rfl
  rw [hpow, hN, map_zero]

/-- Restrict a `K`-derivation to a `ℚ`-derivation (used for `derivation_defInt`). -/
private noncomputable def derivToRat {A : Type*} [CommRing A] [Algebra K A] [Algebra ℚ A]
    [IsScalarTower ℚ K A] (δ : Derivation K A A) : Derivation ℚ A A where
  toLinearMap := δ.toLinearMap.restrictScalars ℚ
  map_one_eq_zero' := δ.map_one_eq_zero
  leibniz' := δ.leibniz

/-- Explicit formula for `A_centered` on every centered coordinate `c_{j+1}` (`1 ≤ j.1`). -/
theorem A_centered_X_pos (a : ℕ) (ha : 1 ≤ a) (j : Fin a) (hj : 1 ≤ j.1) :
    A_centered K a ha (MvPolynomial.X j) =
      (if h2 : 2 ≤ j.1 then
        -((a - j.1 : ℕ) : K) • MvPolynomial.X ⟨j.1 - 1, by omega⟩
      else 0) +
      ((a * (a - 1).choose j.1 : ℕ) : K) • (MvPolynomial.X ⟨0, by omega⟩) ^ j.1 := by
  let hOfY : MvPolynomial (Fin a) K := -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  have hAh : A_deriv K a hOfY = MvPolynomial.C (-3 : K) := by
    apply (centeredEquiv K a ha).injective
    have hsym : (centeredEquiv K a ha).symm (MvPolynomial.X ⟨0, by omega⟩) = hOfY :=
      centeredEquiv_symm_X_zero K a ha
    rw [← hsym, ← A_centered_apply]
    rw [A_centered_h, show (MvPolynomial.C (-3 : K) : MvPolynomial (Fin a) K) =
      algebraMap K _ (-3 : K) from rfl, AlgEquiv.commutes]
  have hAP : polyMapAdd (A_deriv K a).toAddMonoidHom (monicStatePoly K a) =
      Polynomial.C (2 : MvPolynomial (Fin a) K) * (monicStatePoly K a).derivative +
        Polynomial.C (a : MvPolynomial (Fin a) K) * Polynomial.X ^ (a - 1) := by
    have hhalf := Ahalf_deriv_monicStatePoly K ha
    refine poly_ext fun k => ?_
    have hk := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff k) hhalf
    rw [coeff_polyMapAdd] at hk ⊢
    rw [Polynomial.derivative_X_pow] at hk
    have hA2 : (A_deriv K a).toAddMonoidHom ((monicStatePoly K a).coeff k) =
        (2 : K) • (Ahalf_deriv K a).toAddMonoidHom ((monicStatePoly K a).coeff k) := by
      change A_deriv K a _ = (2 : K) • Ahalf_deriv K a _
      rw [Ahalf_deriv_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero (α := K)), one_smul]
    rw [hA2, hk]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Algebra.smul_def]
    have h2K : (algebraMap K (MvPolynomial (Fin a) K)) 2 * MvPolynomial.C (2 : K)⁻¹ = 1 := by
      change MvPolynomial.C (2 : K) * MvPolynomial.C (2 : K)⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ (two_ne_zero (α := K)), map_one]
    have h2eq : (algebraMap K (MvPolynomial (Fin a) K)) 2 = 2 := by rw [map_ofNat]
    split_ifs <;> simp only [mul_zero, mul_one, add_zero]
    · linear_combination (a : MvPolynomial (Fin a) K) * h2K +
        (monicStatePoly K a).derivative.coeff k * h2eq
    · linear_combination (monicStatePoly K a).derivative.coeff k * h2eq
  let δQ : Derivation ℚ (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
    derivToRat K (A_deriv K a)
  have hδ_eq : δQ.toAddMonoidHom = (A_deriv K a).toAddMonoidHom := rfl
  have hchain : ∀ p : Polynomial (MvPolynomial (Fin a) K),
      polyMapAdd (A_deriv K a).toAddMonoidHom (p.comp (Polynomial.X + Polynomial.C hOfY)) =
        (polyMapAdd (A_deriv K a).toAddMonoidHom p).comp (Polynomial.X + Polynomial.C hOfY) +
        Polynomial.C (MvPolynomial.C (-3 : K)) *
          p.derivative.comp (Polynomial.X + Polynomial.C hOfY) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.add_comp, polyMapAdd_add, ihp, ihq, polyMapAdd_add, Polynomial.add_comp,
        Polynomial.derivative_add, Polynomial.add_comp]; ring
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← hδ_eq, polyMapAdd_derivation_mul,
        polyMapAdd_C_mul_X_pow, polyMapAdd_derivation_pow]
      have hX : polyMapAdd δQ.toAddMonoidHom (Polynomial.X + Polynomial.C hOfY) =
          Polynomial.C (MvPolynomial.C (-3 : K)) := by
        rw [polyMapAdd_add]
        have hX0 : polyMapAdd δQ.toAddMonoidHom
            (Polynomial.X : Polynomial (MvPolynomial (Fin a) K)) = 0 := by
          refine poly_ext fun n => ?_
          rw [coeff_polyMapAdd, Polynomial.coeff_X, Polynomial.coeff_zero]
          split_ifs
          · exact δQ.map_one_eq_zero
          · exact map_zero _
        have hC : polyMapAdd δQ.toAddMonoidHom (Polynomial.C hOfY) =
            Polynomial.C (MvPolynomial.C (-3 : K)) := by
          rw [← mul_one (Polynomial.C hOfY), ← pow_zero Polynomial.X, polyMapAdd_C_mul_X_pow,
            pow_zero, mul_one]
          exact congrArg Polynomial.C hAh
        rw [hX0, hC, zero_add]
      have hCc : polyMapAdd δQ.toAddMonoidHom (Polynomial.C c) = Polynomial.C (δQ c) := by
        simpa using polyMapAdd_C_mul_X_pow δQ.toAddMonoidHom c 0
      have hδa : ∀ u, δQ.toAddMonoidHom u = δQ u := fun _ => rfl
      rw [hX, hCc, hδa, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      ring
  have h0 := hchain (monicStatePoly K a)
  rw [hAP, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp] at h0
  have hcomp_eq : (monicStatePoly K a).comp (Polynomial.X + Polynomial.C hOfY) =
      (centeredStatePoly K a).map (centeredToYHom K a ha).toRingHom :=
    (map_centeredStatePoly_centeredToY K a ha).symm
  have hderiv_eq : (monicStatePoly K a).derivative.comp (Polynomial.X + Polynomial.C hOfY) =
      (centeredStatePoly K a).derivative.map (centeredToYHom K a ha).toRingHom := by
    have hd := congrArg Polynomial.derivative hcomp_eq
    rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_C, add_zero, one_mul, Polynomial.derivative_map] at hd
    exact hd
  have h2m3 : Polynomial.C (2 : MvPolynomial (Fin a) K) +
      Polynomial.C (MvPolynomial.C (-3 : K)) = -1 := by
    rw [← map_add, show (2 : MvPolynomial (Fin a) K) + MvPolynomial.C (-3 : K) = -1 by
      rw [show (2 : MvPolynomial (Fin a) K) = MvPolynomial.C 2 by rw [map_ofNat], ← map_add]
      norm_num, map_neg, map_one]
  have hrhs : polyMapAdd (A_deriv K a).toAddMonoidHom
      ((centeredStatePoly K a).map (centeredToYHom K a ha).toRingHom) =
      -((centeredStatePoly K a).derivative.map (centeredToYHom K a ha).toRingHom) +
        Polynomial.C (a : MvPolynomial (Fin a) K) *
          (Polynomial.X + Polynomial.C hOfY) ^ (a - 1) := by
    rw [← hcomp_eq, h0, hderiv_eq]
    linear_combination
      ((centeredStatePoly K a).derivative.map (centeredToYHom K a ha).toRingHom) * h2m3
  have hc := congrArg (fun p : Polynomial (MvPolynomial (Fin a) K) => p.coeff (a - 1 - j.1)) hrhs
  rw [coeff_polyMapAdd, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_neg,
    Polynomial.coeff_map, Polynomial.coeff_C_mul] at hc
  have hcs_j : (centeredStatePoly K a).coeff (a - 1 - j.1) = MvPolynomial.X j := by
    rw [centeredStatePoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : a - 1 - j.1 ≠ a), zero_add, poly_coeff_sum, Finset.sum_eq_single j]
    · rw [ite_eq_right (by omega : j.1 ≠ 0), Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkj
      split_ifs with hk0
      · simp
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by
          intro h; apply hkj; exact Fin.ext (by omega))]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hcs_j] at hc
  have hLHS : A_centered K a ha (MvPolynomial.X j) =
      centeredEquiv K a ha ((A_deriv K a).toAddMonoidHom
        ((centeredToYHom K a ha).toRingHom (MvPolynomial.X j))) := by
    rw [A_centered_apply, centeredEquiv_symm_apply]; rfl
  have hret : centeredEquiv K a ha
      ((centeredToYHom K a ha).toRingHom
        ((centeredStatePoly K a).derivative.coeff (a - 1 - j.1))) =
      (centeredStatePoly K a).derivative.coeff (a - 1 - j.1) := by
    rw [show (centeredToYHom K a ha).toRingHom _ =
      (centeredEquiv K a ha).symm _ from (centeredEquiv_symm_apply K a ha _).symm,
      AlgEquiv.apply_symm_apply]
  rw [hLHS, hc, map_add, map_neg, hret]
  have hderiv_coeff : -((centeredStatePoly K a).derivative.coeff (a - 1 - j.1)) =
      if h2 : 2 ≤ j.1 then -((a - j.1 : ℕ) : K) • MvPolynomial.X ⟨j.1 - 1, by omega⟩ else 0 := by
    rw [Polynomial.coeff_derivative, show a - 1 - j.1 + 1 = a - j.1 by omega,
      centeredStatePoly_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : a - j.1 ≠ a), zero_add, poly_coeff_sum]
    split_ifs with h2
    · rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · rw [ite_eq_right (by omega : j.1 - 1 ≠ 0), show a - 1 - (j.1 - 1) = a - j.1 by omega,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, neg_smul, Algebra.smul_def, mul_comm]
        congr 2
        rw [map_natCast, ← Nat.cast_succ, show (a - 1 - j.1).succ = a - j.1 by omega]
      · intro k _ hkj
        split_ifs with hk0
        · simp
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by
            intro h; apply hkj; exact Fin.ext (by
              have hk2 := k.2; have hj2 := j.2; dsimp only; omega))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have h0 : ∑ k : Fin a, (if k.1 = 0 then (0 : Polynomial (MvPolynomial (Fin a) K))
          else Polynomial.C (MvPolynomial.X k) *
            Polynomial.X ^ (a - 1 - k.1)).coeff (a - j.1) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        split_ifs with hk0
        · simp
        · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]
      rw [h0, zero_mul, neg_zero]
  have hpow_coeff : centeredEquiv K a ha ((a : MvPolynomial (Fin a) K) *
        ((Polynomial.X + Polynomial.C hOfY) ^ (a - 1)).coeff (a - 1 - j.1)) =
      ((a * (a - 1).choose j.1 : ℕ) : K) • (MvPolynomial.X ⟨0, by omega⟩) ^ j.1 := by
    rw [add_pow, poly_coeff_sum, Finset.sum_eq_single (a - 1 - j.1)]
    · have hexp : a - 1 - (a - 1 - j.1) = j.1 := by omega
      have hch : (a - 1).choose (a - 1 - j.1) = (a - 1).choose j.1 := by
        rw [← Nat.choose_symm (by omega : j.1 ≤ a - 1)]
      rw [hexp, hch, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.X ^ (a - 1 - j.1) * Polynomial.C (hOfY ^ j.1) *
            Polynomial.C ((a - 1).choose j.1 : MvPolynomial (Fin a) K) =
          Polynomial.C (hOfY ^ j.1 * ((a - 1).choose j.1 : MvPolynomial (Fin a) K)) *
            Polynomial.X ^ (a - 1 - j.1) by simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, map_mul, map_mul, map_pow, map_natCast,
        map_natCast]
      have hchOfY : centeredEquiv K a ha hOfY = MvPolynomial.X ⟨0, by omega⟩ := by
        dsimp only [hOfY]
        rw [← centeredEquiv_symm_X_zero K a ha, AlgEquiv.apply_symm_apply]
      rw [hchOfY, Algebra.smul_def]
      push_cast; ring
    · intro m _ hm
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.X ^ m * Polynomial.C (hOfY ^ (a - 1 - m)) *
            Polynomial.C ((a - 1).choose m : MvPolynomial (Fin a) K) =
          Polynomial.C (hOfY ^ (a - 1 - m) * ((a - 1).choose m : MvPolynomial (Fin a) K)) *
            Polynomial.X ^ m by simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hm)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hderiv_coeff, hpow_coeff]

/-- `A_centered` lowers weighted degree by `1` (killing weight `0`) and never increases
`c`-degree. -/
theorem hasWtCDegLe_A_centered {a W C : ℕ} (ha : 1 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W C f) :
    (W = 0 → A_centered K a ha f = 0) ∧
    (1 ≤ W → HasWtCDegLe (W - 1) C (A_centered K a ha f)) := by
  have hgen : ∀ i : Fin a,
      HasWtCDegLe i.1 (if i.1 = 0 then 0 else 1) (A_centered K a ha (MvPolynomial.X i)) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, A_centered_h]; simpa using hasWtCDegLe_C (-3 : K) 0
    · rw [A_centered_X_pos K a ha i (by omega), ite_eq_right hi0]
      refine hasWtCDegLe_add ?_ ?_
      · split_ifs with h2
        · refine hasWtCDegLe_smul _ ?_
          have hX := hasWtCDegLe_X (R := K) (⟨i.1 - 1, by omega⟩ : Fin a)
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          rw [hsub] at hX
          exact hasWtCDegLe_mono (by split_ifs <;> omega) hX
        · exact hasWtCDegLe_zero _ _
      · refine hasWtCDegLe_smul _ ?_
        have hh := hasWtCDegLe_pow (hasWtCDegLe_X (R := K) (⟨0, by omega⟩ : Fin a)) i.1
        simpa using hasWtCDegLe_mono (by omega : 0 ≤ 1) hh
  have hmon : ∀ d : Fin a →₀ ℕ,
      (wtDeg d = 0 → A_centered K a ha (MvPolynomial.monomial d (1 : K)) = 0) ∧
      (1 ≤ wtDeg d → HasWtCDegLe (wtDeg d - 1) (cDeg d)
        (A_centered K a ha (MvPolynomial.monomial d (1 : K)))) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      refine ⟨fun _ => ?_, fun h => by simp [wtDeg] at h⟩
      rw [show (MvPolynomial.monomial (0 : Fin a →₀ ℕ) (1 : K)) = 1 by simp]
      exact (A_centered K a ha).map_one_eq_zero
    | add d₁ d₂ ih₁ ih₂ =>
      have hmul : MvPolynomial.monomial (d₁ + d₂) (1 : K) =
          MvPolynomial.monomial d₁ (1 : K) * MvPolynomial.monomial d₂ (1 : K) := by
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
      have hwt_add := wtDeg_add d₁ d₂
      have hcd_add := cDeg_add d₁ d₂
      have hmd : ∀ e : Fin a →₀ ℕ,
          HasWtCDegLe (wtDeg e) (cDeg e) (MvPolynomial.monomial e (1 : K)) := by
        intro e x hx
        have hEq : x = e := by
          by_contra hne
          have h0 := MvPolynomial.mem_support_iff.mp hx
          rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at h0
          exact h0 rfl
        rw [hEq]; exact ⟨rfl, le_rfl⟩
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · rw [hmul, (A_centered K a ha).leibniz, ih₁.1 (by omega), ih₂.1 (by omega)]; simp
      · rw [hmul, (A_centered K a ha).leibniz, smul_eq_mul, smul_eq_mul]
        refine hasWtCDegLe_add ?_ ?_
        · by_cases hw₂ : wtDeg d₂ = 0
          · rw [ih₂.1 hw₂, mul_zero]; exact hasWtCDegLe_zero _ _
          · have h1 := hasWtCDegLe_mul (hmd d₁) (ih₂.2 (by omega))
            simpa [hwt_add, hcd_add, show wtDeg d₁ + (wtDeg d₂ - 1) = wtDeg d₁ + wtDeg d₂ - 1
              by omega] using h1
        · by_cases hw₁ : wtDeg d₁ = 0
          · rw [ih₁.1 hw₁, mul_zero]; exact hasWtCDegLe_zero _ _
          · have h2 := hasWtCDegLe_mul (hmd d₂) (ih₁.2 (by omega))
            simpa [hwt_add, hcd_add, add_comm (cDeg d₂),
              show wtDeg d₂ + (wtDeg d₁ - 1) = wtDeg d₁ + wtDeg d₂ - 1 by omega] using h2
    | single i n =>
      have hmon_eq : MvPolynomial.monomial (Finsupp.single i n) (1 : K) =
          (MvPolynomial.X i : MvPolynomial (Fin a) K) ^ n := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [hmon_eq, wtDeg_single, cDeg_single]
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · have hn : n = 0 := by
          rcases Nat.mul_eq_zero.mp hw with h | h
          · omega
          · exact h
        subst hn; rw [pow_zero]; exact (A_centered K a ha).map_one_eq_zero
      · have hn : 1 ≤ n := by
          by_contra h; push Not at h
          have : n = 0 := by omega
          subst this; simp at hw
        rw [Derivation.leibniz_pow, smul_eq_mul, ← Nat.cast_smul_eq_nsmul K]
        refine hasWtCDegLe_smul _ ?_
        have hpow := hasWtCDegLe_pow (hasWtCDegLe_X (R := K) i) (n - 1)
        have hm := hasWtCDegLe_mul hpow (hgen i)
        have hwt_eq : (n - 1) * (i.1 + 1) + i.1 = (i.1 + 1) * n - 1 := by
          cases n with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have hring : m * (i.1 + 1) + i.1 + 1 = (i.1 + 1) * (m + 1) := by ring
            omega
        have hcd_eq : (n - 1) * (if i.1 = 0 then 0 else 1) + (if i.1 = 0 then 0 else 1) =
            if i.1 = 0 then 0 else n := by
          split_ifs <;> omega
        rw [hwt_eq, hcd_eq] at hm
        exact hm
  refine ⟨fun hW0 => ?_, fun hW1 => ?_⟩
  · rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [show MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d (1 : K) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], (A_centered K a ha).map_smul,
      (hmon d).1 (by rw [(hf d hd).1, hW0]), smul_zero]
  · rw [f.as_sum, map_sum]
    refine hasWtCDegLe_sum _ _ fun d hd => ?_
    rw [show MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d (1 : K) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], (A_centered K a ha).map_smul]
    exact hasWtCDegLe_smul _ (hasWtCDegLe_mono (hf d hd).2
      (by rw [← (hf d hd).1]; exact (hmon d).2 (by rw [(hf d hd).1]; exact hW1)))

/-- Iterated `A_centered`: `((A_centered)^k) f` has `(W - k, C)` for `k ≤ W` and is `0` for
`k > W`. -/
theorem hasWtCDegLe_A_centered_pow {a W C : ℕ} (ha : 1 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W C f) (k : ℕ) :
    (W < k → ((A_centered K a ha).toLinearMap ^ k) f = 0) ∧
    (k ≤ W → HasWtCDegLe (W - k) C (((A_centered K a ha).toLinearMap ^ k) f)) := by
  induction k with
  | zero => exact ⟨fun h => by omega, fun _ => by simpa using hf⟩
  | succ k ih =>
    have hstep : ((A_centered K a ha).toLinearMap ^ (k + 1)) f =
        A_centered K a ha (((A_centered K a ha).toLinearMap ^ k) f) := by
      rw [pow_succ', mul_apply_eq_comp]; rfl
    rw [hstep]
    refine ⟨fun hlt => ?_, fun hle => ?_⟩
    · by_cases hlt' : W < k
      · rw [ih.1 hlt', map_zero]
      · have hEq : k = W := by omega
        subst hEq
        exact (hasWtCDegLe_A_centered K ha (ih.2 le_rfl)).1 (Nat.sub_self k)
    · have h1 := (hasWtCDegLe_A_centered K ha (ih.2 (by omega))).2 (by omega)
      simpa [Nat.sub_sub] using h1

/-- Explicit centered-coordinate potential `Φ_a ∈ 𝒱_a` solving `A_centered Φ_a = -H_a`:
`Φ_a = ∫_0^{h/3} exp(t A_centered)(H_a) dt`. -/
noncomputable def Phi_sol (a : ℕ) (ha : 1 ≤ a) : MvPolynomial (Fin a) K :=
  defInt (expDerivPoly (A_centered K a ha) (A_centered_locallyNilpotent K a ha) (H_sol K a ha))
    0 (((3 : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩)

theorem A_centered_Phi_sol {a : ℕ} (ha : 1 ≤ a) :
    A_centered K a ha (Phi_sol K a ha) = -H_sol K a ha := by
  unfold Phi_sol
  let δ := A_centered K a ha
  let hln := A_centered_locallyNilpotent K a ha
  let E : Polynomial (MvPolynomial (Fin a) K) := expDerivPoly δ hln (H_sol K a ha)
  let b : MvPolynomial (Fin a) K := ((3 : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
  have hδb : δ b = -1 := by
    dsimp only [δ, b]
    rw [(A_centered K a ha).map_smul, A_centered_h, MvPolynomial.smul_eq_C_mul, ← map_mul]
    have h3 : (3 : K)⁻¹ * (-3 : K) = -1 := by
      have hne : (3 : K) ≠ 0 := by norm_num
      field_simp [hne]
    rw [h3, map_neg, map_one]
  have hpoly_deriv : polyMapAdd (derivToRat K δ).toAddMonoidHom E = E.derivative := by
    rw [derivative_expDerivPoly]
    refine poly_ext fun n => ?_
    rw [coeff_polyMapAdd, coeff_expDerivPoly, coeff_expDerivPoly]
    have hstep : (derivToRat K δ).toAddMonoidHom
        (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) (H_sol K a ha)) =
        δ (((n.factorial : K)⁻¹) • (δ.toLinearMap ^ n) (H_sol K a ha)) := rfl
    rw [hstep, δ.map_smul]
    congr 1
    exact (congrArg (fun f : Module.End K _ => f (H_sol K a ha))
      (pow_succ' δ.toLinearMap n).symm).trans
      (congrArg (fun f : Module.End K _ => f (H_sol K a ha)) (pow_succ δ.toLinearMap n))
  have hδ : ∀ g, A_centered K a ha g = derivToRat K δ g := fun _ => rfl
  have hleib := derivation_defInt (derivToRat K δ) E 0 b
  rw [hδ, hleib, hpoly_deriv, defInt_derivative, map_zero, mul_zero, sub_zero]
  have hδb' : derivToRat K δ b = -1 := hδb
  rw [hδb']
  have hE0 : E.eval 0 = H_sol K a ha := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_expDerivPoly]
    simp
  rw [hE0]; ring

theorem Phi_sol_mem_potentialSpace {a : ℕ} (ha : 2 ≤ a) :
    Phi_sol K a (by omega) ∈ potentialSpace K a ha := by
  have ha1 : 1 ≤ a := by omega
  refine mem_potentialSpace_of_hasWtCDegLe K ha ?_
  unfold Phi_sol
  have hH : HasWtCDegLe (2 * a) 2 (H_sol K a ha1) := by
    rw [H_sol_def]; exact hasWtCDegLe_smul _ (hasWtCDegLe_Q_centered K ha1)
  have hN : ((A_centered K a ha1).toLinearMap ^ (2 * a + 1)) (H_sol K a ha1) = 0 :=
    (hasWtCDegLe_A_centered_pow K ha1 hH (2 * a + 1)).1 (by omega)
  rw [expDerivPoly_eq_sum _ _ hN, defInt_sum]
  refine hasWtCDegLe_sum _ _ fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← Polynomial.C_mul_X_pow_eq_monomial, defInt_C_mul, defInt_X_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]
  have hAn := (hasWtCDegLe_A_centered_pow K ha1 hH n).2 (by omega)
  have hb : HasWtCDegLe 1 0
      (((3 : K)⁻¹) • (MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin a) K)) :=
    hasWtCDegLe_smul _ (hasWtCDegLe_X ⟨0, by omega⟩)
  have hpow := hasWtCDegLe_pow hb (n + 1)
  have hmul := hasWtCDegLe_mul (hasWtCDegLe_smul (((n.factorial : ℕ) : K)⁻¹) hAn)
    (hasWtCDegLe_smul (algebraMap ℚ K ((n + 1 : ℕ) : ℚ)⁻¹) hpow)
  have hwt : 2 * a - n + (n + 1) * 1 = 2 * a + 1 := by omega
  rw [hwt, mul_zero, add_zero] at hmul
  rw [show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; rfl,
    IsScalarTower.algebraMap_apply ℚ K (MvPolynomial (Fin a) K), ← Algebra.smul_def]
  exact hmul

/-- **Existence half of Lemma 4.3**: `T_map (Phi_sol K a ha) (Psi_sol K a ha) = x^{2a+1}`. -/
theorem T_map_sol {a : ℕ} (ha : 2 ≤ a) :
    T_map K (by omega) (Phi_sol K a (by omega)) (Psi_sol K a (by omega)) =
      (MvPolynomial.C Polynomial.X) ^ (2 * a + 1) := by
  have ha1 : 1 ≤ a := by omega
  rw [T_map_eq_K_op K ha1 (B_centered_Psi_sol K ha1) (A_centered_Phi_sol K ha1)]
  exact K_op_H_sol K ha1

/-! ### Denominator control over `ℚ` (`CoeffsInDenomLe (2 * a + 1)`) -/

private theorem coeff_mem_denomLe_of_coeffsInDenomLe {σ : Type*} {N : ℕ} {f : MvPolynomial σ ℚ}
    (hf : CoeffsInDenomLe N f) (m : σ →₀ ℕ) : f.coeff m ∈ DenomLe N := by
  have h := congrArg (fun p : MvPolynomial σ ℚ => p.coeff m) (map_subtype_liftDenomLe f hf)
  rw [MvPolynomial.coeff_map] at h
  rw [← h]
  exact ((liftDenomLe f hf).coeff m).property

private theorem coeffsInDenomLe_monomial {σ : Type*} {N : ℕ} (d : σ →₀ ℕ) {q : ℚ}
    (hq : q ∈ DenomLe N) : CoeffsInDenomLe N (MvPolynomial.monomial d q) := by
  rw [MvPolynomial.monomial_eq]
  refine coeffsInDenomLe_mul (coeffsInDenomLe_C hq) ?_
  induction d using Finsupp.induction_linear with
  | zero => simpa using coeffsInDenomLe_one N
  | add d₁ d₂ ih₁ ih₂ =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    exact coeffsInDenomLe_mul ih₁ ih₂
  | single i n =>
    rw [Finsupp.prod_single_index (h := fun i e => (MvPolynomial.X i : MvPolynomial σ ℚ) ^ e)
      (pow_zero _)]
    exact coeffsInDenomLe_pow (coeffsInDenomLe_X N i) n

private theorem coeffsInDenomLe_centeredToMonicPoly {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    CoeffsInDenomLe (2 * a + 1) ((centeredToMonicPoly ℚ a ha).coeff k) := by
  rw [centeredToMonicPoly_def, centeredStatePoly_def, Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.sum_comp, Polynomial.coeff_add, poly_coeff_sum]
  let h : MvPolynomial (Fin a) ℚ := MvPolynomial.X ⟨0, by omega⟩
  refine coeffsInDenomLe_add ?_ (coeffsInDenomLe_sum Finset.univ fun j _ => ?_)
  · rw [sub_eq_add_neg, add_pow, poly_coeff_sum]
    refine coeffsInDenomLe_sum _ fun m _ => ?_
    rw [← map_neg Polynomial.C, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
      show Polynomial.X ^ m * Polynomial.C ((-h) ^ (a - m)) *
          Polynomial.C (a.choose m : MvPolynomial (Fin a) ℚ) =
        Polynomial.C ((a.choose m : ℚ) • (-h) ^ (a - m)) * Polynomial.X ^ m by
          simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact coeffsInDenomLe_smul (natCast_mem_denomLe _ _)
        (coeffsInDenomLe_pow (coeffsInDenomLe_neg (coeffsInDenomLe_X _ _)) _)
    · exact coeffsInDenomLe_zero _
  · split_ifs
    · simp [coeffsInDenomLe_zero]
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        sub_eq_add_neg, add_pow, Finset.mul_sum, poly_coeff_sum]
      refine coeffsInDenomLe_sum _ fun m _ => ?_
      rw [← map_neg Polynomial.C, ← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.C (MvPolynomial.X j) *
            (Polynomial.X ^ m * Polynomial.C ((-h) ^ (a - 1 - j.1 - m)) *
              Polynomial.C ((a - 1 - j.1).choose m : MvPolynomial (Fin a) ℚ)) =
          Polynomial.C (((a - 1 - j.1).choose m : ℚ) •
            (MvPolynomial.X j * (-h) ^ (a - 1 - j.1 - m))) * Polynomial.X ^ m by
            simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact coeffsInDenomLe_smul (natCast_mem_denomLe _ _)
          (coeffsInDenomLe_mul (coeffsInDenomLe_X _ _)
            (coeffsInDenomLe_pow (coeffsInDenomLe_neg (coeffsInDenomLe_X _ _)) _))
      · exact coeffsInDenomLe_zero _

theorem coeffsInDenomLe_Q_centered {a : ℕ} (ha : 2 ≤ a) :
    CoeffsInDenomLe (2 * a + 1) (Q_centered ℚ a (by omega)) := by
  have ha1 : 1 ≤ a := by omega
  rw [Q_centered_eq_Q_val, Q_val_def]
  let h : MvPolynomial (Fin a) ℚ := MvPolynomial.X ⟨0, by omega⟩
  have h2inv : (2⁻¹ : ℚ) ∈ DenomLe (2 * a + 1) := by
    simpa using natCast_inv_mem_denomLe (N := 2 * a + 1) (n := 2) (by omega)
  have hhalf : CoeffsInDenomLe (2 * a + 1) (algebraMap ℚ (MvPolynomial (Fin a) ℚ) 2⁻¹ * h) := by
    rw [← Algebra.smul_def]; exact coeffsInDenomLe_smul h2inv (coeffsInDenomLe_X _ _)
  have hP_sum : centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a =
      ∑ k ∈ Finset.range (a + 1),
        Polynomial.C ((centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a).coeff k) *
          Polynomial.X ^ k := by
    refine poly_ext fun m => ?_
    rw [poly_coeff_sum]
    by_cases hlt : m < a + 1
    · rw [Finset.sum_eq_single m]
      · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
      · intro k _ hkm; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hkm)]
      · intro hm; exact absurd (Finset.mem_range.mpr hlt) hm
    · have h0 : ∑ k ∈ Finset.range (a + 1),
          (Polynomial.C ((centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a).coeff k) *
            Polynomial.X ^ k).coeff m = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (by rw [Finset.mem_range] at hk; omega)]
      rw [h0, Polynomial.coeff_add,
        (isMonicDeg_iff.mp (isMonicDeg_centeredToMonicPoly ℚ a ha1)).2 m (by omega),
        Polynomial.coeff_X_pow, ite_eq_right (by omega), add_zero]
  have hcoeff : ∀ k, CoeffsInDenomLe (2 * a + 1)
      ((centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a).coeff k) := fun k => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    refine coeffsInDenomLe_add (coeffsInDenomLe_centeredToMonicPoly ha1 k) ?_
    split_ifs
    · exact coeffsInDenomLe_one _
    · exact coeffsInDenomLe_zero _
  refine coeffsInDenomLe_sub ?_ ?_
  · refine coeffsInDenomLe_pow ?_ 2
    rw [hP_sum, eval_finset_sum]
    refine coeffsInDenomLe_sum _ fun k _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact coeffsInDenomLe_mul (hcoeff k) (coeffsInDenomLe_pow hhalf k)
  · rw [← Algebra.smul_def]
    refine coeffsInDenomLe_smul (by
      simpa using natCast_mem_denomLe (2 * a + 1) (4 * a)) ?_
    rw [hP_sum, Finset.mul_sum, defInt_sum]
    refine coeffsInDenomLe_sum _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hXmul : (Polynomial.X : Polynomial (MvPolynomial (Fin a) ℚ)) ^ (a - 1) *
        (Polynomial.C ((centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a).coeff k) *
          Polynomial.X ^ k) =
        Polynomial.C ((centeredToMonicPoly ℚ a ha1 + Polynomial.X ^ a).coeff k) *
          Polynomial.X ^ (a - 1 + k) := by
      rw [pow_add]; ring
    rw [hXmul, defInt_C_mul, defInt_X_pow, zero_pow (by omega), sub_zero]
    refine coeffsInDenomLe_mul (hcoeff k) ?_
    rw [← Algebra.smul_def,
      show ((a - 1 + k : ℕ) + 1 : ℚ) = ((a - 1 + k + 1 : ℕ) : ℚ) by push_cast; rfl]
    exact coeffsInDenomLe_smul
      (natCast_inv_mem_denomLe (N := 2 * a + 1) (n := a - 1 + k + 1) (by omega))
      (coeffsInDenomLe_pow hhalf _)

theorem coeffsInDenomLe_Psi_sol {a : ℕ} (ha : 2 ≤ a) :
    CoeffsInDenomLe (2 * a + 1) (Psi_sol ℚ a (by omega)) := by
  have ha1 : 1 ≤ a := by omega
  unfold Psi_sol intH
  have hH_wt : HasWtCDegLe (2 * a) 2 (H_sol ℚ a ha1) := by
    rw [H_sol_def]; exact hasWtCDegLe_smul _ (hasWtCDegLe_Q_centered ℚ ha1)
  have hH_den : CoeffsInDenomLe (2 * a + 1) (H_sol ℚ a ha1) := by
    rw [H_sol_def]
    exact coeffsInDenomLe_smul (intCast_mem_denomLe _ _) (coeffsInDenomLe_Q_centered ha)
  refine coeffsInDenomLe_sum _ fun d hd => ?_
  have hle : d ⟨0, by omega⟩ + 1 ≤ 2 * a + 1 := by
    have hwt := (hH_wt d hd).1
    have h1 : d ⟨0, by omega⟩ ≤ wtDeg d := by
      unfold wtDeg
      have := Finset.single_le_sum (f := fun i : Fin a => (i.1 + 1) * d i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
      simpa using this
    omega
  exact coeffsInDenomLe_monomial _
    (Subring.mul_mem _ (natCast_inv_mem_denomLe hle)
      (coeff_mem_denomLe_of_coeffsInDenomLe hH_den d))

private theorem coeffsInDenomLe_A_centered {a N : ℕ} (ha : 1 ≤ a) {f : MvPolynomial (Fin a) ℚ}
    (hf : CoeffsInDenomLe N f) : CoeffsInDenomLe N (A_centered ℚ a ha f) := by
  have hgen : ∀ i : Fin a, CoeffsInDenomLe N (A_centered ℚ a ha (MvPolynomial.X i)) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi, A_centered_h]
      exact coeffsInDenomLe_C (by simp)
    · rw [A_centered_X_pos ℚ a ha i (by omega)]
      refine coeffsInDenomLe_add ?_ ?_
      · split_ifs
        · rw [neg_smul]
          exact coeffsInDenomLe_neg (coeffsInDenomLe_smul (natCast_mem_denomLe N _)
            (coeffsInDenomLe_X N _))
        · exact coeffsInDenomLe_zero N
      · exact coeffsInDenomLe_smul (natCast_mem_denomLe N _)
          (coeffsInDenomLe_pow (coeffsInDenomLe_X N _) _)
  have hmon : ∀ d : Fin a →₀ ℕ,
      CoeffsInDenomLe N (A_centered ℚ a ha (MvPolynomial.monomial d (1 : ℚ))) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      rw [show MvPolynomial.monomial (0 : Fin a →₀ ℕ) (1 : ℚ) = 1 by simp,
        (A_centered ℚ a ha).map_one_eq_zero]
      exact coeffsInDenomLe_zero N
    | add d₁ d₂ ih₁ ih₂ =>
      rw [show MvPolynomial.monomial (d₁ + d₂) (1 : ℚ) =
        MvPolynomial.monomial d₁ (1 : ℚ) * MvPolynomial.monomial d₂ (1 : ℚ) by
          rw [MvPolynomial.monomial_mul_monomial, mul_one], (A_centered ℚ a ha).leibniz,
        smul_eq_mul, smul_eq_mul]
      have hmd : ∀ e : Fin a →₀ ℕ, CoeffsInDenomLe N (MvPolynomial.monomial e (1 : ℚ)) :=
        fun e => coeffsInDenomLe_monomial e (Subring.one_mem _)
      exact coeffsInDenomLe_add (coeffsInDenomLe_mul (hmd d₁) ih₂)
        (coeffsInDenomLe_mul (hmd d₂) ih₁)
    | single i n =>
      rw [MvPolynomial.X_pow_eq_monomial.symm, Derivation.leibniz_pow, smul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ]
      exact coeffsInDenomLe_smul (natCast_mem_denomLe N n)
        (coeffsInDenomLe_mul (coeffsInDenomLe_pow (coeffsInDenomLe_X N i) _) (hgen i))
  rw [f.as_sum, map_sum]
  refine coeffsInDenomLe_sum _ fun d _ => ?_
  rw [show MvPolynomial.monomial d (f.coeff d) = f.coeff d • MvPolynomial.monomial d (1 : ℚ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], (A_centered ℚ a ha).map_smul]
  exact coeffsInDenomLe_smul (coeff_mem_denomLe_of_coeffsInDenomLe hf d) (hmon d)

theorem coeffsInDenomLe_Phi_sol {a : ℕ} (ha : 2 ≤ a) :
    CoeffsInDenomLe (2 * a + 1) (Phi_sol ℚ a (by omega)) := by
  have ha1 : 1 ≤ a := by omega
  unfold Phi_sol
  have hH_wt : HasWtCDegLe (2 * a) 2 (H_sol ℚ a ha1) := by
    rw [H_sol_def]; exact hasWtCDegLe_smul _ (hasWtCDegLe_Q_centered ℚ ha1)
  have hH_den : CoeffsInDenomLe (2 * a + 1) (H_sol ℚ a ha1) := by
    rw [H_sol_def]
    exact coeffsInDenomLe_smul (intCast_mem_denomLe _ _) (coeffsInDenomLe_Q_centered ha)
  have hN : ((A_centered ℚ a ha1).toLinearMap ^ (2 * a + 1)) (H_sol ℚ a ha1) = 0 :=
    (hasWtCDegLe_A_centered_pow ℚ ha1 hH_wt (2 * a + 1)).1 (by omega)
  have hApow_den : ∀ n, CoeffsInDenomLe (2 * a + 1)
      (((A_centered ℚ a ha1).toLinearMap ^ n) (H_sol ℚ a ha1)) := by
    intro n
    induction n with
    | zero => simpa using hH_den
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact coeffsInDenomLe_A_centered ha1 ih
  have h3inv : (3⁻¹ : ℚ) ∈ DenomLe (2 * a + 1) := by
    simpa using natCast_inv_mem_denomLe (N := 2 * a + 1) (n := 3) (by omega)
  have hb_den : CoeffsInDenomLe (2 * a + 1)
      (((3 : ℚ)⁻¹) • (MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin a) ℚ)) :=
    coeffsInDenomLe_smul h3inv (coeffsInDenomLe_X _ _)
  have hfac_inv : ∀ n ≤ 2 * a, ((n.factorial : ℚ)⁻¹) ∈ DenomLe (2 * a + 1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      exact Subring.mul_mem _ (natCast_inv_mem_denomLe (by omega)) (ih (by omega))
  rw [expDerivPoly_eq_sum _ _ hN, defInt_sum]
  refine coeffsInDenomLe_sum _ fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [← Polynomial.C_mul_X_pow_eq_monomial, defInt_C_mul, defInt_X_pow,
    zero_pow (Nat.succ_ne_zero n), sub_zero]
  refine coeffsInDenomLe_mul (coeffsInDenomLe_smul (hfac_inv n (by omega)) (hApow_den n)) ?_
  rw [← Algebra.smul_def, show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; rfl]
  exact coeffsInDenomLe_smul (natCast_inv_mem_denomLe (N := 2 * a + 1) (n := n + 1) (by omega))
    (coeffsInDenomLe_pow hb_den _)

/-- Transporting centered-coordinate `DenomLe (2*a + 1)` polynomials to `y`-coordinates preserves
`CoeffsInDenomLe (2 * a + 1)`. -/
theorem coeffsInDenomLe_centeredEquiv_symm {a : ℕ} (ha : 2 ≤ a) {f : MvPolynomial (Fin a) ℚ}
    (hf : CoeffsInDenomLe (2 * a + 1) f) :
    CoeffsInDenomLe (2 * a + 1) ((centeredEquiv ℚ a (by omega)).symm f) := by
  rw [centeredEquiv_symm_apply, centeredToYHom_def]
  refine coeffsInDenomLe_aeval hf fun j => ?_
  split_ifs with hj0
  · rw [neg_smul]
    exact coeffsInDenomLe_neg (coeffsInDenomLe_smul
      (natCast_inv_mem_denomLe (N := 2 * a + 1) (n := a) (by omega)) (coeffsInDenomLe_X _ _))
  · let hOfY : MvPolynomial (Fin a) ℚ := -((a : ℚ)⁻¹) • MvPolynomial.X ⟨0, by omega⟩
    have hh_den : CoeffsInDenomLe (2 * a + 1) hOfY := by
      dsimp only [hOfY]; rw [neg_smul]
      exact coeffsInDenomLe_neg (coeffsInDenomLe_smul
        (natCast_inv_mem_denomLe (N := 2 * a + 1) (n := a) (by omega)) (coeffsInDenomLe_X _ _))
    rw [monicStatePoly_def, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.sum_comp, Polynomial.coeff_add, poly_coeff_sum]
    refine coeffsInDenomLe_add ?_ (coeffsInDenomLe_sum Finset.univ fun k _ => ?_)
    · rw [add_pow, poly_coeff_sum]
      refine coeffsInDenomLe_sum _ fun m _ => ?_
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.X ^ m * Polynomial.C (hOfY ^ (a - m)) *
            Polynomial.C (a.choose m : MvPolynomial (Fin a) ℚ) =
          Polynomial.C ((a.choose m : ℚ) • hOfY ^ (a - m)) * Polynomial.X ^ m by
            simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact coeffsInDenomLe_smul (natCast_mem_denomLe _ _) (coeffsInDenomLe_pow hh_den _)
      · exact coeffsInDenomLe_zero _
    · rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        add_pow, Finset.mul_sum, poly_coeff_sum]
      refine coeffsInDenomLe_sum _ fun m _ => ?_
      rw [← Polynomial.C_pow, ← map_natCast Polynomial.C,
        show Polynomial.C (MvPolynomial.X k) *
            (Polynomial.X ^ m * Polynomial.C (hOfY ^ (a - 1 - k.1 - m)) *
              Polynomial.C ((a - 1 - k.1).choose m : MvPolynomial (Fin a) ℚ)) =
          Polynomial.C (((a - 1 - k.1).choose m : ℚ) •
            (MvPolynomial.X k * hOfY ^ (a - 1 - k.1 - m))) * Polynomial.X ^ m by
            simp only [Algebra.smul_def, map_mul, map_natCast]; ring,
        Polynomial.coeff_C_mul_X_pow]
      split_ifs
      · exact coeffsInDenomLe_smul (natCast_mem_denomLe _ _)
          (coeffsInDenomLe_mul (coeffsInDenomLe_X _ _) (coeffsInDenomLe_pow hh_den _))
      · exact coeffsInDenomLe_zero _

theorem coeffsInDenomLe_Phi_sol_y {a : ℕ} (ha : 2 ≤ a) :
    CoeffsInDenomLe (2 * a + 1) ((centeredEquiv ℚ a (by omega)).symm (Phi_sol ℚ a (by omega))) :=
  coeffsInDenomLe_centeredEquiv_symm ha (coeffsInDenomLe_Phi_sol ha)

theorem coeffsInDenomLe_Psi_sol_y {a : ℕ} (ha : 2 ≤ a) :
    CoeffsInDenomLe (2 * a + 1) ((centeredEquiv ℚ a (by omega)).symm (Psi_sol ℚ a (by omega))) :=
  coeffsInDenomLe_centeredEquiv_symm ha (coeffsInDenomLe_Psi_sol ha)

end TransgressionPotentials

end Papers.arxiv_2609_18692
