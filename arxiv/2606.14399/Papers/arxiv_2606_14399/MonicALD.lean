module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid E. Kędzierski., Piotr Krasoń,
   "Duality for t- modules: The Difficult Cases", arXiv:2606.14399,
   https://arxiv.org/abs/2606.14399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14399.Defs
public import Papers.arxiv_2606_14399.DoubleDual
public import Papers.arxiv_2606_14399.ExplicitDual
public import Papers.arxiv_2606_14399.DoubleDualReps

/-!
# Explicit ALD Witnesses, Monic Telescoping, and Observations (a)–(b)

This module proves the monic ALD theorem (`DDC.tex:1420-1498`), explicit ALD isomorphism
polynomials `aldWitnessPoly`, telescoping identities in Cases 1–2 (`monic_case1_telescoping`,
`monic_case2_telescoping`), Section 6 observations (a)–(b), and the corrected Remark 2 witness
formula (`obs_a_aldWitnessPoly_indep`, `obs_b_aldWitnessPoly_step`) of `arXiv:2606.14399`.

## Main declarations

* `Papers.arxiv_2606_14399.aldWitnessPoly`
* `Papers.arxiv_2606_14399.monic_case1_telescoping`,
  `Papers.arxiv_2606_14399.monic_case2_telescoping`,
  `Papers.arxiv_2606_14399.inDerIn_dblDualBideriv_dualBideriv_monic`
* `Papers.arxiv_2606_14399.obs_a_aldWitnessPoly_indep`,
  `Papers.arxiv_2606_14399.obs_b_aldWitnessPoly_step`

## Source correspondence

* `DDC.tex:900-912, 1420-1498, 1689-1730`: `aldWitnessPoly`, `monic_case1_telescoping`,
  `monic_case2_telescoping`, `inDerIn_dblDualBideriv_dualBideriv_monic`,
  `obs_a_aldWitnessPoly_indep`, `obs_b_aldWitnessPoly_step`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Explicit ALD Polynomial Witnesses, Telescoping, and Observations (a)–(b) -/

section MonicALD

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext {R : Type w} [CommRing R] [Algebra F R] {p q : FrobeniusSkewPoly F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h

private lemma coeff_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]

private lemma coeff_rank_of_isMonic {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.atT.coeff ψ.rank = 1 := by
  rw [DrinfeldModule.rank_def, ← leadingCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]

private lemma skew_poly_sum_Icc {p : FrobeniusSkewPoly F K} (hp0 : diffConstAlgHom F K p = 0) :
    ∑ m ∈ Finset.Icc 1 p.natDegree, C (p.coeff m) * X ^ m = p := by
  refine fsp_ext fun n ↦ ?_
  rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]; split_ifs with hn
  · rfl
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [← diffConstAlgHom_eq_coeff_zero, hp0]
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma drinfeld_atT_sum_Icc {θ : K} (ψ : DrinfeldModule F K θ) :
    ψ.atT = C θ + ∑ i ∈ Finset.Icc 1 ψ.rank, C (ψ.atT.coeff i) * X ^ i := by
  refine fsp_ext fun n ↦ ?_
  rw [coeff_add, coeff_C, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow, eq_comm (a := n)]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [← diffConstAlgHom_eq_coeff_zero, ψ.diffConst_eq]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hn0), zero_add]; split_ifs with hn
    · rfl
    · exact coeff_eq_zero_of_natDegree_lt (show ψ.atT.natDegree < n by rw [← ψ.rank_def]; omega)

private lemma C_mul_X_pow_mul_C_mul_X_pow {L : Type w} [Field L] [Algebra F L] (a b : L)
    (k m : ℕ) : (C a * (X : FrobeniusSkewPoly F L) ^ k) * (C b * X ^ m) =
      C (a * frobPow F L k b) * X ^ (k + m) := by
  rw [mul_assoc, ← mul_assoc (X ^ k), tau_pow_mul_C, mul_assoc (C _), ← pow_add, ← mul_assoc,
    ← C_mul]

private lemma inDerIn_add {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {δ₁ δ₂ : FrobeniusSkewPoly F K}
    (h₁ : InDerIn ψ₁ ψ₂ δ₁) (h₂ : InDerIn ψ₁ ψ₂ δ₂) : InDerIn ψ₁ ψ₂ (δ₁ + δ₂) := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ₁).mp h₁ with ⟨u₁, hu₁⟩
  rcases (inDerIn_iff ψ₁ ψ₂ δ₂).mp h₂ with ⟨u₂, hu₂⟩
  exact (inDerIn_iff ψ₁ ψ₂ _).mpr ⟨u₁ + u₂, by rw [hu₁, hu₂, add_mul, mul_add]; abel⟩

private lemma inDerIn_sum {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ} {ι : Type*} (s : Finset ι)
    (g : ι → FrobeniusSkewPoly F K) (hg : ∀ x ∈ s, InDerIn ψ₁ ψ₂ (g x)) :
    InDerIn ψ₁ ψ₂ (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inDerIn_iff ψ₁ ψ₂ 0).mpr ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inDerIn_add (hg a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))

/-- Explicit ALD isomorphism polynomial `u(ψ₁, ψ₂, d, h)` implementing the congruence
`(\delta^\vee)^\vee - \delta = u \psi_2 - \psi_1 u` in the range `h ≤ 3 (r₂ - 1)`
(`DDC.tex:900-912, 1689-1730`, omitting the spurious `l = r₂ - 1` term from Remark 2). -/
def aldWitnessPoly {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K) (h : ℕ) :
    FrobeniusSkewPoly F K :=
  if h < ψ₂.rank then 0
  else if h ≤ 2 * (ψ₂.rank - 1) then
    ∑ l ∈ Finset.range (h - ψ₂.rank + 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l
  else
    ∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l +
      ∑ l ∈ Finset.range (explicitM ψ₂.rank h 2 + 1),
        ((∑ i ∈ Finset.Icc 1 ψ₁.rank,
            C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d h 2 l)) * X ^ (l + i - 1)) +
          C (xiTwoRoot ψ₂ d h l) * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
            C (if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
              X ^ (j + l - 1))

theorem aldWitnessPoly_of_lt {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ}
    (hh : h < ψ₂.rank) : aldWitnessPoly ψ₁ ψ₂ d h = 0 := by
  simp [aldWitnessPoly, hh]

theorem aldWitnessPoly_case1 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ}
    (hh1 : ψ₂.rank ≤ h) (hh2 : h ≤ 2 * (ψ₂.rank - 1)) :
    aldWitnessPoly ψ₁ ψ₂ d h =
      ∑ l ∈ Finset.range (h - ψ₂.rank + 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l := by
  rw [aldWitnessPoly]; split_ifs <;> first | omega | rfl

theorem aldWitnessPoly_case2 {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ) (d : K) {h : ℕ}
    (hr₂ : 2 ≤ ψ₂.rank) (hh : 2 * ψ₂.rank - 1 ≤ h) :
    aldWitnessPoly ψ₁ ψ₂ d h =
      ∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l +
        ∑ l ∈ Finset.range (explicitM ψ₂.rank h 2 + 1),
          ((∑ i ∈ Finset.Icc 1 ψ₁.rank,
              C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d h 2 l)) * X ^ (l + i - 1)) +
            C (xiTwoRoot ψ₂ d h l) * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank,
              C (if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)) *
                X ^ (j + l - 1)) := by
  rw [aldWitnessPoly]; split_ifs <;> first | omega | rfl

private lemma sum_Icc_erase_left {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    (∑ l ∈ (Finset.Icc a b).erase a, f l) = ∑ k ∈ Finset.Icc 1 (b - a), f (a + k) :=
  Finset.sum_bij (fun l _ ↦ l - a)
    (fun l hl ↦ by
      have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2
      have hne := (Finset.mem_erase.mp hl).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h₁ := Finset.mem_Icc.mp (Finset.mem_erase.mp hl₁).2
      have h₂ := Finset.mem_Icc.mp (Finset.mem_erase.mp hl₂).2; omega)
    (fun k hk ↦ ⟨a + k, Finset.mem_erase.mpr ⟨by
      have := Finset.mem_Icc.mp hk; omega, Finset.mem_Icc.mpr ⟨by
        have := Finset.mem_Icc.mp hk; omega, by
        have := Finset.mem_Icc.mp hk; omega⟩⟩, by omega⟩)
    (fun l hl ↦ by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2
      rw [show a + (l - a) = l by omega])

/-- Telescoping identity in Case 1 (`r₂ ≤ h ≤ 2(r₂ - 1)`, `DDC.tex:1426-1448`). -/
theorem monic_case1_telescoping {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    (d : K) {h : ℕ} (hh1 : ψ₂.rank ≤ h) (hh2 : h ≤ 2 * (ψ₂.rank - 1)) (hh₁ : h < ψ₁.rank) :
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) - C d * X ^ h =
      (aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d h) := by
  set s := h - ψ₂.rank
  have hs_lt : s < ψ₂.rank - 1 := by omega
  have hD : explicitDualDeg ψ₂.rank h = 2 := by
    rw [explicitDualDeg_eq_of_le (by omega) hh1,
      show h - 1 = (ψ₂.rank - 1) * 1 + (h - ψ₂.rank) by omega,
      Nat.mul_add_div (by omega : 0 < ψ₂.rank - 1), Nat.div_eq_of_lt (by omega)]
  have hM1 : explicitM ψ₂.rank h 1 = s := by simp [explicitM_def, s]
  have hdual : dualBideriv ψ₁ ψ₂ (C d * X ^ h) = ∑ l ∈ Finset.range (s + 1),
      lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l (xiCoeff ψ₂ d h 1 l)) := by
    rw [dualBideriv_eq_sum_deltaKL ψ₁ ψ₂ hψ₁ hψ₂ (by omega) hh1 hh₁ d, hD, hM1]; simp
  have hdbl : dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) -
      ((aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d h)) =
      -(∑ l ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (l + 1),
        C (xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) *
          X ^ (ψ₂.rank + j)) := by
    rw [hdual, dblDualBideriv_sum, aldWitnessPoly_case1 ψ₁ ψ₂ d hh1 hh2, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' : l < ψ₂.rank - 1 := (Finset.mem_range.mp hl).trans_le hs_lt
    have hlem := lem_straszny_one ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl' (xiCoeff ψ₂ d h 1 l)
    rw [sub_eq_iff_eq_add.mp hlem]; abel
  suffices hrem : -(∑ l ∈ Finset.range (s + 1), ∑ j ∈ Finset.range (l + 1),
      C (xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) *
        X ^ (ψ₂.rank + j)) = C d * X ^ h by
    conv_lhs => rhs; rw [← hdbl.trans hrem]
    abel
  refine fsp_ext fun n ↦ ?_
  rw [coeff_neg, finsetSum_coeff, coeff_C_mul_X_pow]
  simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hrange : ψ₂.rank ≤ n ∧ n ≤ h
  · set j := n - ψ₂.rank
    have hj_le : j ≤ s := by omega
    have hsum_j : (∑ l ∈ Finset.range (s + 1), ∑ i ∈ Finset.range (l + 1),
        if n = ψ₂.rank + i then xiCoeff ψ₂ d h 1 l *
          frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + i)) else 0) =
        ∑ l ∈ Finset.Icc j s,
          xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j)) := by
      have hinner : ∀ l ∈ Finset.range (s + 1), (∑ i ∈ Finset.range (l + 1),
          if n = ψ₂.rank + i then xiCoeff ψ₂ d h 1 l *
            frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + i)) else 0) =
          if j ≤ l then xiCoeff ψ₂ d h 1 l *
            frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j)) else 0 := fun l _ ↦ by
        split_ifs with hjl
        · rw [Finset.sum_eq_single j (fun i _ hi ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega)
            (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
          simp [show n = ψ₂.rank + j by omega]
        · exact Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h0 ↦ by
            rw [Finset.mem_range] at hi; omega
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext l; simp; omega) fun _ _ ↦ rfl
    rw [hsum_j]
    rcases eq_or_lt_of_le hj_le with hj_eq | hj_lt
    · rw [hj_eq, Finset.Icc_self, Finset.sum_singleton, show ψ₂.rank - s + s = ψ₂.rank by omega,
        coeff_rank_of_isMonic hψ₂, map_one, mul_one, ← hM1, xiCoeff_eq_top_one ψ₂ d hr₂ hh1,
        neg_neg, ite_eq_left_iff.mpr (fun h0 ↦ by omega)]
    · have hneq : n ≠ h := by omega
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hneq), neg_eq_zero,
        ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hj_lt.le⟩),
        show ψ₂.rank - j + j = ψ₂.rank by omega, coeff_rank_of_isMonic hψ₂, map_one, mul_one,
        sum_Icc_erase_left]
      have hcongr : (∑ k ∈ Finset.Icc 1 (s - j), xiCoeff ψ₂ d h 1 (j + k) *
          frobPow F K (j + k) (ψ₂.atT.coeff (ψ₂.rank - (j + k) + j))) =
          ∑ k ∈ Finset.Icc 1 (s - j),
            xiCoeff ψ₂ d h 1 (j + k) * frobPow F K (j + k) (ψ₂.atT.coeff (ψ₂.rank - k)) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_Icc.mp hk
          rw [show ψ₂.rank - (j + k) + j = ψ₂.rank - k by omega]
      rw [hcongr, xiCoeff_eq_mid ψ₂ d hr₂ hh1 le_rfl (by rw [hM1]; exact hj_lt)
        (by rw [hM1]; omega), hM1]
      simp
  · have hnh : n ≠ h := by omega
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnh), neg_eq_zero]
    exact Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hl hj; exact ite_eq_right_iff.mpr fun h0 ↦ by omega

private lemma sum_C_mul_right {L : Type w} [Field L] [Algebra F L] {ι : Type*} (s : Finset ι)
    (a : ι → L) (b : L) (k : ℕ) :
    (∑ i ∈ s, C (a i * b) * (X : FrobeniusSkewPoly F L) ^ k) =
      C ((∑ i ∈ s, a i) * b) * X ^ k := by
  rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_mul]

private lemma sum_xiTwoRoot_col {θ : K} (ψ₂ : DrinfeldModule F K θ) (d : K) (hr₂ : 2 ≤ ψ₂.rank)
    {h u : ℕ} (hh1 : 2 * ψ₂.rank - 1 ≤ h) (hu : u ≤ explicitM ψ₂.rank h 2) :
    ∑ l ∈ Finset.Icc u (explicitM ψ₂.rank h 2),
      xiTwoRoot ψ₂ d h l *
        (if ψ₂.rank + u - l = ψ₂.rank then (1 : K) else
          frobPow F K (l - 1) (ψ₂.atT.coeff (ψ₂.rank + u - l))) =
      xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) := by
  set M₂ := explicitM ψ₂.rank h 2
  have hh : ψ₂.rank ≤ h := by omega
  rcases eq_or_lt_of_le hu with rfl | hlt
  · rw [Finset.Icc_self, Finset.sum_singleton, show ψ₂.rank + M₂ - M₂ = ψ₂.rank by omega]
    simp only [↓reduceIte]
    rw [mul_one, xiTwoRoot_eq_top ψ₂ d hr₂ hh]; dsimp only [M₂]
    simp only [explicitM_def]; congr 1; omega
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hlt.le⟩),
      show ψ₂.rank + u - u = ψ₂.rank by omega]
    simp only [↓reduceIte]
    rw [mul_one, xiTwoRoot_eq_mid ψ₂ d hr₂ hh hlt, sum_Icc_erase_left]
    have hcongr : (∑ j ∈ Finset.Icc 1 (M₂ - u), xiTwoRoot ψ₂ d h (u + j) *
        (if ψ₂.rank + u - (u + j) = ψ₂.rank then (1 : K) else
          frobPow F K (u + j - 1) (ψ₂.atT.coeff (ψ₂.rank + u - (u + j))))) =
        ∑ j ∈ Finset.Icc 1 (M₂ - u), xiTwoRoot ψ₂ d h (u + j) *
          frobPow F K (u + j - 1) (ψ₂.atT.coeff (ψ₂.rank - j)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega),
          show ψ₂.rank + u - (u + j) = ψ₂.rank - j by omega]
    rw [hcongr, show u + ψ₂.rank - 1 = ψ₂.rank + u - 1 by omega]; ring

/-- Telescoping identity in Case 2 (`2r₂ - 1 ≤ h ≤ 3(r₂ - 1)`, `DDC.tex:1452-1498`). -/
theorem monic_case2_telescoping {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    (d : K) {h : ℕ} (hh1 : 2 * ψ₂.rank - 1 ≤ h) (hh2 : h ≤ 3 * (ψ₂.rank - 1))
    (hh₁ : h < ψ₁.rank) :
    dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) - C d * X ^ h =
      (aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d h) := by
  set s := h - ψ₂.rank; set M₂ := explicitM ψ₂.rank h 2
  have hh_ge : ψ₂.rank ≤ h := by omega
  have hM1 : explicitM ψ₂.rank h 1 = s := by simp [explicitM_def, s]
  have hM2_le : M₂ ≤ ψ₂.rank - 2 := by simp [M₂, explicitM_def]; omega
  have hD : explicitDualDeg ψ₂.rank h = 3 := by
    rw [explicitDualDeg_eq_of_le hr₂ hh_ge,
      show h - 1 = (ψ₂.rank - 1) * 2 + (h - 1 - 2 * (ψ₂.rank - 1)) by omega,
      Nat.mul_add_div (by omega : 0 < ψ₂.rank - 1),
      Nat.div_eq_of_lt (show h - 1 - 2 * (ψ₂.rank - 1) < ψ₂.rank - 1 by omega), add_zero]
  let g : ℕ → ℕ → K := fun l j ↦
    if j = ψ₂.rank then 1 else frobPow F K (l - 1) (ψ₂.atT.coeff j)
  let V : ℕ → FrobeniusSkewPoly F K := fun l ↦
    C (xiTwoRoot ψ₂ d h l) * ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank, C (g l j) * X ^ (j + l - 1)
  let U : ℕ → FrobeniusSkewPoly F K := fun l ↦
    ∑ i ∈ Finset.Icc 1 ψ₁.rank,
      C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d h 2 l)) * X ^ (l + i - 1)
  have hdual : dualBideriv ψ₁ ψ₂ (C d * X ^ h) =
      (∑ l ∈ Finset.range (ψ₂.rank - 1),
        lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l (xiCoeff ψ₂ d h 1 l))) +
      lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1))) +
      ∑ l ∈ Finset.range (M₂ + 1),
        lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l (xiCoeff ψ₂ d h 2 l)) := by
    rw [dualBideriv_eq_sum_deltaKL ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hh_ge hh₁ d, hD, show 3 - 2 = 1 by rfl,
      show 3 - 1 = 2 by rfl, Finset.Icc_self, Finset.sum_singleton]
    conv_lhs =>
      lhs
      rw [show Finset.range ψ₂.rank = Finset.range ((ψ₂.rank - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ]
  have hS1 : (∑ l ∈ Finset.range (ψ₂.rank - 1),
        dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l (xiCoeff ψ₂ d h 1 l)))) -
      ((∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l) * ψ₂.atT -
        ψ₁.atT * ∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l) =
      -(∑ l ∈ Finset.range (ψ₂.rank - 1), ∑ j ∈ Finset.range (l + 1),
        C (xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) *
          X ^ (ψ₂.rank + j)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlem := lem_straszny_one ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr (Finset.mem_range.mp hl) (xiCoeff ψ₂ d h 1 l)
    rw [sub_eq_iff_eq_add.mp hlem]; abel
  have hS2 : (∑ l ∈ Finset.range (M₂ + 1),
        dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l (xiCoeff ψ₂ d h 2 l)))) -
      ((∑ l ∈ Finset.range (M₂ + 1), (U l + V l)) * ψ₂.atT -
        ψ₁.atT * ∑ l ∈ Finset.range (M₂ + 1), (U l + V l)) =
      -(∑ l ∈ Finset.range (M₂ + 1), (V l * ψ₂.atT - C θ * V l)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl1 : l < ψ₂.rank - 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans_lt (by omega)
    have hrt := frobPow_xiTwoRoot ψ₂ d hr₂ (by omega) (by omega)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
    have h2 := lem_straszny_two ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr hl1
      (xiCoeff ψ₂ d h 2 l) (xiTwoRoot ψ₂ d h l) hrt
    dsimp only at h2; rw [sub_neg_eq_add] at h2
    dsimp only [U, V, g]; rw [eq_sub_of_add_eq h2]; abel
  have hT1 : dblDualBideriv ψ₁ ψ₂
      (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)))) =
      C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1) * (frobPow F K (ψ₂.rank - 1) θ - θ)) *
        X ^ (ψ₂.rank - 1) :=
    dblDualBideriv_deltaKL_one_last ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1))
  have hV_exp (l : ℕ) (hl : l ≤ M₂) : V l * ψ₂.atT - C θ * V l =
      (∑ u ∈ Finset.range (l + 1),
        C (xiTwoRoot ψ₂ d h l * g l (ψ₂.rank + u - l) *
          (frobPow F K (ψ₂.rank + u - 1) θ - θ)) * X ^ (ψ₂.rank + u - 1)) +
      ∑ u ∈ Finset.range (l + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank,
        C (xiTwoRoot ψ₂ d h l * g l (ψ₂.rank + u - l) *
          frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k)) * X ^ (ψ₂.rank + u - 1 + k) := by
    have hV_reidx (F' : ℕ → FrobeniusSkewPoly F K) :
        ∑ j ∈ Finset.Icc (ψ₂.rank - l) ψ₂.rank, F' j =
          ∑ u ∈ Finset.range (l + 1), F' (ψ₂.rank + u - l) :=
      Finset.sum_bij (fun j _ ↦ j + l - ψ₂.rank)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun a ha b hb _ ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
        (fun u hu ↦ ⟨ψ₂.rank + u - l, Finset.mem_Icc.mpr (by
          rw [Finset.mem_range] at hu; omega), by rw [Finset.mem_range] at hu; omega⟩)
        (fun j hj ↦ by
          have := Finset.mem_Icc.mp hj; rw [show ψ₂.rank + (j + l - ψ₂.rank) - l = j by omega])
    have hV_sum : V l = ∑ u ∈ Finset.range (l + 1),
        C (xiTwoRoot ψ₂ d h l * g l (ψ₂.rank + u - l)) * X ^ (ψ₂.rank + u - 1) := by
      dsimp only [V]; rw [Finset.mul_sum, hV_reidx]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu; rw [← mul_assoc, ← C_mul, show ψ₂.rank + u - l + l - 1 =
        ψ₂.rank + u - 1 by omega]
    rw [hV_sum]; conv_lhs => rw [drinfeld_atT_sum_Icc ψ₂]
    rw [mul_add, add_sub_right_comm, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mem_range] at hu
      rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul, ← mul_assoc (C θ), ← C_mul,
        mul_comm θ, ← sub_mul, ← map_sub C, ← mul_sub]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mem_range] at hu; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ C_mul_X_pow_mul_C_mul_X_pow _ _ _ _
  have hS2_rem : ∑ l ∈ Finset.range (M₂ + 1), (V l * ψ₂.atT - C θ * V l) =
      (∑ u ∈ Finset.range (M₂ + 1),
        C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * (frobPow F K (ψ₂.rank + u - 1) θ - θ)) *
          X ^ (ψ₂.rank + u - 1)) +
      ∑ u ∈ Finset.range (M₂ + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank,
        C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) *
          frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k)) * X ^ (ψ₂.rank + u - 1 + k) := by
    rw [Finset.sum_congr rfl fun l hl ↦ hV_exp l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
      Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_comm' (t' := Finset.range (M₂ + 1)) (s' := fun u ↦ Finset.Icc u M₂)
        (fun l u ↦ by simp; omega)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ M₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [sum_C_mul_right, sum_xiTwoRoot_col ψ₂ d hr₂ hh1 hu_le]
    · rw [Finset.sum_comm' (t' := Finset.range (M₂ + 1)) (s' := fun u ↦ Finset.Icc u M₂)
        (fun l u ↦ by simp; omega)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu_le : u ≤ M₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_C_mul_right, sum_xiTwoRoot_col ψ₂ d hr₂ hh1 hu_le]
  have hrem_tot : dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C d * X ^ h)) -
      ((aldWitnessPoly ψ₁ ψ₂ d h) * ψ₂.atT - ψ₁.atT * (aldWitnessPoly ψ₁ ψ₂ d h)) =
      -(∑ l ∈ Finset.range (ψ₂.rank - 1), ∑ j ∈ Finset.range (l + 1),
          C (xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) *
            X ^ (ψ₂.rank + j)) +
      (C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1) * (frobPow F K (ψ₂.rank - 1) θ - θ)) * X ^ (ψ₂.rank - 1) -
        ∑ u ∈ Finset.range (M₂ + 1),
          C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * (frobPow F K (ψ₂.rank + u - 1) θ - θ)) *
            X ^ (ψ₂.rank + u - 1)) -
      ∑ u ∈ Finset.range (M₂ + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank,
        C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k)) *
          X ^ (ψ₂.rank + u - 1 + k) := by
    rw [hdual, dblDualBideriv_add, dblDualBideriv_add, dblDualBideriv_sum, dblDualBideriv_sum,
      aldWitnessPoly_case2 ψ₁ ψ₂ d hr₂ hh1]
    have hsplit : dblDualBideriv ψ₁ ψ₂
          ((∑ l ∈ Finset.range (ψ₂.rank - 1),
              lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l (xiCoeff ψ₂ d h 1 l))) +
            lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)))) +
          (∑ l ∈ Finset.range (M₂ + 1),
            dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l (xiCoeff ψ₂ d h 2 l)))) -
          (((∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l) +
            ∑ l ∈ Finset.range (M₂ + 1), (U l + V l)) * ψ₂.atT -
            ψ₁.atT * ((∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l) +
              ∑ l ∈ Finset.range (M₂ + 1), (U l + V l))) =
        ((∑ l ∈ Finset.range (ψ₂.rank - 1),
            dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 l (xiCoeff ψ₂ d h 1 l)))) -
          ((∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l) * ψ₂.atT -
            ψ₁.atT * ∑ l ∈ Finset.range (ψ₂.rank - 1), C (xiCoeff ψ₂ d h 1 l) * X ^ l)) +
        (dblDualBideriv ψ₁ ψ₂
          (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 1 (ψ₂.rank - 1) (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1)))) +
          ((∑ l ∈ Finset.range (M₂ + 1),
            dblDualBideriv ψ₁ ψ₂ (lastColMatrix ψ₁ ψ₂ (deltaKL ψ₂ 2 l (xiCoeff ψ₂ d h 2 l)))) -
          ((∑ l ∈ Finset.range (M₂ + 1), (U l + V l)) * ψ₂.atT -
            ψ₁.atT * ∑ l ∈ Finset.range (M₂ + 1), (U l + V l)))) := by
      rw [dblDualBideriv_add, dblDualBideriv_sum]; simp only [add_mul, mul_add]; abel
    rw [dblDualBideriv_add, dblDualBideriv_sum] at hsplit
    rw [hsplit, hS1, hT1, hS2, hS2_rem]; abel
  suffices hrem : -(∑ l ∈ Finset.range (ψ₂.rank - 1), ∑ j ∈ Finset.range (l + 1),
          C (xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j))) *
            X ^ (ψ₂.rank + j)) +
      (C (xiCoeff ψ₂ d h 1 (ψ₂.rank - 1) * (frobPow F K (ψ₂.rank - 1) θ - θ)) *
          X ^ (ψ₂.rank - 1) -
        ∑ u ∈ Finset.range (M₂ + 1),
          C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * (frobPow F K (ψ₂.rank + u - 1) θ - θ)) *
            X ^ (ψ₂.rank + u - 1)) -
      ∑ u ∈ Finset.range (M₂ + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank,
        C (xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k)) *
          X ^ (ψ₂.rank + u - 1 + k) = C d * X ^ h by
    conv_lhs => rhs; rw [← hrem_tot.trans hrem]
    abel
  refine fsp_ext fun n ↦ ?_
  rw [coeff_sub, coeff_add, coeff_neg, coeff_sub, finsetSum_coeff, coeff_C_mul_X_pow,
    finsetSum_coeff, finsetSum_coeff, coeff_C_mul_X_pow]
  simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]
  have hθ_sum : (if n = ψ₂.rank - 1 then
        xiCoeff ψ₂ d h 1 (ψ₂.rank - 1) * (frobPow F K (ψ₂.rank - 1) θ - θ) else 0) -
      ∑ u ∈ Finset.range (M₂ + 1), (if n = ψ₂.rank + u - 1 then
        xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) * (frobPow F K (ψ₂.rank + u - 1) θ - θ) else 0) =
      if ψ₂.rank ≤ n ∧ n - ψ₂.rank < M₂ then
        -(xiCoeff ψ₂ d h 1 n * (frobPow F K n θ - θ)) else 0 := by
    rw [Finset.sum_range_succ', show ψ₂.rank + 0 - 1 = ψ₂.rank - 1 by omega,
      show ∀ a b c : K, a - (b + c) = (a - c) - b from fun _ _ _ ↦ by abel, sub_self,
      zero_sub, neg_eq_iff_eq_neg]
    split_ifs with hrn
    · rw [Finset.sum_eq_single (n - ψ₂.rank)
        (fun p _ hp ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega)
        (fun hnot ↦ absurd (Finset.mem_range.mpr hrn.2) hnot)]
      simp [show ψ₂.rank + (n - ψ₂.rank + 1) - 1 = n by omega]
    · simp only [neg_zero]; exact Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_range] at hp; exact ite_eq_right_iff.mpr fun h0 ↦ by omega
  rw [hθ_sum]; clear hθ_sum
  have hb1 : ∀ (hrn : ψ₂.rank ≤ n ∧ n ≤ h),
      (∑ l ∈ Finset.range (ψ₂.rank - 1), ∑ j ∈ Finset.range (l + 1), if n = ψ₂.rank + j then
        xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j)) else 0) =
      ∑ m ∈ Finset.Icc (n - ψ₂.rank) (ψ₂.rank - 2),
        xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m)) := fun hrn ↦ by
    set p := n - ψ₂.rank
    have hinner : ∀ l ∈ Finset.range (ψ₂.rank - 1), (∑ j ∈ Finset.range (l + 1),
        if n = ψ₂.rank + j then
          xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j)) else 0) =
        if p ≤ l then xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (n - l)) else 0 :=
      fun l hl ↦ by
      have hl' := Finset.mem_range.mp hl
      split_ifs with hpl
      · rw [Finset.sum_eq_single p (fun j _ hj ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega)
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
          ite_eq_left_iff.mpr (fun h0 ↦ absurd (by omega : n = ψ₂.rank + p) h0),
          show ψ₂.rank - l + p = n - l by omega]
      · exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h0 ↦ by
          rw [Finset.mem_range] at hj; omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext m; simp [p]; omega) fun _ _ ↦ rfl
  have hb2 : ∀ (hrn : ψ₂.rank ≤ n ∧ n ≤ h),
      (∑ u ∈ Finset.range (M₂ + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank, if n = ψ₂.rank + u - 1 + k then
        xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) *
          frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k) else 0) =
      ∑ m ∈ Finset.Icc (max (ψ₂.rank - 1) (n - ψ₂.rank)) (min s (n - 1)),
        xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m)) := fun hrn ↦ by
    have hinner : ∀ u ∈ Finset.range (M₂ + 1), (∑ k ∈ Finset.Icc 1 ψ₂.rank,
        if n = ψ₂.rank + u - 1 + k then xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) *
          frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k) else 0) =
        if n - ψ₂.rank ≤ ψ₂.rank + u - 1 ∧ ψ₂.rank + u - 1 ≤ n - 1 then
          xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) *
            frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff (n - (ψ₂.rank + u - 1))) else 0 :=
      fun u _ ↦ by
      split_ifs with hm
      · rw [Finset.sum_eq_single (n - (ψ₂.rank + u - 1))
          (fun k _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ by omega)
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot)]
        simp [show ψ₂.rank + u - 1 + (n - (ψ₂.rank + u - 1)) = n by omega]
      · exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h0 ↦ by
          have := Finset.mem_Icc.mp hk; omega
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ ↦ ψ₂.rank + u - 1)
      (fun u hu ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hu
        exact Finset.mem_Icc.mpr ⟨by omega, by simp [M₂, explicitM_def, s] at hu ⊢; omega⟩)
      (fun _ _ _ _ h0 ↦ by omega)
      (fun m hm ↦ ⟨m + 1 - ψ₂.rank, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_Icc.mp hm; simp [M₂, explicitM_def, s] at this ⊢; omega), by
        have := Finset.mem_Icc.mp hm; omega⟩, by
        have := Finset.mem_Icc.mp hm; omega⟩)
      (fun _ _ ↦ rfl)
  by_cases hrn : ψ₂.rank ≤ n ∧ n ≤ h
  · set p := n - ψ₂.rank
    have hsplit_m : (∑ m ∈ Finset.Icc p (ψ₂.rank - 2),
          xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m))) +
        (∑ m ∈ Finset.Icc (max (ψ₂.rank - 1) p) (min s (n - 1)),
          xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m))) =
        ∑ m ∈ Finset.Icc p (min s (n - 1)),
          xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m)) := by
      by_cases hp_le : p ≤ ψ₂.rank - 2
      · rw [show max (ψ₂.rank - 1) p = ψ₂.rank - 1 by omega, ← Finset.sum_union (by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp at hx1 hx2; omega)]
        exact Finset.sum_congr (by ext x; simp; omega) fun _ _ ↦ rfl
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add,
          show max (ψ₂.rank - 1) p = p by omega]
    have hcomb : -((∑ l ∈ Finset.range (ψ₂.rank - 1), ∑ j ∈ Finset.range (l + 1),
          if n = ψ₂.rank + j then
            xiCoeff ψ₂ d h 1 l * frobPow F K l (ψ₂.atT.coeff (ψ₂.rank - l + j)) else 0)) +
        (if ψ₂.rank ≤ n ∧ n - ψ₂.rank < M₂ then
          -(xiCoeff ψ₂ d h 1 n * (frobPow F K n θ - θ)) else 0) -
        (∑ u ∈ Finset.range (M₂ + 1), ∑ k ∈ Finset.Icc 1 ψ₂.rank,
          if n = ψ₂.rank + u - 1 + k then xiCoeff ψ₂ d h 1 (ψ₂.rank + u - 1) *
            frobPow F K (ψ₂.rank + u - 1) (ψ₂.atT.coeff k) else 0) =
        -(∑ m ∈ Finset.Icc p (min s (n - 1)),
            xiCoeff ψ₂ d h 1 m * frobPow F K m (ψ₂.atT.coeff (n - m))) +
          (if n < ψ₂.rank + M₂ then -(xiCoeff ψ₂ d h 1 n * (frobPow F K n θ - θ)) else 0) := by
      rw [hb1 hrn, hb2 hrn, ← hsplit_m]
      simp only [show (ψ₂.rank ≤ n ∧ n - ψ₂.rank < M₂) ↔ n < ψ₂.rank + M₂ by omega]; ring
    rw [hcomb]
    rcases eq_or_lt_of_le (show p ≤ s by omega) with hp_eq | hp_lt
    · have hnh : n = h := by omega
      have hmin : min s (n - 1) = s := min_eq_left (by omega)
      have hn_lt : ¬ (n < ψ₂.rank + M₂) := by simp [M₂, explicitM_def]; omega
      rw [hmin, hp_eq, Finset.Icc_self, Finset.sum_singleton, hnh, show h - s = ψ₂.rank by omega,
        coeff_rank_of_isMonic hψ₂, map_one, mul_one, ← hM1, xiCoeff_eq_top_one ψ₂ d hr₂ hh_ge,
        ite_eq_right_iff.mpr (fun h0 ↦ absurd (hnh ▸ h0) hn_lt), add_zero, neg_neg,
        ite_eq_left_iff.mpr (fun h0 ↦ absurd rfl h0)]
    · have hnh : n ≠ h := by omega
      rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnh)]
      by_cases hlow : p + ψ₂.rank ≤ s
      · have hltM : n < ψ₂.rank + M₂ := by simp [M₂, explicitM_def]; omega
        have hmin : min s (n - 1) = n - 1 := min_eq_right (by omega)
        rw [ite_eq_left_iff.mpr (fun h0 ↦ absurd hltM h0), hmin,
          ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
          show n - p = ψ₂.rank by omega, coeff_rank_of_isMonic hψ₂, map_one, mul_one,
          sum_Icc_erase_left]
        have herase : (∑ k ∈ Finset.Icc 1 (n - 1 - p), xiCoeff ψ₂ d h 1 (p + k) *
              frobPow F K (p + k) (ψ₂.atT.coeff (n - (p + k)))) =
            ∑ j ∈ Finset.Icc 1 (ψ₂.rank - 1),
              xiCoeff ψ₂ d h 1 (n - j) * frobPow F K (n - j) (ψ₂.atT.coeff j) :=
          Finset.sum_bij (fun k _ ↦ ψ₂.rank - k)
            (fun k hk ↦ by
              have := Finset.mem_Icc.mp hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun a ha b hb _ ↦ by
              have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun j hj ↦ ⟨ψ₂.rank - j, Finset.mem_Icc.mpr (by
              have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
            (fun k hk ↦ by
              have := Finset.mem_Icc.mp hk
              rw [show n - (ψ₂.rank - k) = p + k by omega, show n - (p + k) = ψ₂.rank - k by omega])
        rw [herase, xiCoeff_eq_low ψ₂ d hr₂ hh_ge le_rfl (by rw [hM1]; exact hlow),
          show p + ψ₂.rank = n by omega]
        abel_nf
      · have hgeM : ¬ (n < ψ₂.rank + M₂) := by simp [M₂, explicitM_def] at hlow ⊢; omega
        have hmin : min s (n - 1) = s := min_eq_left (by omega)
        rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hgeM), hmin, add_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hp_lt.le⟩),
          show n - p = ψ₂.rank by omega, coeff_rank_of_isMonic hψ₂, map_one, mul_one,
          sum_Icc_erase_left]
        have hcongr : (∑ j ∈ Finset.Icc 1 (s - p), xiCoeff ψ₂ d h 1 (p + j) *
            frobPow F K (p + j) (ψ₂.atT.coeff (n - (p + j)))) =
            ∑ j ∈ Finset.Icc 1 (s - p),
              xiCoeff ψ₂ d h 1 (p + j) * frobPow F K (p + j) (ψ₂.atT.coeff (ψ₂.rank - j)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have := Finset.mem_Icc.mp hj; rw [show n - (p + j) = ψ₂.rank - j by omega]
        rw [hcongr, xiCoeff_eq_mid ψ₂ d hr₂ hh_ge le_rfl (by rw [hM1]; exact hp_lt)
          (by rw [hM1]; omega), hM1]; simp
  · have hnh : n ≠ h := by omega
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hnh),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega : ¬ (ψ₂.rank ≤ n ∧ n - ψ₂.rank < M₂))),
      add_zero]
    rw [Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hl hj; exact ite_eq_right_iff.mpr fun h0 ↦ by omega,
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hu; have := Finset.mem_Icc.mp hk
        exact ite_eq_right_iff.mpr fun h0 ↦ by simp [M₂, explicitM_def] at hu; omega]
    simp

/-- Monic ALD theorem (`DDC.tex:1420-1498`): for any monic $\psi_1, \psi_2$ with
$2 \le \mathrm{rk}\,\psi_2 < \mathrm{rk}\,\psi_1$ and $\delta$ with $\partial\delta = 0$,
$\deg_\tau \delta < \mathrm{rk}\,\psi_1$, and $\deg_\tau \delta \le 3(\mathrm{rk}\,\psi_2 - 1)$,
$(\delta^\vee)^\vee - \delta \in \mathrm{Der}_{\mathrm{in}}(\psi_2, \psi_1)$. -/
theorem inDerIn_dblDualBideriv_dualBideriv_monic {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₂ : ψ₂.IsMonic) (hr₂ : 2 ≤ ψ₂.rank) (hr : ψ₂.rank < ψ₁.rank)
    {δ : FrobeniusSkewPoly F K} (hδ : diffConstAlgHom F K δ = 0)
    (hdeg₁ : δ.natDegree < ψ₁.rank) (hdeg₂ : δ.natDegree ≤ 3 * (ψ₂.rank - 1)) :
    InDerIn ψ₁ ψ₂ (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) - δ) := by
  have hsum := skew_poly_sum_Icc hδ
  have hdiff : dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ δ) - δ =
      ∑ m ∈ Finset.Icc 1 δ.natDegree,
        (dblDualBideriv ψ₁ ψ₂ (dualBideriv ψ₁ ψ₂ (C (δ.coeff m) * X ^ m)) -
          C (δ.coeff m) * X ^ m) := by
    conv_lhs => rw [← hsum, dualBideriv_sum, dblDualBideriv_sum, ← Finset.sum_sub_distrib]
  rw [hdiff]
  refine inDerIn_sum _ _ fun m hm ↦ ?_
  have hm' := Finset.mem_Icc.mp hm
  by_cases hm_lt : m < ψ₂.rank
  · rw [dblDualBideriv_dualBideriv_of_lt ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr (δ.coeff m) hm'.1 hm_lt, sub_self]
    exact (inDerIn_iff _ _ _).mpr ⟨0, by simp⟩
  · by_cases hm_le : m ≤ 2 * (ψ₂.rank - 1)
    · exact (inDerIn_iff _ _ _).mpr ⟨_, monic_case1_telescoping ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr (δ.coeff m)
        (not_lt.mp hm_lt) hm_le (hm'.2.trans_lt hdeg₁)⟩
    · exact (inDerIn_iff _ _ _).mpr ⟨_, monic_case2_telescoping ψ₁ ψ₂ hψ₁ hψ₂ hr₂ hr (δ.coeff m)
        (by omega) (hm'.2.trans hdeg₂) (hm'.2.trans_lt hdeg₁)⟩

/-- Observation (a) and Remark 2 (`DDC.tex:900-906, 1702-1706`): for $h \le 2(r_2 - 1)$, the
witness polynomial `aldWitnessPoly ψ₁ ψ₂ d h` is independent of $\psi_1$. -/
theorem obs_a_aldWitnessPoly_indep {θ : K} (ψ₁ ψ₁' ψ₂ : DrinfeldModule F K θ)
    (d : K) {h : ℕ} (hh : h ≤ 2 * (ψ₂.rank - 1)) :
    aldWitnessPoly ψ₁ ψ₂ d h = aldWitnessPoly ψ₁' ψ₂ d h := by
  by_cases hlt : h < ψ₂.rank
  · simp [aldWitnessPoly, hlt]
  · simp [aldWitnessPoly, hlt, hh]

/-- Observation (b) and Remark 2 (`DDC.tex:908-912, 1708-1728`): recursive step formula for
`aldWitnessPoly` when $2 r_2 - 1 \le h \le 3(r_2 - 1)$ and
$\mathrm{rk}\,\psi_1' = \mathrm{rk}\,\psi_1 + 1$. -/
theorem obs_b_aldWitnessPoly_step {θ : K} (ψ₁ ψ₁' ψ₂ : DrinfeldModule F K θ)
    (hψ₁ : ψ₁.IsMonic) (hψ₁' : ψ₁'.IsMonic) (hr₂ : 2 ≤ ψ₂.rank)
    (hrk : ψ₁'.rank = ψ₁.rank + 1)
    (hcoeff : ∀ i ∈ Finset.Ico 1 ψ₁.rank, ψ₁'.atT.coeff i = ψ₁.atT.coeff i)
    (d : K) {h : ℕ} (hh1 : 2 * ψ₂.rank - 1 ≤ h) :
    aldWitnessPoly ψ₁' ψ₂ d h - aldWitnessPoly ψ₁ ψ₂ d h =
      ∑ l ∈ Finset.range (explicitM ψ₂.rank h 2 + 1),
        (C ((ψ₁'.atT.coeff ψ₁.rank - 1) * frobPow F K (ψ₁.rank - 1) (xiCoeff ψ₂ d h 2 l)) *
            X ^ (l + ψ₁.rank - 1) +
          C (frobPow F K ψ₁.rank (xiCoeff ψ₂ d h 2 l)) * X ^ (l + ψ₁.rank)) := by
  rw [aldWitnessPoly_case2 ψ₁' ψ₂ d hr₂ hh1, aldWitnessPoly_case2 ψ₁ ψ₂ d hr₂ hh1,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hrank : 1 ≤ ψ₁.rank := DrinfeldModule.rank_pos ψ₁
  have hc1 : ψ₁.atT.coeff ψ₁.rank = 1 := coeff_rank_of_isMonic hψ₁
  have hc1' : ψ₁'.atT.coeff (ψ₁.rank + 1) = 1 := hrk ▸ coeff_rank_of_isMonic hψ₁'
  have hsplit1 (g : ℕ → FrobeniusSkewPoly F K) :
      ∑ i ∈ Finset.Icc 1 ψ₁.rank, g i = (∑ i ∈ Finset.Ico 1 ψ₁.rank, g i) + g ψ₁.rank := by
    rw [show Finset.Icc 1 ψ₁.rank = Finset.Icc 1 ((ψ₁.rank - 1) + 1) by congr 1; omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ (ψ₁.rank - 1) + 1),
      show (ψ₁.rank - 1) + 1 = ψ₁.rank by omega,
      show Finset.Icc 1 (ψ₁.rank - 1) = Finset.Ico 1 ψ₁.rank by ext i; simp; omega]
  have hcongr : (∑ i ∈ Finset.Ico 1 ψ₁.rank,
      C (ψ₁'.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d h 2 l)) *
        (X : FrobeniusSkewPoly F K) ^ (l + i - 1)) =
      ∑ i ∈ Finset.Ico 1 ψ₁.rank,
        C (ψ₁.atT.coeff i * frobPow F K (i - 1) (xiCoeff ψ₂ d h 2 l)) * X ^ (l + i - 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hcoeff i hi]
  rw [hrk, add_sub_add_right_eq_sub, Finset.sum_Icc_succ_top (by omega : 1 ≤ ψ₁.rank + 1),
    hsplit1, hsplit1, hcongr, hc1, hc1', one_mul, one_mul, Nat.add_sub_cancel,
    show l + (ψ₁.rank + 1) - 1 = l + ψ₁.rank by omega]
  rw [show ∀ s a b d : FrobeniusSkewPoly F K, (s + a + b) - (s + d) = (a - d) + b from
    fun _ _ _ _ ↦ by abel, ← sub_mul, ← map_sub C, ← sub_one_mul]

end MonicALD

end Papers.arxiv_2606_14399

end
