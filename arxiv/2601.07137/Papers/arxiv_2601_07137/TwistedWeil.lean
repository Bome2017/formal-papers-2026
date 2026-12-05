module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Swastik Kopparty, "Recovering polynomials over finite fields from noisy character values",
arXiv:2601.07137 (v1), https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2601_07137.Characters
public import Papers.arxiv_2601_07137.Pseudopolynomials
public import Papers.arxiv_2601_07137.TwistedRelations

import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Section 5.5: Stepanov Weil Bounds

Formalizes the three Stepanov-method Weil bounds of Section 5.5 (lines 1832–1922) of Swastik
Kopparty, *Recovering polynomials over finite fields from noisy character values*
(`arXiv:2601.07137v1`), building on `TwistedRelations.lean`.

## Main declarations

* Stepanov Weil bounds (`Section 5.5`):
  - `Papers.arxiv_2601_07137.hammingDist_quadChar_ge_of_monic_squarefree`
  - `Papers.arxiv_2601_07137.hammingDist_powChar_ge_of_monic`
  - `Papers.arxiv_2601_07137.card_filter_fieldTraceVal_eq_zero_le`
  - `Papers.arxiv_2601_07137.hammingDist_fieldTraceVal_ge`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 5.5 (lines 1838–1922): quadratic, `m`-th power residue, and trace Weil bounds.

## Formalization Notes

None. (See `TwistedRelations.lean` and `Errata.lean` for Section 5.4.)
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Stepanov Weil bounds (`Section 5.5`) -/

section WeilBounds

private noncomputable def polyMult {F : Type*} [Field F] (H P : F[X]) : ℕ := by
  classical
  exact ((Finset.range (P.natDegree + 1)).filter fun n ↦ H ^ n ∣ P).sup id

private lemma pow_polyMult_dvd {F : Type*} [Field F] (H P : F[X]) :
    H ^ polyMult H P ∣ P := by
  classical
  let S := (Finset.range (P.natDegree + 1)).filter fun n ↦ H ^ n ∣ P
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  have hsup : S.sup id = S.max' hS := le_antisymm
    (Finset.sup_le fun x hx ↦ Finset.le_max' S x hx)
    (Finset.max'_le S hS (S.sup id) fun x hx ↦ Finset.le_sup (f := id) hx)
  simpa [polyMult, S, hsup] using (Finset.mem_filter.mp hmem).2

private lemma natDegree_pos_of_irreducible {F : Type*} [Field F] {H : F[X]}
    (hH : Irreducible H) : 1 ≤ H.natDegree := by
  by_contra h0; have hdeg0 : H.natDegree = 0 := by omega
  refine hH.not_isUnit ?_; rw [eq_C_of_natDegree_eq_zero hdeg0]
  exact isUnit_C.mpr (Ne.isUnit fun hc0 ↦
    hH.ne_zero (by simpa [hc0] using eq_C_of_natDegree_eq_zero hdeg0))

private lemma le_polyMult_of_pow_dvd {F : Type*} [Field F] {H P : F[X]} (hH : Irreducible H)
    (hP : P ≠ 0) {k : ℕ} (hdvd : H ^ k ∣ P) : k ≤ polyMult H P := by
  classical
  have hHdeg := natDegree_pos_of_irreducible hH
  have h1 := natDegree_le_of_dvd hdvd hP; rw [natDegree_pow] at h1
  have hk_le : k ≤ P.natDegree := by nlinarith only [h1, hHdeg]
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdvd⟩)

private lemma not_pow_succ_polyMult_dvd {F : Type*} [Field F] {H P : F[X]}
    (hH : Irreducible H) (hP : P ≠ 0) : ¬ H ^ (polyMult H P + 1) ∣ P :=
  fun hdvd ↦ by have := le_polyMult_of_pow_dvd hH hP hdvd; omega

private lemma polyMult_eq_zero_of_not_dvd {F : Type*} [Field F] {H P : F[X]}
    (hndvd : ¬ H ∣ P) : polyMult H P = 0 := by
  classical
  apply Nat.le_zero.mp; refine Finset.sup_le fun n hn ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact le_rfl
  · exact absurd ((dvd_pow_self H hpos.ne').trans (Finset.mem_filter.mp hn).2) hndvd

private lemma polyMult_mul {F : Type*} [Field F] {H P Q : F[X]}
    (hH : Irreducible H) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polyMult H (P * Q) = polyMult H P + polyMult H Q := by
  set kP := polyMult H P
  set kQ := polyMult H Q
  obtain ⟨P', hPeq⟩ := pow_polyMult_dvd H P
  obtain ⟨Q', hQeq⟩ := pow_polyMult_dvd H Q
  have hP'ndvd : ¬ H ∣ P' := fun ⟨R, hR⟩ ↦ by
    have hpow : P = H ^ (kP + 1) * R := by nth_rw 1 [hPeq]; rw [hR, pow_succ]; ring
    exact not_pow_succ_polyMult_dvd hH hP ⟨R, hpow⟩
  have hQ'ndvd : ¬ H ∣ Q' := fun ⟨R, hR⟩ ↦ by
    have hpow : Q = H ^ (kQ + 1) * R := by nth_rw 1 [hQeq]; rw [hR, pow_succ]; ring
    exact not_pow_succ_polyMult_dvd hH hQ ⟨R, hpow⟩
  have hmul_eq : P * Q = H ^ (kP + kQ) * (P' * Q') := by
    rw [hPeq, hQeq, pow_add]; ring
  apply le_antisymm
  · by_contra hgt
    obtain ⟨R, hR⟩ := (pow_dvd_pow H (by omega : kP + kQ + 1 ≤ polyMult H (P * Q))).trans
      (pow_polyMult_dvd H (P * Q))
    rw [hmul_eq, pow_succ, mul_assoc] at hR
    exact (fun hdvd ↦ (hH.prime.dvd_or_dvd hdvd).elim hP'ndvd hQ'ndvd)
      ⟨R, mul_left_cancel₀ (pow_ne_zero _ hH.ne_zero) hR⟩
  · exact le_polyMult_of_pow_dvd hH (mul_ne_zero hP hQ) ⟨P' * Q', hmul_eq⟩

private lemma polyMult_pow {F : Type*} [Field F] {H P : F[X]}
    (hH : Irreducible H) (hP : P ≠ 0) :
    ∀ n : ℕ, polyMult H (P ^ n) = n * polyMult H P
  | 0 => by
    rw [pow_zero, zero_mul]
    exact polyMult_eq_zero_of_not_dvd fun hdvd ↦ hH.not_isUnit (isUnit_of_dvd_one hdvd)
  | n + 1 => by
    rw [pow_succ, polyMult_mul hH (pow_ne_zero n hP) hP, polyMult_pow hH hP n, Nat.succ_mul]

private lemma exists_irreducible_polyMult_ne {F : Type*} [Field F] {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hne : f ≠ g) :
    ∃ H : F[X], Irreducible H ∧ polyMult H f ≠ polyMult H g := by
  have aux : ∀ (N : ℕ) {f g : F[X]}, f.Monic → g.Monic → f ≠ g →
      f.natDegree + g.natDegree ≤ N →
      ∃ H : F[X], Irreducible H ∧ polyMult H f ≠ polyMult H g := by
    intro N; induction N with
    | zero =>
      intro f g hf hg hne hN
      exact absurd ((eq_one_of_monic_natDegree_zero hf (by omega)).trans
        (eq_one_of_monic_natDegree_zero hg (by omega)).symm) hne
    | succ N ih =>
      intro f g hf hg hne hN
      by_cases hf1 : f = 1
      · subst hf1
        have hgu : ¬ IsUnit g := fun hu ↦
          hne (eq_one_of_monic_natDegree_zero hg (natDegree_eq_zero_of_isUnit hu)).symm
        obtain ⟨H, hHirr, hHdvd⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg.ne_zero
        have hmf : polyMult H 1 = 0 :=
          polyMult_eq_zero_of_not_dvd fun hdvd ↦ hHirr.not_isUnit (isUnit_of_dvd_one hdvd)
        have hmg := le_polyMult_of_pow_dvd hHirr hg.ne_zero (pow_one H ▸ hHdvd)
        exact ⟨H, hHirr, by omega⟩
      · have hfu : ¬ IsUnit f := fun hu ↦
          hf1 (eq_one_of_monic_natDegree_zero hf (natDegree_eq_zero_of_isUnit hu))
        obtain ⟨H, hHirr, hHdvd_f⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf.ne_zero
        by_cases hHdvd_g : H ∣ g
        · have hHlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hHirr.ne_zero
          let H₁ := C H.leadingCoeff⁻¹ * H
          have hH₁m : H₁.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hHlc)
          have hH₁irr : Irreducible H₁ :=
            (associated_unit_mul_left H _
              (isUnit_C.mpr (inv_ne_zero hHlc).isUnit)).symm.irreducible hHirr
          have hH₁_dvd_H : H₁ ∣ H := ⟨C H.leadingCoeff, by
            dsimp [H₁]; rw [mul_comm (C H.leadingCoeff⁻¹ * H), ← mul_assoc, ← C_mul,
              mul_inv_cancel₀ hHlc, C_1, one_mul]⟩
          obtain ⟨f₁, hf₁eq⟩ := hH₁_dvd_H.trans hHdvd_f
          obtain ⟨g₁, hg₁eq⟩ := hH₁_dvd_H.trans hHdvd_g
          have hf₁m : f₁.Monic := hH₁m.of_mul_monic_left (hf₁eq ▸ hf)
          have hg₁m : g₁.Monic := hH₁m.of_mul_monic_left (hg₁eq ▸ hg)
          have hH₁deg := natDegree_pos_of_irreducible hH₁irr
          have hfdeg : f.natDegree = H₁.natDegree + f₁.natDegree := by
            rw [hf₁eq, hH₁m.natDegree_mul' hf₁m.ne_zero]
          have hgdeg : g.natDegree = H₁.natDegree + g₁.natDegree := by
            rw [hg₁eq, hH₁m.natDegree_mul' hg₁m.ne_zero]
          obtain ⟨K, hKirr, hKne⟩ :=
            ih hf₁m hg₁m (fun h ↦ hne (by rw [hf₁eq, hg₁eq, h])) (by omega)
          refine ⟨K, hKirr, ?_⟩
          rw [hf₁eq, hg₁eq, polyMult_mul hKirr hH₁m.ne_zero hf₁m.ne_zero,
            polyMult_mul hKirr hH₁m.ne_zero hg₁m.ne_zero]; omega
        · have hmg : polyMult H g = 0 := polyMult_eq_zero_of_not_dvd hHdvd_g
          have hmf := le_polyMult_of_pow_dvd hHirr hf.ne_zero (pow_one H ▸ hHdvd_f)
          exact ⟨H, hHirr, by omega⟩
  exact aux (f.natDegree + g.natDegree) hf hg hne le_rfl

private lemma isTwistedPseudopoly_pow_char_exponent {F : Type*} [Field F] [Fintype F]
    (m M : ℕ) (p : F[X]) (a : ℕ) :
    IsTwistedPseudopoly F (fun α ↦ powCharVal F m (p.eval α) ^ a) (a * p.natDegree * M) M
      (p ^ (a * ((Fintype.card F - 1) / m + M))) := by
  have h1 : IsTwistedPseudopoly F (fun α ↦ powCharVal F m (p.eval α)) (p.natDegree * M) M
      (p ^ ((Fintype.card F - 1) / m + M)) := by
    refine isTwistedPseudopoly_of_exists_hasseDeriv fun l hl ↦ ?_
    set Q := (Fintype.card F - 1) / m
    obtain ⟨H, hHdeg, hHeq⟩ :=
      exists_hasseDeriv_pow_eq_mul_sub p (j := Q + M) (l := l) (hl.le.trans (Nat.le_add_left M Q))
    refine ⟨H * p ^ (M - l), ?_, fun α ↦ ?_⟩
    · refine (natDegree_mul_le).trans ?_
      have hH_le : H.natDegree ≤ l * p.natDegree := hHdeg.trans (Nat.sub_le _ _)
      calc H.natDegree + (p ^ (M - l)).natDegree
          ≤ l * p.natDegree + (M - l) * p.natDegree := add_le_add hH_le natDegree_pow_le
        _ = M * p.natDegree := by rw [← Nat.add_mul, Nat.add_sub_cancel' hl.le]
        _ = p.natDegree * M := mul_comm _ _
    · have hexp : Q + M - l = (M - l) + Q := (Nat.add_sub_assoc hl.le Q).trans (add_comm _ _)
      rw [hHeq, hexp, pow_add, ← mul_assoc, eval_mul, eval_mul, eval_pow, eval_pow, powCharVal_def]
      dsimp [Q]; ring
  simpa [mul_assoc, ← pow_mul, mul_comm a] using h1.pow a

private lemma one_le_of_monic_ne {F : Type*} [Field F] {d : ℕ} {f g : F[X]}
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree ≤ d) (hgd : g.natDegree ≤ d)
    (hne : f ≠ g) : 1 ≤ d := by
  by_contra hd0
  exact hne ((eq_one_of_monic_natDegree_zero hf (by omega)).trans
    (eq_one_of_monic_natDegree_zero hg (by omega)).symm)

private lemma polyMult_mod_card_le {F : Type*} [Field F] [Fintype F] {H A : F[X]} {k M : ℕ}
    (hHirr : Irreducible H) (hA0 : A ≠ 0) (hApdeg : pdeg F A ≤ k)
    (hAdeg : A.natDegree ≤ M * Fintype.card F) :
    polyMult H A % Fintype.card F ≤ k + M := by
  simpa [Nat.mul_div_cancel M Fintype.card_pos] using
    mod_card_le_of_dvd_of_pdeg_le hA0 hApdeg hAdeg hHirr
      (pow_polyMult_dvd H A) (not_pow_succ_polyMult_dvd hHirr hA0)

private lemma eq_of_dvd_sub_of_lt {m a b : ℕ} (ha : a < m) (hb : b < m)
    (hdvd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  obtain ⟨k, hk⟩ := hdvd
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg _
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg _
  have ham : (a : ℤ) < m := by exact_mod_cast ha
  have hbm : (b : ℤ) < m := by exact_mod_cast hb
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have : k ≤ -1 := by omega
    nlinarith only [hk, this, ha0, hb0, ham, hbm]
  · omega
  · have : 1 ≤ k := by omega
    nlinarith only [hk, this, ha0, hb0, ham, hbm]

private lemma lt_ceil_add_one_div (x : ℝ) : x < ((Nat.ceil x + 1 : ℕ) : ℝ) := by
  have := Nat.le_ceil x; push_cast; linarith

private lemma ceil_add_one_le {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    ((Nat.ceil x + 1 : ℕ) : ℝ) ≤ B + 2 := by
  have := Nat.ceil_lt_add_one hx; push_cast; linarith

private lemma lt_floor_add_one' (x : ℝ) : x < ((Nat.floor x + 1 : ℕ) : ℝ) := by
  have := Nat.lt_floor_add_one x; push_cast; linarith

private lemma floor_add_one_le' {x : ℝ} (hx : 0 ≤ x) : ((Nat.floor x + 1 : ℕ) : ℝ) ≤ x + 1 := by
  have := Nat.floor_le hx; push_cast; linarith

private lemma dvd_sub_of_mod_eq {m x y : ℕ} (hmod : x % m = y % m) :
    (m : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
  have hx : (m : ℤ) * ((x / m : ℕ) : ℤ) + ((x % m : ℕ) : ℤ) = x := by
    exact_mod_cast Nat.div_add_mod x m
  have hy : (m : ℤ) * ((y / m : ℕ) : ℤ) + ((y % m : ℕ) : ℤ) = y := by
    exact_mod_cast Nat.div_add_mod y m
  refine ⟨((x / m : ℕ) : ℤ) - ((y / m : ℕ) : ℤ), ?_⟩
  rw [← hx, ← hy, show ((x % m : ℕ) : ℤ) = ((y % m : ℕ) : ℤ) from by exact_mod_cast hmod]; ring

private lemma weil_impureb_hk {m c h M k : ℕ} {ε γ : ℝ} (hm : 0 < (m : ℝ)) (hε : 0 < ε)
    (hMpos : 0 < (M : ℝ)) (hnum_γ : (m : ℝ) - 1 - m * γ = m * ε)
    (h2c : 2 * (c : ℝ) < ε * M) (hk : (2 / ((m : ℝ) * ε)) * ((h : ℝ) + 1) < k) :
    (M : ℝ) / (((m : ℝ) - 1 - m * γ) * M - m * c) * (h + 1) < k := by
  have hdenom_gt : (m * ε / 2) * M < ((m : ℝ) - 1 - m * γ) * M - m * c := by
    rw [hnum_γ]; nlinarith only [h2c, hm]
  have hdiv_le : (M : ℝ) / (((m : ℝ) - 1 - m * γ) * M - m * c) ≤ 2 / (m * ε) := by
    rw [show 2 / (m * ε) = (M : ℝ) / ((m * ε / 2) * M) by field_simp [hMpos.ne', hm.ne', hε.ne']]
    exact div_le_div_of_nonneg_left hMpos.le (by positivity) hdenom_gt.le
  have h1 := mul_le_mul_of_nonneg_right hdiv_le (by positivity : (0 : ℝ) ≤ (h : ℝ) + 1)
  linarith

private lemma eq_of_mul_add_eq_of_lt {a b r₁ r₂ Q : ℕ} (hr₁ : r₁ < Q) (hr₂ : r₂ < Q)
    (heq : a * Q + r₁ = b * Q + r₂) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 := Nat.mul_le_mul_right Q hlt; rw [Nat.succ_mul] at h1; omega
  · rfl
  · have h1 := Nat.mul_le_mul_right Q hgt; rw [Nat.succ_mul] at h1; omega

private lemma natDegree_sum_eq_sup_of_injOn {F : Type*} [Semiring F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (hs : s.Nonempty) (hf0 : ∀ i ∈ s, f i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ (f i).natDegree) (s : Set ι)) :
    (∑ i ∈ s, f i).natDegree = s.sup (fun i ↦ (f i).natDegree) ∧ ∑ i ∈ s, f i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp [hf0 a (Finset.mem_singleton_self a)]
    · have ha_mem : a ∈ insert a t := Finset.mem_insert_self a t
      have ht_sub : ∀ i ∈ t, i ∈ insert a t := fun i hi ↦ Finset.mem_insert_of_mem hi
      obtain ⟨hdeg_t, hne_t⟩ := ih ht (fun i hi ↦ hf0 i (ht_sub i hi))
        (hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a t)))
      have hne_a : f a ≠ 0 := hf0 a ha_mem
      have hdeg_ne : (f a).natDegree ≠ (∑ i ∈ t, f i).natDegree := by
        rw [hdeg_t]; intro heq
        obtain ⟨b, hb, hb_eq⟩ := Finset.exists_mem_eq_sup t ht (fun i ↦ (f i).natDegree)
        exact ha ((hinj (ht_sub b hb) ha_mem (hb_eq.symm.trans heq.symm)) ▸ hb)
      rw [Finset.sum_insert ha, Finset.sup_insert]
      rcases lt_or_gt_of_ne hdeg_ne with hlt | hgt
      · have hdeg_lt : (f a).degree < (∑ i ∈ t, f i).degree := by
          rw [degree_eq_natDegree hne_a, degree_eq_natDegree hne_t]; exact_mod_cast hlt
        have hsum_pos : 0 < (f a + ∑ i ∈ t, f i).natDegree := by
          rw [natDegree_add_eq_right_of_degree_lt hdeg_lt]; omega
        refine ⟨?_, ne_zero_of_natDegree_gt hsum_pos⟩
        rw [natDegree_add_eq_right_of_degree_lt hdeg_lt, hdeg_t]
        exact (max_eq_right (hdeg_t ▸ hlt.le)).symm
      · have hdeg_gt : (∑ i ∈ t, f i).degree < (f a).degree := by
          rw [degree_eq_natDegree hne_a, degree_eq_natDegree hne_t]; exact_mod_cast hgt
        have hsum_pos : 0 < (f a + ∑ i ∈ t, f i).natDegree := by
          rw [natDegree_add_eq_left_of_degree_lt hdeg_gt]; omega
        refine ⟨?_, ne_zero_of_natDegree_gt hsum_pos⟩
        rw [natDegree_add_eq_left_of_degree_lt hdeg_gt]
        exact (max_eq_left (hdeg_t ▸ hgt.le)).symm

/-- **Stepanov Weil bound for the quadratic residue character (`Section 5.5`)**: for distinct monic
squarefree polynomials `f, g : F[X]` of degree at most `d ≤ (ε / 8) * √q` over a finite field `F`
of odd characteristic,
`hammingDist (quadCharVal F ∘ f.eval) (quadCharVal F ∘ g.eval) ≥ (1 / 2 - ε) * q`. -/
theorem hammingDist_quadChar_ge_of_monic_squarefree {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {ε : ℝ} (hε : 0 < ε) {d : ℕ}
    (hd : (d : ℝ) ≤ ε / 8 * Real.sqrt (Fintype.card F)) {f g : F[X]}
    (hf_m : f.Monic) (hf_sf : Squarefree f) (hg_m : g.Monic) (hg_sf : Squarefree g)
    (hfd : f.natDegree ≤ d) (hgd : g.natDegree ≤ d) (hne : f ≠ g) :
    (1 / 2 - ε) * (Fintype.card F : ℝ) ≤
      hammingDist (fun α ↦ quadCharVal F (f.eval α)) (fun α ↦ quadCharVal F (g.eval α)) := by
  set q := Fintype.card F
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  by_cases hε_half : 1 / 2 ≤ ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hqpos.le).trans (Nat.cast_nonneg _)
  · push Not at hε_half; by_contra hlt; push Not at hlt
    have hr : (hammingDist (fun α ↦ quadCharVal F (f.eval α))
        (fun α ↦ quadCharVal F (g.eval α)) : ℝ) ≤ (1 / 2 - ε) * q := hlt.le
    have hd1 : 1 ≤ d := one_le_of_monic_ne hf_m hg_m hfd hgd hne
    set s : ℝ := Real.sqrt q
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg q; have hs_sq : s ^ 2 = q := Real.sq_sqrt hqpos.le
    have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hε_lt : ε / 8 < 1 / 16 := by linarith
    have hs_gt : 16 < s := by
      by_contra hle; push Not at hle
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ε / 8)
      linarith
    set M : ℕ := Nat.ceil ((2 * (d : ℝ)) / ε) + 1; set c : ℕ := d
    set γ : ℝ := 1 / 2 - ε; set h : ℕ := d * M
    set k : ℕ := Nat.floor ((2 / ε) * ((d : ℝ) * M + 1)) + 1
    have hMpos_r : (0 : ℝ) < M := by positivity
    have hM_gt : (2 * (d : ℝ)) / ε < M := lt_ceil_add_one_div _
    have hd_div : (2 * (d : ℝ)) / ε ≤ s / 4 := by rw [div_le_iff₀ hε]; linarith
    have hM_le : (M : ℝ) ≤ s / 4 + 2 := ceil_add_one_le (by positivity) hd_div
    have hε_inv : 1 / ε ≤ s / 8 := by rw [div_le_iff₀ hε]; linarith
    have hk_gt : (2 / ε) * ((h : ℝ) + 1) < k := by
      rw [show (h : ℝ) = (d : ℝ) * M by dsimp [h]; push_cast; ring]; exact lt_floor_add_one' _
    have hk_le : (k : ℝ) ≤ q / 16 + 3 * s / 4 + 1 := by
      have hfl := floor_add_one_le' (show 0 ≤ (2 / ε) * ((d : ℝ) * M + 1) by positivity)
      have hprod : (2 / ε) * (d : ℝ) * M ≤ (s / 4) * (s / 4 + 2) := by
        rw [show (2 / ε) * (d : ℝ) = (2 * (d : ℝ)) / ε by ring]
        have hd_div_nn : 0 ≤ (2 * (d : ℝ)) / ε := by positivity
        nlinarith only [hd_div, hM_le, hMpos_r, hd_div_nn]
      nlinarith only [hfl, hprod, hε_inv, hs_sq,
        show (2 / ε) * ((d : ℝ) * M + 1) = (2 / ε) * (d : ℝ) * M + 2 * (1 / ε) by ring]
    have hk2M_lt : k + 2 * M < (q + 1) / 2 := by
      have hnat : 2 * (k + 2 * M) < q := by
        exact_mod_cast (show ((2 * (k + 2 * M) : ℕ) : ℝ) < q by
          push_cast; nlinarith only [hk_le, hM_le, hs_gt, hs_sq])
      omega
    have hodd := FiniteField.odd_card_of_char_ne_two hF
    change q % 2 = 1 at hodd
    have hdiv2 : (q - 1) / 2 = q / 2 := by omega
    set w : ℕ := q / 2 + M; set F₁ : F[X] := f ^ w; set G₁ : F[X] := g ^ w
    have hF₁0 : F₁ ≠ 0 := pow_ne_zero w hf_m.ne_zero
    have hG₁0 : G₁ ≠ 0 := pow_ne_zero w hg_m.ne_zero
    have hw_lt_q : w < q := by omega
    have hpow_deg : ∀ {p : F[X]}, p.natDegree ≤ d → (p ^ w).natDegree < c * q := fun hpd ↦
      natDegree_pow_le.trans_lt ((Nat.mul_le_mul_left w hpd).trans_lt
        (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hw_lt_q hd1))
    have hpow_tw : ∀ {p : F[X]}, p.natDegree ≤ d →
        IsTwistedPseudopoly F (fun α ↦ quadCharVal F (p.eval α)) h M (p ^ w) := fun {p} hpd ↦ by
      have hfn : (fun α ↦ powCharVal F 2 (p.eval α) ^ 1) =
          (fun α ↦ quadCharVal F (p.eval α)) := by
        ext α; rw [pow_one, powCharVal_def, hdiv2, quadCharVal_eq_pow hF]
      have hw_eq : 1 * ((Fintype.card F - 1) / 2 + M) = w := by dsimp [w]; rw [one_mul, hdiv2]
      have hp_tw := (isTwistedPseudopoly_pow_char_exponent (F := F) 2 M p 1).mono_h
        (by simpa using Nat.mul_le_mul_right M hpd)
      rwa [hfn, hw_eq] at hp_tw
    have h2d_lt : 2 * (d : ℝ) < ε * M := by linarith [(div_lt_iff₀ hε).mp hM_gt]
    have hcM_imp : (c : ℝ) < (1 - 2 * γ) * M / 2 := by
      rw [show (1 - 2 * γ) * M / 2 = ε * M by dsimp [γ]; ring]; dsimp [c]; linarith
    have hk_imp : (M : ℝ) / ((1 - 2 * γ) * M - 2 * c) * (h + 1) < k := by
      have hdiv : 2 / ((2 : ℝ) * ε) ≤ 2 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε]; linarith
      have h1 : (2 / ((2 : ℝ) * ε)) * ((h : ℝ) + 1) ≤ (2 / ε) * ((h : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      have hres := weil_impureb_hk (m := 2) (c := c) (h := h) (M := M) (k := k) (ε := ε) (γ := γ)
        (by norm_num) hε hMpos_r (by dsimp [γ]; norm_num; ring) h2d_lt (h1.trans_lt hk_gt)
      rwa [show (((2 : ℕ) : ℝ) - 1 - (2 : ℕ) * γ) * M - (2 : ℕ) * c =
        (1 - 2 * γ) * M - 2 * c by norm_num] at hres
    obtain ⟨A, B, hA0, hB0, hApdeg, hBpdeg, hAdeg, hBdeg, hrel⟩ :=
      exists_pseudopoly_eq_mul_of_hammingDist_le hcM_imp hr hF₁0 hG₁0
        (hpow_deg hfd) (hpow_deg hgd) (hpow_tw hfd) (hpow_tw hgd) hk_imp
    obtain ⟨H, hHirr, hmult_ne⟩ := exists_irreducible_polyMult_ne hf_m hg_m hne
    have hsf_le : ∀ {p : F[X]}, Squarefree p → polyMult H p ≤ 1 := fun {p} hp_sf ↦ by
      by_contra hgt
      exact hHirr.not_isUnit
        (hp_sf H (sq H ▸ ((pow_dvd_pow H (by omega)).trans (pow_polyMult_dvd H p))))
    have hmf_le := hsf_le hf_sf; have hmg_le := hsf_le hg_sf
    have hmult_rel : polyMult H A + w * polyMult H f = polyMult H B + w * polyMult H g := by
      have hm1 := congrArg (polyMult H) hrel
      rwa [polyMult_mul hHirr hA0 hF₁0, polyMult_mul hHirr hB0 hG₁0,
        polyMult_pow hHirr hf_m.ne_zero w, polyMult_pow hHirr hg_m.ne_zero w] at hm1
    have hmodA := polyMult_mod_card_le hHirr hA0 hApdeg hAdeg.le
    have hmodB := polyMult_mod_card_le hHirr hB0 hBpdeg hBdeg.le
    have hcontra_case : ∀ {A' B' : F[X]}, polyMult H A' % q ≤ k + M → polyMult H B' % q ≤ k + M →
        polyMult H A' + w = polyMult H B' → False := fun {A' B'} hmodA' hmodB' heq ↦ by
      dsimp [w] at heq
      have hB_div := Nat.div_add_mod (polyMult H B') q
      have h1 : 1 ≤ polyMult H B' / q := by
        by_contra h0
        have hq0 : polyMult H B' / q = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ h0 hp)
        rw [hq0, mul_zero, zero_add] at hB_div
        have hle : q / 2 + M ≤ k + M := by linarith
        omega
      obtain ⟨u, hu⟩ : ∃ u : ℕ, polyMult H B' / q = u + 1 :=
        Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h1)
      have hB_eq : polyMult H B' = q * u + q + polyMult H B' % q := by
        nth_rw 1 [← hB_div]; rw [hu]; ring
      have hq_split : q = (q + 1) / 2 + q / 2 := by omega
      have hrem_ge : M ≤ polyMult H B' % q + (q + 1) / 2 := by omega
      have hrem_lt : polyMult H B' % q + (q + 1) / 2 - M < q := by
        have hk_bound_q : k + M + (q + 1) / 2 < q + M := by omega
        linarith [Nat.sub_add_cancel hrem_ge]
      have hrem_eq : polyMult H A' = q * u + (polyMult H B' % q + (q + 1) / 2 - M) := by
        have hsum_eq : polyMult H A' + (q / 2 + M) =
            q * u + (polyMult H B' % q + (q + 1) / 2) + q / 2 := by
          calc polyMult H A' + (q / 2 + M) = polyMult H B' := heq
            _ = q * u + q + polyMult H B' % q := hB_eq
            _ = q * u + ((q + 1) / 2 + q / 2) + polyMult H B' % q := by rw [← hq_split]
            _ = q * u + (polyMult H B' % q + (q + 1) / 2) + q / 2 := by ring
        have hsum_eq2 : polyMult H A' + M = q * u + (polyMult H B' % q + (q + 1) / 2) := by linarith
        rw [← Nat.add_sub_assoc hrem_ge, ← hsum_eq2, Nat.add_sub_cancel]
      have hA_mod_eq : polyMult H A' % q = polyMult H B' % q + (q + 1) / 2 - M := by
        rw [hrem_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hge_half : (q + 1) / 2 ≤ polyMult H A' % q + M := by
        have := Nat.sub_add_cancel hrem_ge; omega
      linarith [hge_half, hmodA', hk2M_lt]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmf_le with hmf0 | hmf1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmg_le with hmg0 | hmg1
    · omega
    · rw [hmf0, hmg1, mul_zero, add_zero, mul_one] at hmult_rel
      exact hcontra_case hmodB hmodA hmult_rel.symm
    · rw [hmf1, hmg0, mul_one, mul_zero, add_zero] at hmult_rel
      exact hcontra_case hmodA hmodB hmult_rel
    · omega

/-- **Stepanov Weil bound for the `m`-th power residue character (`Section 5.5`)**: for prime `m`
dividing `q - 1` and distinct monic polynomials `f, g : F[X]` of degree at most
`d ≤ (ε / (8 * m ^ 2)) * √q` not divisible by any `m`-th power of an irreducible polynomial,
`hammingDist (powCharVal F m ∘ f.eval) (powCharVal F m ∘ g.eval) ≥ (1 - 1 / m - ε) * q`. -/
theorem hammingDist_powChar_ge_of_monic {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm_prime : m.Prime) (hm_dvd : m ∣ Fintype.card F - 1) {ε : ℝ} (hε : 0 < ε)
    {d : ℕ} (hd : (d : ℝ) ≤ ε / (8 * (m : ℝ) ^ 2) * Real.sqrt (Fintype.card F))
    {f g : F[X]} (hf_m : f.Monic) (hf_core : ∀ H : F[X], Irreducible H → ¬ H ^ m ∣ f)
    (hg_m : g.Monic) (hg_core : ∀ H : F[X], Irreducible H → ¬ H ^ m ∣ g)
    (hfd : f.natDegree ≤ d) (hgd : g.natDegree ≤ d) (hne : f ≠ g) :
    (1 - 1 / (m : ℝ) - ε) * (Fintype.card F : ℝ) ≤
      hammingDist (fun α ↦ powCharVal F m (f.eval α)) (fun α ↦ powCharVal F m (g.eval α)) := by
  set q := Fintype.card F
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hm2 : 2 ≤ m := hm_prime.two_le; have hmpos : (0 : ℝ) < m := by exact_mod_cast hm_prime.pos
  by_cases hε_big : 1 - 1 / (m : ℝ) ≤ ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hqpos.le).trans (Nat.cast_nonneg _)
  · push Not at hε_big; by_contra hlt; push Not at hlt
    have hr_dist : (hammingDist (fun α ↦ powCharVal F m (f.eval α))
        (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ (1 - 1 / (m : ℝ) - ε) * q := hlt.le
    have hd1 : 1 ≤ d := one_le_of_monic_ne hf_m hg_m hfd hgd hne
    have hε_lt1 : ε < 1 := by
      have : 0 < 1 / (m : ℝ) := by positivity
      linarith
    set s : ℝ := Real.sqrt q
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg q; have hs_sq : s ^ 2 = q := Real.sq_sqrt hqpos.le
    have h8m2 : (ε / (8 * (m : ℝ) ^ 2)) * (8 * (m : ℝ) ^ 2) = ε := by field_simp [hmpos.ne']
    have hd_mul : (d : ℝ) * (8 * (m : ℝ) ^ 2) ≤ ε * s := by
      have h1 := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2)
      linarith [show (ε / (8 * (m : ℝ) ^ 2) * s) * (8 * (m : ℝ) ^ 2) = ε * s by
        field_simp [hmpos.ne']]
    have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hs_gt : 8 * (m : ℝ) ^ 2 < s := by
      by_contra hle; push Not at hle
      have h1 := mul_le_mul_of_nonneg_right hd_ge (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hle hε.le
      have h3 := mul_lt_mul_of_pos_right hε_lt1 (by positivity : (0 : ℝ) < 8 * (m : ℝ) ^ 2)
      linarith
    have hq_gt : 64 * m ^ 4 < q := by
      exact_mod_cast (show (64 * (m : ℝ) ^ 4) < q by nlinarith only [hs_gt, hs_sq, hmpos])
    set c : ℕ := (m - 1) * d; set M : ℕ := Nat.ceil ((2 * (c : ℝ)) / ε) + 1
    set γ : ℝ := 1 - 1 / (m : ℝ) - ε; set h : ℕ := c * M
    set k : ℕ := Nat.floor ((2 / ((m : ℝ) * ε)) * ((h : ℝ) + 1)) + 1
    have hc_pos : 1 ≤ c := Nat.mul_pos (by omega) hd1; have hMpos_r : (0 : ℝ) < M := by positivity
    have hc_cast : (c : ℝ) = ((m : ℝ) - 1) * d := by
      dsimp [c]; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    have hM_gt : (2 * (c : ℝ)) / ε < M := lt_ceil_add_one_div _
    have hc_div : (2 * (c : ℝ)) / ε ≤ s / (4 * m) := by
      rw [div_le_div_iff₀ hε (by positivity : (0 : ℝ) < 4 * m)]
      have h1 : (c : ℝ) ≤ (m : ℝ) * d := by
        rw [hc_cast]; nlinarith only [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
      nlinarith only [h1, hd_mul]
    have hM_le : (M : ℝ) ≤ s / (4 * m) + 2 := ceil_add_one_le (by positivity) hc_div
    have hk_gt : (2 / ((m : ℝ) * ε)) * ((h : ℝ) + 1) < k := lt_floor_add_one' _
    set Q : ℕ := (q - 1) / m
    have hq_eq_mQ : q = m * Q + 1 := by
      have h1 := Nat.mul_div_cancel' hm_dvd; have hq1 : 1 ≤ q := Fintype.card_pos
      dsimp [Q]; omega
    have hk_bound : k + m ^ 2 * M + m ≤ Q := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hfl : (k : ℝ) ≤ (2 / ((m : ℝ) * ε)) * ((h : ℝ) + 1) + 1 :=
        floor_add_one_le' (by positivity)
      have hmε_inv : 1 / ((m : ℝ) * ε) ≤ s / (8 * m) := by
        rw [div_le_div_iff₀ (mul_pos hmpos hε) (by positivity : (0 : ℝ) < 8 * m)]
        have h1 := mul_le_mul_of_nonneg_right hd_ge (by positivity : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2)
        nlinarith only [h1, hd_mul, hm_r]
      have hk_le : (k : ℝ) ≤ q / (16 * (m : ℝ) ^ 3) + 3 * s / (4 * m) + 1 := by
        have hprod : (2 / ((m : ℝ) * ε)) * (c : ℝ) * M ≤
            (s / (4 * m) * (1 / (m : ℝ))) * (s / (4 * m) + 2) := by
          have h1 := mul_le_mul_of_nonneg_right
            (mul_le_mul hc_div hM_le hMpos_r.le (by positivity))
            (by positivity : 0 ≤ 1 / (m : ℝ))
          linarith [show (2 / ((m : ℝ) * ε)) * (c : ℝ) * M =
              ((2 * (c : ℝ)) / ε) * M * (1 / (m : ℝ)) by ring,
            show (s / (4 * m) * (1 / (m : ℝ))) * (s / (4 * m) + 2) =
              (s / (4 * m)) * (s / (4 * m) + 2) * (1 / (m : ℝ)) by ring]
        have hsq' : (s / (4 * m) * (1 / (m : ℝ))) * (s / (4 * m)) = q / (16 * (m : ℝ) ^ 3) := by
          rw [← hs_sq]; field_simp [hmpos.ne']; ring
        have hlin' : (s / (4 * m) * (1 / (m : ℝ))) * 2 ≤ s / (2 * m) := by
          have h1m : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hmpos]; exact_mod_cast (by omega : 1 ≤ m)
          have hmul := mul_le_mul_of_nonneg_left h1m (by positivity : 0 ≤ s / (2 * m))
          linarith [show (s / (4 * m) * (1 / (m : ℝ))) * 2 = (s / (2 * m)) * (1 / (m : ℝ)) by ring]
        have hexp : (s / (4 * m) * (1 / (m : ℝ))) * (s / (4 * m) + 2) =
            (s / (4 * m) * (1 / (m : ℝ))) * (s / (4 * m)) +
            (s / (4 * m) * (1 / (m : ℝ))) * 2 := by ring
        linarith [hexp, show (2 / ((m : ℝ) * ε)) * ((h : ℝ) + 1) =
            (2 / ((m : ℝ) * ε)) * (c : ℝ) * M + 2 * (1 / ((m : ℝ) * ε)) by
              dsimp [h]; push_cast; ring,
          show 2 * (s / (8 * (m : ℝ))) = s / (4 * (m : ℝ)) by ring,
          show s / (2 * m) + s / (4 * m) = 3 * s / (4 * m) by ring]
      have h1 : (m : ℝ) * (k : ℝ) ≤ q / (16 * (m : ℝ) ^ 2) + 3 * s / 4 + m := by
        have := mul_le_mul_of_nonneg_left hk_le hmpos.le
        have hmul_r : (m : ℝ) * (q / (16 * (m : ℝ) ^ 3) + 3 * s / (4 * m) + 1) =
            q / (16 * (m : ℝ) ^ 2) + 3 * s / 4 + m := by field_simp [hmpos.ne']
        linarith
      have h2 : (m : ℝ) * ((m : ℝ) ^ 2 * M + m) ≤
          (m : ℝ) ^ 2 * s / 4 + 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ (m : ℝ) ^ 3)
        have hmul_r : (m : ℝ) ^ 3 * (s / (4 * m) + 2) = (m : ℝ) ^ 2 * s / 4 + 2 * (m : ℝ) ^ 3 := by
          field_simp [hmpos.ne']
        linarith
      have h3 : q / (16 * (m : ℝ) ^ 2) ≤ q / 64 :=
        div_le_div_of_nonneg_left hqpos.le (by positivity) (by nlinarith only [hm_r])
      have hs_gt32 : 32 < s := by nlinarith only [hs_gt, hm_r]
      have hs_q1 : s < q / 32 := by nlinarith only [hs_gt32, hs_sq]
      have hs_q2 : (m : ℝ) ^ 2 * s < q / 8 := by nlinarith only [hs_gt, hs_sq, hm_r, hs_nonneg]
      have hq4 : 64 * (m : ℝ) ^ 4 < q := by exact_mod_cast hq_gt
      have h5 : (m : ℝ) + 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 + 1 < q / 8 := by nlinarith only [hm_r, hq4]
      have hnat_lt : m * (k + m ^ 2 * M + m) + 1 < m * Q + 1 := by
        rw [← hq_eq_mQ]
        exact_mod_cast (show ((m * (k + m ^ 2 * M + m) + 1 : ℕ) : ℝ) < q by push_cast; linarith)
      exact (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hnat_lt)).le
    set w : ℕ := Q + M
    have hw_lt_q : w < q := by
      have hM_le_Q : M ≤ Q := calc
        M = 1 * M := (one_mul M).symm
        _ ≤ m ^ 2 * M := Nat.mul_le_mul_right M (Nat.one_le_pow 2 m hm_prime.pos)
        _ ≤ Q := Nat.le_trans (Nat.le_add_left _ k) (hk_bound.trans' (Nat.le_add_right _ m))
      have h2Q : 2 * Q ≤ m * Q := Nat.mul_le_mul_right Q hm2
      dsimp [w]; omega
    have hsum_i : ∀ i : Fin m, i.1 + (m - 1 - i.1) = m - 1 := fun i ↦ Nat.add_sub_cancel' (by omega)
    let r : Fin m → F → F := fun i α ↦
      powCharVal F m (f.eval α) ^ i.1 * powCharVal F m (g.eval α) ^ (m - 1 - i.1)
    let F_poly : Fin m → F[X] := fun i ↦ f ^ (i.1 * w) * g ^ ((m - 1 - i.1) * w)
    have hF_poly_ne0 : ∀ i : Fin m, F_poly i ≠ 0 := fun i ↦
      mul_ne_zero (pow_ne_zero _ hf_m.ne_zero) (pow_ne_zero _ hg_m.ne_zero)
    have hF_poly_deg : ∀ i : Fin m, (F_poly i).natDegree < c * q := fun i ↦ by
      calc (F_poly i).natDegree
          ≤ (f ^ (i.1 * w)).natDegree + (g ^ ((m - 1 - i.1) * w)).natDegree := natDegree_mul_le
        _ ≤ (i.1 * w) * f.natDegree + ((m - 1 - i.1) * w) * g.natDegree :=
            add_le_add natDegree_pow_le natDegree_pow_le
        _ ≤ (i.1 * w) * d + ((m - 1 - i.1) * w) * d :=
            add_le_add (Nat.mul_le_mul_left _ hfd) (Nat.mul_le_mul_left _ hgd)
        _ = (i.1 + (m - 1 - i.1)) * d * w := by ring
        _ = c * w := by rw [hsum_i i]
        _ < c * q := Nat.mul_lt_mul_of_pos_left hw_lt_q hc_pos
    have hF_poly_tw : ∀ i : Fin m, IsTwistedPseudopoly F (r i) h M (F_poly i) := fun i ↦
      ((isTwistedPseudopoly_pow_char_exponent (F := F) m M f i.1).mul
        (isTwistedPseudopoly_pow_char_exponent (F := F) m M g (m - 1 - i.1))).mono_h <| by
        calc i.1 * f.natDegree * M + (m - 1 - i.1) * g.natDegree * M
            ≤ i.1 * d * M + (m - 1 - i.1) * d * M :=
              add_le_add (Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hfd))
                (Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hgd))
          _ = (i.1 + (m - 1 - i.1)) * d * M := by ring
          _ = h := by rw [hsum_i i]
    have hnum_γ : (m : ℝ) - 1 - m * γ = m * ε := by dsimp [γ]; field_simp [hmpos.ne']; ring
    have h2c_lt : 2 * (c : ℝ) < ε * M := by linarith [(div_lt_iff₀ hε).mp hM_gt]
    have hcM_imp : (c : ℝ) < (((m : ℝ) - 1 - m * γ) / m) * M := by
      rw [hnum_γ, mul_div_cancel_left₀ _ hmpos.ne']; linarith
    have hr_imp : ((Finset.univ.filter fun α : F ↦ ∃ i j : Fin m, r i α ≠ r j α).card : ℝ) ≤
        γ * q := by
      have hsub : (Finset.univ.filter fun α : F ↦ ∃ i j : Fin m, r i α ≠ r j α) ⊆
          Finset.univ.filter fun α : F ↦
            powCharVal F m (f.eval α) ≠ powCharVal F m (g.eval α) := by
        intro α hα; rw [Finset.mem_filter] at hα ⊢; refine ⟨Finset.mem_univ α, fun heq ↦ ?_⟩
        obtain ⟨i, j, hij⟩ := hα.2; apply hij; dsimp only [r]
        rw [heq, ← pow_add, ← pow_add, hsum_i i, hsum_i j]
      rw [hammingDist_eq_card_filter_ne] at hr_dist
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hr_dist
    have hk_imp := weil_impureb_hk hmpos hε hMpos_r hnum_γ h2c_lt hk_gt
    obtain ⟨A, hAnz, hApdeg, hAdeg, hsum⟩ :=
      exists_sum_mul_eq_zero_of_disagree_card_le hcM_imp hr_imp hF_poly_deg hF_poly_tw hk_imp
    obtain ⟨H, hHirr, hmult_ne⟩ := exists_irreducible_polyMult_ne hf_m hg_m hne
    have hmf_lt : polyMult H f < m := by
      by_contra hge; exact hf_core H hHirr ((pow_dvd_pow H (by omega)).trans (pow_polyMult_dvd H f))
    have hmg_lt : polyMult H g < m := by
      by_contra hge; exact hg_core H hHirr ((pow_dvd_pow H (by omega)).trans (pow_polyMult_dvd H g))
    let n : Fin m → ℕ := fun i ↦ i.1 * polyMult H f + (m - 1 - i.1) * polyMult H g
    let ν : Fin m → ℕ := fun i ↦ polyMult H (A i * F_poly i)
    let S_nz : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ A i ≠ 0
    have hSnz_ne : S_nz.Nonempty := by
      obtain ⟨i, hi⟩ := hAnz; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image S_nz ν hSnz_ne
    have hi₀_ne0 : A i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hex_tie : ∃ j : Fin m, j ≠ i₀ ∧ A j ≠ 0 ∧ ν j = ν i₀ := by
      by_contra hnot; push Not at hnot
      have hdvd_sum : H ^ (ν i₀ + 1) ∣ ∑ j ∈ Finset.univ.erase i₀, A j * F_poly j := by
        refine Finset.dvd_sum fun j hj ↦ ?_; have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        by_cases hAj : A j = 0; · simp [hAj]
        · have hle := hi₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hAj⟩)
          have hne' := hnot j hji hAj; dsimp only [ν] at hle hne' ⊢
          exact (pow_dvd_pow H (by omega)).trans (pow_polyMult_dvd H (A j * F_poly j))
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ A j * F_poly j) (Finset.mem_univ i₀)
      have hsum' : A i₀ * F_poly i₀ + ∑ j ∈ Finset.univ.erase i₀, A j * F_poly j = 0 := by
        rw [hsplit]; exact hsum
      have heq_neg : A i₀ * F_poly i₀ = -∑ j ∈ Finset.univ.erase i₀, A j * F_poly j :=
        eq_neg_of_add_eq_zero_left hsum'
      have hdvd_neg : H ^ (ν i₀ + 1) ∣ A i₀ * F_poly i₀ := by
        rw [heq_neg]; exact dvd_neg.mpr hdvd_sum
      exact not_pow_succ_polyMult_dvd hHirr (mul_ne_zero hi₀_ne0 (hF_poly_ne0 i₀)) hdvd_neg
    obtain ⟨j, hji₀, hAj_ne0, hν_eq⟩ := hex_tie
    have hν_formula : ∀ i : Fin m, A i ≠ 0 → ν i = polyMult H (A i) + n i * w := fun i hAi ↦ by
      dsimp only [ν, F_poly, n]
      rw [polyMult_mul hHirr hAi (hF_poly_ne0 i),
        polyMult_mul hHirr (pow_ne_zero _ hf_m.ne_zero) (pow_ne_zero _ hg_m.ne_zero),
        polyMult_pow hHirr hf_m.ne_zero, polyMult_pow hHirr hg_m.ne_zero]; ring
    have hα_mod : ∀ i : Fin m, A i ≠ 0 → polyMult H (A i) % q ≤ k + M := fun i hAi ↦
      polyMult_mod_card_le hHirr hAi (hApdeg i) (hAdeg i).le
    have hn_le : ∀ i : Fin m, n i ≤ (m - 1) ^ 2 := fun i ↦ by
      dsimp only [n]
      calc i.1 * polyMult H f + (m - 1 - i.1) * polyMult H g
          ≤ i.1 * (m - 1) + (m - 1 - i.1) * (m - 1) :=
            add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
        _ = (i.1 + (m - 1 - i.1)) * (m - 1) := by ring
        _ = (m - 1) ^ 2 := by rw [hsum_i i, sq]
    have hM_le_m2 : (m - 1) ^ 2 * M + M ≤ m ^ 2 * M := by
      have hm2_le : (m - 1) ^ 2 + 1 ≤ m ^ 2 := by
        cases m with | zero => omega | succ r => simp [sq]; ring_nf; omega
      calc (m - 1) ^ 2 * M + M = ((m - 1) ^ 2 + 1) * M := by ring
        _ ≤ m ^ 2 * M := Nat.mul_le_mul_right M hm2_le
    have ha_le : ∀ i : Fin m, n i / m ≤ n i * M := fun i ↦
      (Nat.div_le_self (n i) m).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hk_lt_Q : k + m ^ 2 * M < Q := (Nat.lt_add_of_pos_right hm_prime.pos).trans_le hk_bound
    have hν_mod : ∀ i : Fin m, A i ≠ 0 →
        ν i % q = polyMult H (A i) % q + (n i % m) * Q + n i * M - n i / m := fun i hAi ↦ by
      have hα_div := Nat.div_add_mod (polyMult H (A i)) q
      have hn_div := Nat.div_add_mod (n i) m; have hni_le := hn_le i; have ha_le_nM := ha_le i
      have hαm := hα_mod i hAi
      have hbmQ : (n i % m) * Q ≤ (m - 1) * Q :=
        Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt (Nat.mod_lt (n i) hm_prime.pos))
      have hnM : n i * M ≤ (m - 1) ^ 2 * M := Nat.mul_le_mul_right M hni_le
      have hmQ_lt : (m - 1) * Q + Q = m * Q := by rw [← Nat.succ_mul]; congr 1; omega
      have hrem_lt : polyMult H (A i) % q + (n i % m) * Q + n i * M - n i / m < q := by
        refine (Nat.sub_le _ _).trans_lt ?_
        calc polyMult H (A i) % q + (n i % m) * Q + n i * M
            ≤ (k + M) + (m - 1) * Q + (m - 1) ^ 2 * M :=
              add_le_add (add_le_add hαm hbmQ) hnM
          _ = (m - 1) * Q + (k + ((m - 1) ^ 2 * M + M)) := by ring
          _ ≤ (m - 1) * Q + (k + m ^ 2 * M) :=
              Nat.add_le_add_left (Nat.add_le_add_left hM_le_m2 k) _
          _ < (m - 1) * Q + Q := Nat.add_lt_add_left hk_lt_Q _
          _ = m * Q := hmQ_lt
          _ < m * Q + 1 := Nat.lt_succ_self _
          _ = q := hq_eq_mQ.symm
      have hν_eq_q : ν i = q * (polyMult H (A i) / q + n i / m) +
          (polyMult H (A i) % q + (n i % m) * Q + n i * M - n i / m) := by
        set αq := polyMult H (A i) / q
        set αr := polyMult H (A i) % q
        set nq := n i / m
        set nr := n i % m
        rw [hν_formula i hAi]; dsimp [w]
        have hle := ha_le_nM.trans (Nat.le_add_left _ (αr + nr * Q))
        have hadd : polyMult H (A i) + n i * (Q + M) + nq =
            q * (αq + nq) + (αr + nr * Q + n i * M - nq) + nq := by
          rw [Nat.add_assoc (q * (αq + nq)), Nat.sub_add_cancel hle]
          calc polyMult H (A i) + n i * (Q + M) + nq
              = (q * αq + αr) + ((m * nq + nr) * Q + n i * M) + nq := by
                rw [hα_div, mul_add (n i) Q M]; nth_rw 1 [← hn_div]
            _ = (q * αq + αr) + ((m * Q + 1) * nq + nr * Q + n i * M) := by ring
            _ = q * (αq + nq) + (αr + nr * Q + n i * M) := by rw [← hq_eq_mQ]; ring
        exact Nat.add_right_cancel hadd
      rw [hν_eq_q, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hb_eq : n j % m = n i₀ % m := by
      have hmod_eq : polyMult H (A j) % q + (n j % m) * Q + n j * M - n j / m =
          polyMult H (A i₀) % q + (n i₀ % m) * Q + n i₀ * M - n i₀ / m := by
        rw [← hν_mod j hAj_ne0, ← hν_mod i₀ hi₀_ne0, hν_eq]
      have hrem_lt : ∀ i : Fin m, A i ≠ 0 →
          polyMult H (A i) % q + n i * M - n i / m < Q := fun i hAi ↦ by
        refine (Nat.sub_le _ _).trans_lt ?_
        calc polyMult H (A i) % q + n i * M
            ≤ (k + M) + (m - 1) ^ 2 * M :=
              add_le_add (hα_mod i hAi) (Nat.mul_le_mul_right M (hn_le i))
          _ = k + ((m - 1) ^ 2 * M + M) := by ring
          _ ≤ k + m ^ 2 * M := Nat.add_le_add_left hM_le_m2 k
          _ < Q := hk_lt_Q
      have hj_le : n j / m ≤ polyMult H (A j) % q + n j * M :=
        (ha_le j).trans (Nat.le_add_left _ _)
      have hi_le : n i₀ / m ≤ polyMult H (A i₀) % q + n i₀ * M :=
        (ha_le i₀).trans (Nat.le_add_left _ _)
      have hperm : ∀ a b c d : ℕ, d ≤ a + c → b + (a + c - d) = a + b + c - d := fun a b c d hd ↦ by
        rw [← Nat.add_sub_assoc hd, show b + (a + c) = a + b + c by ring]
      have hadd_eq : (n j % m) * Q + (polyMult H (A j) % q + n j * M - n j / m) =
          (n i₀ % m) * Q + (polyMult H (A i₀) % q + n i₀ * M - n i₀ / m) := by
        rw [hperm _ _ _ _ hj_le, hperm _ _ _ _ hi_le]
        exact hmod_eq
      exact eq_of_mul_add_eq_of_lt (hrem_lt j hAj_ne0) (hrem_lt i₀ hi₀_ne0) hadd_eq
    have hdvd_diff : (m : ℤ) ∣ ((j.1 : ℤ) - (i₀.1 : ℤ)) *
        ((polyMult H f : ℤ) - (polyMult H g : ℤ)) := by
      have hnz : ∀ i : Fin m, (n i : ℤ) =
          (i.1 : ℤ) * polyMult H f + ((m : ℤ) - 1 - i.1) * polyMult H g := fun i ↦ by
        dsimp only [n]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : i.1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m)]; simp
      have hdvd_n := dvd_sub_of_mod_eq hb_eq
      rw [hnz j, hnz i₀] at hdvd_n; convert hdvd_n using 1; ring
    rcases (Nat.prime_iff_prime_int.mp hm_prime).dvd_or_dvd hdvd_diff with h1 | h2
    · exact hji₀ (Fin.ext (eq_of_dvd_sub_of_lt j.isLt i₀.isLt h1))
    · exact hmult_ne (eq_of_dvd_sub_of_lt hmf_lt hmg_lt h2)

private lemma isGuidedPseudopoly_fieldTracePoly_comp_pow {F : Type*} [Field F] [Fintype F]
    {p b : ℕ} [Fact p.Prime] [CharP F p] {f : F[X]} {d : ℕ} (hd : f.natDegree ≤ d) (M : ℕ) :
    ∀ n : ℕ, IsGuidedPseudopoly F (fun α ↦ fieldTraceVal F p b (f.eval α)) (n * d * M) M
      (((fieldTracePoly F p b).comp f) ^ n)
  | 0 => (isGuidedPseudopoly_iff _ _ _ _ _).mpr fun l _ ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · exact ⟨1, by simp, fun α _ ↦ by rw [pow_zero, eval_pseudoDeriv, hasseDeriv_zero', eval_one]⟩
    · exact ⟨0, by simp, fun α _ ↦ by
        rw [pow_zero, eval_pseudoDeriv, hasseDeriv_apply_one l hlpos, eval_zero]⟩
  | n + 1 => (isGuidedPseudopoly_iff _ _ _ _ _).mpr fun l hl ↦ by
    classical
    set P : F[X] := (fieldTracePoly F p b).comp f
    set r : F → F := fun α ↦ fieldTraceVal F p b (f.eval α)
    have ih := isGuidedPseudopoly_fieldTracePoly_comp_pow (F := F) (p := p) (b := b) hd M n
    have hU : ∀ i : ℕ, ∃ U : F[X], i < M →
        U.natDegree ≤ n * d * M ∧ ∀ α : F, r α = 0 → (pseudoDeriv F i (P ^ n)).eval α = U.eval α :=
      fun i ↦ if hi : i < M then
        let ⟨U, h1, h2⟩ := (isGuidedPseudopoly_iff _ _ _ _ _).mp ih i hi; ⟨U, fun _ ↦ ⟨h1, h2⟩⟩
      else ⟨0, fun h ↦ absurd h hi⟩
    choose U hU_spec using hU
    refine ⟨∑ ij ∈ (Finset.antidiagonal l).erase (l, 0), U ij.1 * pseudoDeriv F ij.2 P, ?_, ?_⟩
    · refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
      have hne0 : ij ≠ (l, 0) := (Finset.mem_erase.mp hij).1
      have hsum_ij := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
      have hij2_pos : 1 ≤ ij.2 := by by_contra h0; apply hne0; ext <;> omega
      have h2 : (pseudoDeriv F ij.2 P).natDegree ≤ d * M :=
        (natDegree_pseudoDeriv_le_hasseDeriv F ij.2 P).trans
          ((natDegree_hasseDeriv_comp_fieldTracePoly_le b hd hij2_pos).trans
            (Nat.mul_le_mul_left d (by omega)))
      have h_eq : n * d * M + d * M = (n + 1) * d * M := by ring
      exact (natDegree_mul_le).trans ((add_le_add (hU_spec ij.1 (by omega)).1 h2).trans (by omega))
    · intro α hr0
      have hmem0 : (l, 0) ∈ Finset.antidiagonal l := Finset.mem_antidiagonal.mpr (add_zero l)
      rw [pow_succ, eval_pseudoDeriv_mul, ← Finset.add_sum_erase _ _ hmem0]
      have hP0 : (pseudoDeriv F 0 P).eval α = 0 := by
        rw [eval_pseudoDeriv, hasseDeriv_zero', eval_comp, eval_fieldTracePoly]; exact hr0
      dsimp only at *
      rw [hP0, mul_zero, zero_add, ← coe_evalRingHom, map_sum, coe_evalRingHom]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hsum_ij := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hij).2
      rw [eval_mul, (hU_spec ij.1 (by omega)).2 α hr0]

/-- **Stepanov additive Weil bound (`Section 5.5`, zero-set bound)**: over a finite field `F` of
prime characteristic `p` and cardinality `q = p ^ b`, for a nonzero polynomial `f : F[X]` of degree
at most `d ≤ (ε / (4 * p)) * √q` supported only on exponents coprime to `p`, at most
`(1 / p + ε) * q` elements `α : F` satisfy `fieldTraceVal F p b (f.eval α) = 0`. -/
theorem card_filter_fieldTraceVal_eq_zero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p b : ℕ} (hp : p.Prime) (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b)
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : (d : ℝ) ≤ ε / (4 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    {f : F[X]} (hf0 : f ≠ 0) (hfd : f.natDegree ≤ d)
    (hcop : ∀ n : ℕ, f.coeff n ≠ 0 → Nat.Coprime n p) :
    ((Finset.univ.filter fun α : F ↦ fieldTraceVal F p b (f.eval α) = 0).card : ℝ) ≤
      (1 / (p : ℝ) + ε) * Fintype.card F := by
  classical
  set q := Fintype.card F
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := F)
  have hp2 : 2 ≤ p := hp.two_le; have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set S : Finset F := Finset.univ.filter fun α : F ↦ fieldTraceVal F p b (f.eval α) = 0
  by_contra hlt; push Not at hlt
  have hS_le_q : (S.card : ℝ) ≤ q := by exact_mod_cast Finset.card_le_univ S
  have hε_lt1 : ε < 1 := by
    have : 0 < 1 / (p : ℝ) := by positivity
    nlinarith only [hlt, hS_le_q, hqpos, this]
  have hdeg_cop : Nat.Coprime f.natDegree p := hcop f.natDegree (leadingCoeff_ne_zero.mpr hf0)
  have hfdeg_pos : 1 ≤ f.natDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hp.ne_one (by simpa [h0] using hdeg_cop)
  have hd1 : 1 ≤ d := hfdeg_pos.trans hfd
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 ↦ by
    have h1 : 1 < q := Fintype.one_lt_card; simp [hcard, hb0] at h1
  set Q : ℕ := p ^ (b - 1)
  have hq_eq_pQ : q = p * Q := by rw [hcard, ← pow_succ', Nat.sub_add_cancel hb1]
  have hQpos : 1 ≤ Q := Nat.one_le_pow _ _ hp.pos
  set F_tr : F[X] := (fieldTracePoly F p b).comp f
  obtain ⟨hFtr_deg, hFtr_lc⟩ := natDegree_and_leadingCoeff_fieldTracePoly_comp hp2 hb1 hfdeg_pos
  have hFtr_ne0 : F_tr ≠ 0 := leadingCoeff_ne_zero.mp (by
    rw [hFtr_lc]; exact pow_ne_zero Q (leadingCoeff_ne_zero.mpr hf0))
  set s : ℝ := Real.sqrt q
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg q; have hs_sq : s ^ 2 = q := Real.sq_sqrt hqpos.le
  have hd_mul : (d : ℝ) * (4 * (p : ℝ)) ≤ ε * s := by
    have h1 := mul_le_mul_of_nonneg_right hd (show (0 : ℝ) ≤ 4 * (p : ℝ) by positivity)
    linarith [show ε / (4 * (p : ℝ)) * s * (4 * (p : ℝ)) = ε * s by field_simp [hppos.ne']]
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hs_gt : 4 * (p : ℝ) < s := by
    by_contra hle; push Not at hle
    have h1 := mul_le_mul_of_nonneg_right hd_ge (by positivity : (0 : ℝ) ≤ 4 * (p : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hle hε.le
    have h3 := mul_lt_mul_of_pos_right hε_lt1 (by positivity : (0 : ℝ) < 4 * (p : ℝ))
    linarith
  set M : ℕ := Nat.ceil ((2 * (d : ℝ)) / ε) + 1; set L : ℕ := S.card * M - d * q
  set h : ℕ := p * d * M; set k : ℕ := Nat.floor (2 * (d : ℝ) * M / ε) + 1
  have hMpos_r : (0 : ℝ) < M := by positivity
  have hM_gt : 2 * (d : ℝ) / ε < M := lt_ceil_add_one_div _
  have hd_div : 2 * (d : ℝ) / ε ≤ s / (2 * (p : ℝ)) := by
    rw [div_le_div_iff₀ hε (by positivity : (0 : ℝ) < 2 * (p : ℝ))]; linarith [hd_mul]
  have hM_le : (M : ℝ) ≤ s / (2 * (p : ℝ)) + 2 := ceil_add_one_le (by positivity) hd_div
  have hk_gt : 2 * (d : ℝ) * M / ε < k := lt_floor_add_one' _
  have hk_lt_Q : k < Q := by
    have hfl : (k : ℝ) ≤ 2 * (d : ℝ) * M / ε + 1 := floor_add_one_le' (by positivity)
    have hprod : 2 * (d : ℝ) * M / ε ≤ (s / (2 * (p : ℝ))) * (s / (2 * (p : ℝ)) + 2) := by
      rw [show 2 * (d : ℝ) * M / ε = (2 * (d : ℝ) / ε) * M by ring]
      exact mul_le_mul hd_div hM_le hMpos_r.le (by positivity)
    have hsq' : (s / (2 * (p : ℝ))) * (s / (2 * (p : ℝ))) = q / (4 * (p : ℝ) ^ 2) := by
      rw [← hs_sq]; field_simp [hppos.ne']; ring
    have hlin' : (s / (2 * (p : ℝ))) * 2 = s / (p : ℝ) := by field_simp [hppos.ne']
    have hk_le : (k : ℝ) ≤ q / (4 * (p : ℝ) ^ 2) + s / (p : ℝ) + 1 := by linarith
    have hp_r : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have h1 : (p : ℝ) * k ≤ q / (4 * (p : ℝ)) + s + p := by
      have := mul_le_mul_of_nonneg_left hk_le hppos.le
      linarith [show (p : ℝ) * (q / (4 * (p : ℝ) ^ 2) + s / (p : ℝ) + 1) =
        q / (4 * (p : ℝ)) + s + p by field_simp [hppos.ne']]
    have h2 : q / (4 * (p : ℝ)) ≤ q / 8 :=
      div_le_div_of_nonneg_left hqpos.le (by positivity) (by linarith)
    have hs_gt8 : 8 < s := by nlinarith only [hs_gt, hp_r]
    have h3 : s < q / 8 := by nlinarith only [hs_gt8, hs_sq]
    have h4 : (p : ℝ) < q / 32 := by nlinarith only [hs_gt, hs_sq, hp_r]
    have hpk_lt : p * k < p * Q := by
      rw [← hq_eq_pQ]; exact_mod_cast (show ((p * k : ℕ) : ℝ) < q by push_cast; linarith)
    exact Nat.lt_of_mul_lt_mul_left hpk_lt
  have hk_lt_q : k < q := by have : Q ≤ p * Q := Nat.le_mul_of_pos_left Q hp.pos; omega
  have h2d_lt_εM : 2 * (d : ℝ) < ε * M := by linarith [(div_lt_iff₀ hε).mp hM_gt]
  have hSM_gt : (q : ℝ) / p * M + 2 * (d : ℝ) * q < (S.card : ℝ) * M := by
    have h1 := mul_lt_mul_of_pos_right hlt hMpos_r
    linarith [show (1 / (p : ℝ) + ε) * q * M = (q : ℝ) / p * M + ε * M * q by ring,
      show 2 * (d : ℝ) * q < ε * M * q by nlinarith only [h2d_lt_εM, hqpos]]
  have hL_lt_nat : d * q < S.card * M := by
    exact_mod_cast (show ((d * q : ℕ) : ℝ) < ((S.card * M : ℕ) : ℝ) by
      push_cast; nlinarith only [hSM_gt, hqpos, hMpos_r, hppos,
        show (0 : ℝ) ≤ (q : ℝ) / p * M by positivity])
  have hL_cast : (L : ℝ) = (S.card : ℝ) * M - (d : ℝ) * q := by
    dsimp [L]; rw [Nat.cast_sub hL_lt_nat.le, Nat.cast_mul, Nat.cast_mul]
  have hLpos : 1 ≤ L := by dsimp [L]; exact Nat.sub_pos_of_lt hL_lt_nat
  have hdim : M * (h + k + 1) * q < p * L * (k + 1) := by
    have hpL_gt : (q : ℝ) * M + (p * ε / 2) * q * M < (p : ℝ) * L := by
      have h1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt hMpos_r) hppos
      rw [show (p : ℝ) * ((1 / (p : ℝ) + ε) * q * M) = (q : ℝ) * M + (p * ε) * q * M by
        field_simp [hppos.ne']] at h1
      have h3 : (p : ℝ) * (d : ℝ) * q < (p * ε / 2) * q * M := by
        nlinarith only [h2d_lt_εM, show (0 : ℝ) < (p : ℝ) * q / 2 by positivity]
      calc (q : ℝ) * M + (p * ε / 2) * q * M
          < (p : ℝ) * ((S.card : ℝ) * M) - (p : ℝ) * (d : ℝ) * q := by
            linarith [h1, h3,
              show (p * ε) * q * M - (p * ε / 2) * q * M = (p * ε / 2) * q * M by ring]
        _ = (p : ℝ) * L := by rw [hL_cast]; ring
    have hεk_gt : 2 * (d : ℝ) * M < ε * k := by linarith [(div_lt_iff₀ hε).mp hk_gt]
    have hh_lt : (h : ℝ) < (p * ε / 2) * k := by
      rw [show (h : ℝ) = (p : ℝ) * (d : ℝ) * M by dsimp [h]; push_cast; ring]
      nlinarith only [hεk_gt, hppos]
    have h1 := mul_lt_mul_of_pos_right hpL_gt (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    have h2 := mul_lt_mul_of_pos_right hh_lt (mul_pos hqpos hMpos_r)
    exact_mod_cast (show ((M * (h + k + 1) * q : ℕ) : ℝ) < ((p * L * (k + 1) : ℕ) : ℝ) by
      push_cast; nlinarith only [h1, h2, show (0 : ℝ) < (p * ε / 2) * q * M by positivity])
  have : Fact p.Prime := ⟨hp⟩; have : CharP F p := hF ▸ ringChar.charP F
  have hU_exists : ∀ (i : Fin p) (l : ℕ), ∃ U : F[X], l < M →
      U.natDegree ≤ h ∧ (∀ α : F, fieldTraceVal F p b (f.eval α) = 0 →
        (pseudoDeriv F l (F_tr ^ i.1)).eval α = U.eval α) := fun i l ↦
    if hl : l < M then
      let ⟨U, hdU, heU⟩ := (isGuidedPseudopoly_iff _ _ _ _ _).mp
        ((isGuidedPseudopoly_fieldTracePoly_comp_pow (F := F) (p := p) (b := b)
          hfd M i.1).mono_h (Nat.mul_le_mul_right M (Nat.mul_le_mul_right d i.isLt.le))) l hl
      ⟨U, fun _ ↦ ⟨hdU, heU⟩⟩
    else ⟨0, fun hlt ↦ absurd hlt hl⟩
  choose U hU_spec using hU_exists
  obtain ⟨A, hAnz, hApdeg, hAdeg, hlin⟩ :=
    exists_fin_baseLambda_linear_vanish hLpos hk_lt_q U (fun i l hl ↦ (hU_spec i l hl).1) hdim
  set B : F[X] := ∑ i : Fin p, A i * F_tr ^ i.1
  have hB_deg : B.natDegree < S.card * M := by
    have hSpos : 0 < S.card := Nat.pos_of_ne_zero fun h0 ↦ by simp [L, h0] at hLpos
    refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
    refine ⟨Nat.mul_pos hSpos (Nat.succ_pos _), fun i _ ↦ ?_⟩
    change (A i * F_tr ^ i.1).natDegree < S.card * M
    by_cases hAi : A i = 0
    · rw [hAi, zero_mul, natDegree_zero]; exact Nat.mul_pos hSpos (Nat.succ_pos _)
    · calc (A i * F_tr ^ i.1).natDegree
          ≤ (A i).natDegree + (F_tr ^ i.1).natDegree := natDegree_mul_le
        _ ≤ (A i).natDegree + i.1 * F_tr.natDegree := Nat.add_le_add_left natDegree_pow_le _
        _ < L + p * (d * Q) := by
            rw [hFtr_deg]
            exact Nat.add_lt_add (hAdeg i) (Nat.mul_lt_mul_of_lt_of_le' i.isLt
              (Nat.mul_le_mul_right Q hfd) (Nat.mul_pos hfdeg_pos hQpos))
        _ = S.card * M := by
            have hpQ : p * (d * Q) = d * q := by rw [hq_eq_pQ]; ring
            rw [hpQ]; dsimp [L]; omega
  have hvan : ∀ α ∈ S, ∀ l < M, (hasseDeriv l B).eval α = 0 := by
    intro α hα l hl; rw [← eval_pseudoDeriv]
    have hr0 : fieldTraceVal F p b (f.eval α) = 0 := (Finset.mem_filter.mp hα).2
    have hsum_eval : (pseudoDeriv F l B).eval α =
        (∑ i : Fin p, ∑ ab ∈ Finset.antidiagonal l,
          pseudoDeriv F ab.1 (A i) * U i ab.2).eval α := by
      dsimp only [B]; rw [eval_pseudoDeriv, map_sum, ← coe_evalRingHom, map_sum, coe_evalRingHom,
        ← coe_evalRingHom, map_sum, coe_evalRingHom]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← eval_pseudoDeriv, eval_pseudoDeriv_mul, ← coe_evalRingHom, map_sum, coe_evalRingHom]
      refine Finset.sum_congr rfl fun ab hab ↦ ?_; rw [Finset.mem_antidiagonal] at hab
      rw [eval_mul, (hU_spec i ab.2 (by omega)).2 α hr0]
    rw [hsum_eval, hlin l hl, eval_zero]
  have hB0 : B = 0 := eq_zero_of_forall_eval_hasseDeriv_eq_zero_of_natDegree_lt hvan hB_deg
  let S_nz : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ A i ≠ 0
  have hSnz_ne : S_nz.Nonempty := by
    obtain ⟨i, hi⟩ := hAnz; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hterm_ne0 : ∀ i ∈ S_nz, A i * F_tr ^ i.1 ≠ 0 := fun i hi ↦
    mul_ne_zero (Finset.mem_filter.mp hi).2 (pow_ne_zero _ hFtr_ne0)
  have hAr : ∀ i : Fin p, (A i).natDegree % q < Q := fun i ↦
    ((natDegree_mod_card_le_pdeg F (A i)).trans (hApdeg i)).trans_lt hk_lt_Q
  have hterm_mod : ∀ i ∈ S_nz,
      (A i * F_tr ^ i.1).natDegree % q = ((i.1 * f.natDegree) % p) * Q + (A i).natDegree % q := by
    intro i hi; have hAi := (Finset.mem_filter.mp hi).2
    have hdeg_eq : (A i * F_tr ^ i.1).natDegree = (A i).natDegree + i.1 * (f.natDegree * Q) := by
      rw [natDegree_mul hAi (pow_ne_zero _ hFtr_ne0), natDegree_pow' (by
        rw [hFtr_lc]; exact pow_ne_zero _ (pow_ne_zero Q (leadingCoeff_ne_zero.mpr hf0))), hFtr_deg]
    have hAr_lt := hAr i; have hA_div := Nat.div_add_mod (A i).natDegree q
    have hif_div := Nat.div_add_mod (i.1 * f.natDegree) p
    have hremQ : ((i.1 * f.natDegree) % p) * Q ≤ (p - 1) * Q :=
      Nat.mul_le_mul_right Q (Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos))
    have hpQ_eq : (p - 1) * Q + Q = p * Q := by rw [← Nat.succ_mul]; congr 1; omega
    have hrem_lt : ((i.1 * f.natDegree) % p) * Q + (A i).natDegree % q < q := by omega
    have hfull_eq : (A i * F_tr ^ i.1).natDegree =
        q * ((A i).natDegree / q + (i.1 * f.natDegree) / p) +
          (((i.1 * f.natDegree) % p) * Q + (A i).natDegree % q) := by
      rw [hdeg_eq, ← mul_assoc]; conv_lhs => rw [← hA_div, ← hif_div]
      rw [hq_eq_pQ]; ring
    rw [hfull_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hinj : Set.InjOn (fun i : Fin p ↦ (A i * F_tr ^ i.1).natDegree) (S_nz : Set (Fin p)) := by
    intro i hi j hj heq; dsimp only at heq
    have hmod_p : (i.1 * f.natDegree) % p = (j.1 * f.natDegree) % p :=
      eq_of_mul_add_eq_of_lt (hAr i) (hAr j) (by rw [← hterm_mod i hi, ← hterm_mod j hj, heq])
    have hdvd_p : (p : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) * (f.natDegree : ℤ) := by
      convert dvd_sub_of_mod_eq hmod_p using 1; push_cast; ring
    exact Fin.ext (eq_of_dvd_sub_of_lt i.isLt j.isLt
      ((Nat.isCoprime_iff_coprime.mpr hdeg_cop.symm).dvd_of_dvd_mul_right hdvd_p))
  have hB_eq_nz : B = ∑ i ∈ S_nz, A i * F_tr ^ i.1 := by
    dsimp only [B, S_nz]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with hAi <;> simp_all
  obtain ⟨_, hB_ne0⟩ := natDegree_sum_eq_sup_of_injOn S_nz
    (fun i ↦ A i * F_tr ^ i.1) hSnz_ne hterm_ne0 hinj
  exact hB_ne0 (hB_eq_nz ▸ hB0)

/-- **Stepanov additive Weil bound (`Section 5.5`, Hamming distance form)**: over a finite field
`F` of prime characteristic `p` and cardinality `q = p ^ b`, for distinct polynomials `f, g : F[X]`
of degree at most `d ≤ (ε / (4 * p)) * √q` whose difference is supported only on exponents coprime
to `p`, `hammingDist (fieldTraceVal F p b ∘ f.eval) (fieldTraceVal F p b ∘ g.eval) ≥
(1 - 1 / p - ε) * q`. -/
theorem hammingDist_fieldTraceVal_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p b : ℕ} (hp : p.Prime) (hF : ringChar F = p) (hcard : Fintype.card F = p ^ b)
    {ε : ℝ} (hε : 0 < ε) {d : ℕ} (hd : (d : ℝ) ≤ ε / (4 * (p : ℝ)) * Real.sqrt (Fintype.card F))
    {f g : F[X]} (hfd : f.natDegree ≤ d) (hgd : g.natDegree ≤ d) (hne : f ≠ g)
    (hcop : ∀ n : ℕ, (f - g).coeff n ≠ 0 → Nat.Coprime n p) :
    (1 - 1 / (p : ℝ) - ε) * (Fintype.card F : ℝ) ≤
      hammingDist (fun α ↦ fieldTraceVal F p b (f.eval α))
        (fun α ↦ fieldTraceVal F p b (g.eval α)) := by
  have hzero := card_filter_fieldTraceVal_eq_zero_le hp hF hcard hε hd
    (sub_ne_zero.mpr hne) ((natDegree_sub_le f g).trans (max_le hfd hgd)) hcop
  have hlin : ∀ α : F,
      fieldTraceVal F p b ((f - g).eval α) = 0 ↔
        fieldTraceVal F p b (f.eval α) = fieldTraceVal F p b (g.eval α) := fun α ↦ by
    have hadd := fieldTraceVal_add_of_ringChar hF b (f.eval α - g.eval α) (g.eval α)
    rw [sub_add_cancel] at hadd; rw [eval_sub]
    exact ⟨fun h0 ↦ by rw [h0, zero_add] at hadd; exact hadd,
      fun heq ↦ by rw [heq] at hadd; exact add_right_cancel ((zero_add _).trans hadd).symm⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
    (fun α : F ↦ fieldTraceVal F p b (f.eval α) = fieldTraceVal F p b (g.eval α))
  rw [Finset.card_univ, Finset.filter_congr fun α _ ↦ (hlin α).symm,
    ← hammingDist_eq_card_filter_ne] at hpart
  have hpart_r : ((Finset.univ.filter fun α : F ↦
      fieldTraceVal F p b ((f - g).eval α) = 0).card : ℝ) +
      hammingDist (fun α ↦ fieldTraceVal F p b (f.eval α))
        (fun α ↦ fieldTraceVal F p b (g.eval α)) = Fintype.card F := by exact_mod_cast hpart
  linarith

end WeilBounds

end Papers.arxiv_2601_07137
