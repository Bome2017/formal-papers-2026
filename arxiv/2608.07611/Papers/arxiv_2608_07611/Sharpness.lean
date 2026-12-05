/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Two-Cut Coherence of
   Quintic Forms: Lifting Separations and Second-Derivative Completeness", arXiv:2608.07611,
   https://arxiv.org/abs/2608.07611. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07611.Defs
public import Papers.arxiv_2608_07611.TransferAndCompleteness

import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Sharpness of the Three-Group Transfer

This module formalizes Appendix A (and the sharpness statement in Section 9) of *Two-Cut Coherence
of Quintic Forms: Lifting Separations and Second-Derivative Completeness* (`arXiv:2608.07611`):

1. **Lemma A.1 (`lem:disjoint-cubic`)**: The disjoint-monomial cubic
   `G_m = ∑_{s=1}^m x_s y_s z_s` in `3 m` independent variables has polynomial slice rank
   `C_1(G_m) = m` over any field `F`, proved via Krull's height theorem on the singular locus.
2. **Proposition A.2 (`prop:sharpness`)**: For every `r ≥ 2`, there is an explicit width-`r`
   quintic representation `H_r = p^T M q` in `9 r - 2` independent variables with a coordinate
   variable `τ` such that `C_1((1/2) ∂_τ^2 H_r|_{τ=0}) = 3 r - 1`, and consequently
   `3 r - 1 ≤ C_1(∂_τ^2 H_r) ≤ 3 r`.
3. **Asymptotic optimality (`main.tex:757`)**: No universal constant `K < 3` can satisfy
   `C_1(∂_u^2 H) ≤ K r` for all width-`r` quintic representations `H = p^T M q`.

## Main definitions

* `Papers.arxiv_2608_07611.disjointCubic`: the disjoint-monomial cubic
  `G_m = ∑_{s=1}^m x_s y_s z_s`.
* `Papers.arxiv_2608_07611.SharpVar`: the `9 r - 2` independent variables of `H_r`.
* `Papers.arxiv_2608_07611.sharpPoly`: the width-`r` quintic `H_r = p^T M q`.
* `Papers.arxiv_2608_07611.dirTau` & `Papers.arxiv_2608_07611.evalTauZero`: differentiation
  along `τ` and specialization `τ = 0`.

## Main results

* `Papers.arxiv_2608_07611.sliceRank_disjointCubic` (Lemma A.1).
* `Papers.arxiv_2608_07611.hasTwoCutWidth_sharpPoly` &
  `Papers.arxiv_2608_07611.sharpness_sliceRank` (Proposition A.2).
* `Papers.arxiv_2608_07611.sharpness_dirDerivSq_bounds` &
  `Papers.arxiv_2608_07611.no_universal_transfer_constant_lt_three`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_07611

open MvPolynomial
open scoped BigOperators

/-! ### Lemma A.1: Disjoint-monomial cubic (`lem:disjoint-cubic`) -/

section DisjointCubic

/-- The disjoint-monomial cubic `G_m = ∑_{s=1}^m x_s y_s z_s` in `3 m` variables
(`lem:disjoint-cubic`, `main.tex:762`). -/
def disjointCubic (F : Type*) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin 3) F :=
  ∑ s : Fin m, X (s, (0 : Fin 3)) * X (s, (1 : Fin 3)) * X (s, (2 : Fin 3))

/-- `disjointCubic F m` is homogeneous of degree `3`. -/
theorem isHomogeneous_disjointCubic (F : Type*) [CommSemiring F] (m : ℕ) :
    (disjointCubic F m).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ 3 fun s _ ↦ ?_
  have h := ((isHomogeneous_X F (s, (0 : Fin 3))).mul (isHomogeneous_X F (s, (1 : Fin 3)))).mul
    (isHomogeneous_X F (s, (2 : Fin 3)))
  simpa using h

/-- A homogeneous polynomial of positive degree vanishes at `0`. -/
private lemma eval_zero_of_isHomogeneous_pos {σ F : Type*} [CommSemiring F] {d : ℕ} (hd : 1 ≤ d)
    {f : MvPolynomial σ F} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval (0 : σ → F) f = 0 := by
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [eval_monomial]
  have hdeg : m.degree = d := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hm (hf.coeff_eq_zero h)
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp [Finsupp.degree_apply] at hdeg
    omega
  obtain ⟨x, hx⟩ : ∃ x : σ, m x ≠ 0 := by
    by_contra h
    push Not at h
    exact hm_ne (Finsupp.ext h)
  have hprod0 : (m.prod fun i e ↦ (0 : σ → F) i ^ e) = 0 := by
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hx) ?_
    exact zero_pow hx
  rw [hprod0, mul_zero]

/-- Partial derivatives of `disjointCubic F m`. -/
private lemma pderiv_disjointCubic {F : Type*} [CommRing F] (m : ℕ) (s : Fin m) :
    pderiv (s, (0 : Fin 3)) (disjointCubic F m) = X (s, (1 : Fin 3)) * X (s, (2 : Fin 3)) ∧
    pderiv (s, (1 : Fin 3)) (disjointCubic F m) = X (s, (0 : Fin 3)) * X (s, (2 : Fin 3)) ∧
    pderiv (s, (2 : Fin 3)) (disjointCubic F m) = X (s, (0 : Fin 3)) * X (s, (1 : Fin 3)) := by
  have hp : ∀ (a : Fin 3) (t : Fin m),
      pderiv (s, a) (X (t, (0 : Fin 3)) * X (t, (1 : Fin 3)) * X (t, (2 : Fin 3)) :
        MvPolynomial (Fin m × Fin 3) F) =
      if t = s then
        if a = 0 then X (s, 1) * X (s, 2)
        else if a = 1 then X (s, 0) * X (s, 2)
        else X (s, 0) * X (s, 1)
      else 0 := by
    intro a t
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul]
    by_cases hts : t = s
    · subst hts
      fin_cases a <;> simp <;> ring
    · simp [hts]
  refine ⟨?_, ?_, ?_⟩
  · simp only [disjointCubic, map_sum, hp]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro h; exact absurd (Finset.mem_univ s) h
  · simp only [disjointCubic, map_sum, hp]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro h; exact absurd (Finset.mem_univ s) h
  · simp only [disjointCubic, map_sum, hp]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro h; exact absurd (Finset.mem_univ s) h

/-- If a prime ideal `p` in `MvPolynomial τ F` contains `k` distinct variables `X (pick i)`,
then `(k : ℕ∞) ≤ p.height`. -/
private lemma card_le_height_of_X_mem_prime {τ F : Type*} [Field F]
    {p : Ideal (MvPolynomial τ F)} [hp : p.IsPrime] {k : ℕ}
    (pick : Fin k → τ) (hpinj : Function.Injective pick)
    (hmem : ∀ i : Fin k, X (pick i) ∈ p) :
    (k : ℕ∞) ≤ p.height := by
  classical
  let ev (j : Fin (k + 1)) : MvPolynomial τ F →+* MvPolynomial τ F :=
    (aeval (fun v : τ ↦ if ∃ i : Fin k, i.1 < j.1 ∧ pick i = v then (0 : MvPolynomial τ F)
      else X v)).toRingHom
  let q (j : Fin (k + 1)) : PrimeSpectrum (MvPolynomial τ F) :=
    ⟨RingHom.ker (ev j), RingHom.ker_isPrime (ev j)⟩
  have hev_monomial : ∀ (j : Fin (k + 1)) (m : τ →₀ ℕ) (a : F),
      ev j (monomial m a) =
        if ∃ i : Fin k, i.1 < j.1 ∧ 0 < m (pick i) then 0 else monomial m a := by
    intro j m a
    change aeval _ (monomial m a) = _
    rw [aeval_monomial]
    by_cases hex : ∃ i : Fin k, i.1 < j.1 ∧ 0 < m (pick i)
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨i, hij, hpos⟩
      have hne0 : m (pick i) ≠ 0 := by omega
      have hprod0 : (m.prod fun v e ↦
          (if ∃ i' : Fin k, i'.1 < j.1 ∧ pick i' = v then (0 : MvPolynomial τ F) else X v) ^ e) =
          0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hne0) ?_
        have hcond : ∃ i' : Fin k, i'.1 < j.1 ∧ pick i' = pick i := ⟨i, hij, rfl⟩
        simp only [hcond, ↓reduceIte]
        exact zero_pow hne0
      rw [hprod0, mul_zero]
    · simp only [hex, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hno : ¬ ∃ i : Fin k, i.1 < j.1 ∧ pick i = v := by
        rintro ⟨i, hij, rfl⟩
        exact hex ⟨i, hij, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)⟩
      simp only [hno, ↓reduceIte]
  have hmem_ker_iff : ∀ (j : Fin (k + 1)) (f : MvPolynomial τ F),
      f ∈ RingHom.ker (ev j) ↔
        ∀ m ∈ f.support, ∃ i : Fin k, i.1 < j.1 ∧ 0 < m (pick i) := by
    intro j f
    rw [RingHom.mem_ker]
    have hev_f : ev j f =
        ∑ m ∈ f.support.filter (fun m ↦ ¬ ∃ i : Fin k, i.1 < j.1 ∧ 0 < m (pick i)),
          monomial m (f.coeff m) := by
      conv_lhs => rw [f.as_sum]
      rw [map_sum]
      simp_rw [hev_monomial]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    rw [hev_f]
    constructor
    · intro h0 m hm
      by_contra hno
      have hcm := congrArg (fun g : MvPolynomial τ F ↦ g.coeff m) h0
      simp only [coeff_sum, coeff_monomial] at hcm
      rw [Finset.sum_eq_single m] at hcm
      · simp only [↓reduceIte] at hcm
        exact Finsupp.mem_support_iff.mp hm hcm
      · intro d _ hdm; simp [hdm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm, hno⟩) hnot
    · intro hall
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmf := Finset.mem_filter.mp hm
      exact absurd (hall m hmf.1) hmf.2
  have hq_strict : StrictMono q := by
    intro j₁ j₂ hlt
    change RingHom.ker (ev j₁) < RingHom.ker (ev j₂)
    rw [lt_iff_le_and_ne]
    refine ⟨?_, ?_⟩
    · intro f hf
      rw [hmem_ker_iff] at hf ⊢
      intro m hm
      obtain ⟨i, hi, hpos⟩ := hf m hm
      exact ⟨i, lt_trans hi hlt, hpos⟩
    · intro heq
      let i₀ : Fin k := ⟨j₁.1, by omega⟩
      have hmem2 : X (pick i₀) ∈ RingHom.ker (ev j₂) := by
        rw [RingHom.mem_ker]
        change aeval _ (X (pick i₀)) = 0
        have hcond : ∃ i : Fin k, i.1 < j₂.1 ∧ pick i = pick i₀ := ⟨i₀, hlt, rfl⟩
        simp only [aeval_X, hcond, ↓reduceIte]
      have hmem1 : X (pick i₀) ∉ RingHom.ker (ev j₁) := by
        rw [RingHom.mem_ker]
        change aeval _ (X (pick i₀)) ≠ 0
        have hno : ¬ ∃ i : Fin k, i.1 < j₁.1 ∧ pick i = pick i₀ := by
          rintro ⟨i', hi', hpi⟩
          have : i' = i₀ := hpinj hpi
          subst this
          exact lt_irrefl _ hi'
        simp only [aeval_X, hno, ↓reduceIte]
        exact X_ne_zero _
      rw [heq] at hmem1
      exact hmem1 hmem2
  have hlast_le : q (Fin.last k) ≤ ⟨p, hp⟩ := by
    change RingHom.ker (ev (Fin.last k)) ≤ p
    intro f hf
    rw [hmem_ker_iff] at hf
    rw [f.as_sum]
    refine Ideal.sum_mem p fun m hm ↦ ?_
    obtain ⟨i, _, hpos⟩ := hf m hm
    have hsplit : m = Finsupp.single (pick i) 1 + (m - Finsupp.single (pick i) 1) := by
      ext v
      by_cases hv : v = pick i
      · subst hv
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hv]
        omega
    have hmon : monomial m (f.coeff m) =
        X (pick i) * monomial (m - Finsupp.single (pick i) 1) (f.coeff m) := by
      rw [X, monomial_mul_monomial, one_mul, ← hsplit]
    rw [hmon]
    exact Ideal.mul_mem_right _ p (hmem i)
  let L : LTSeries (PrimeSpectrum (MvPolynomial τ F)) :=
    { length := k
      toFun := q
      step := fun _ ↦ hq_strict Fin.castSucc_lt_succ }
  have hL_last : L.last ≤ ⟨p, hp⟩ := hlast_le
  have hord := Order.length_le_height hL_last
  rw [← PrimeSpectrum.height_eq_orderHeight ⟨p, hp⟩] at hord
  exact hord

/-- **Lemma A.1 (`lem:disjoint-cubic`)**: Over any field `F`, the disjoint-monomial cubic
`G_m = ∑_{s=1}^m x_s y_s z_s` in `3 m` variables has polynomial slice rank `C_1(G_m) = m`
(`main.tex:759-781`). -/
theorem sliceRank_disjointCubic (F : Type*) [Field F] (m : ℕ) :
    oneCutComplexity 1 3 (disjointCubic F m) = m := by
  classical
  apply le_antisymm
  · refine oneCutComplexity_le (hasOneCutWidth_iff.mpr
      ⟨fun s ↦ X (s, (0 : Fin 3)), fun s ↦ X (s, (1 : Fin 3)) * X (s, (2 : Fin 3)), ?_, ?_, ?_⟩)
    · intro s; exact isHomogeneous_X F _
    · intro s
      simpa using (isHomogeneous_X F (s, (1 : Fin 3))).mul (isHomogeneous_X F (s, (2 : Fin 3)))
    · refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have hf := isHomogeneous_disjointCubic F m
    set q := oneCutComplexity 1 3 (disjointCubic F m)
    have hw := hasOneCutWidth_oneCutComplexity hf (by omega : 1 ≤ 3)
    rw [hasOneCutWidth_iff] at hw
    rcases hw with ⟨ℓ, Q, hℓ, hQ, heq⟩
    let S : Finset (MvPolynomial (Fin m × Fin 3) F) :=
      Finset.univ.image ℓ ∪ Finset.univ.image Q
    have hScard : S.card ≤ 2 * q := by
      calc
        S.card ≤ (Finset.univ.image ℓ).card + (Finset.univ.image Q).card :=
          Finset.card_union_le _ _
        _ ≤ Fintype.card (Fin q) + Fintype.card (Fin q) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * q := by rw [Fintype.card_fin]; omega
    let K : Ideal (MvPolynomial (Fin m × Fin 3) F) := Ideal.span (S : Set _)
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      have hle_ker : K ≤ RingHom.ker (MvPolynomial.eval (0 : Fin m × Fin 3 → F)) := by
        rw [Ideal.span_le]
        intro g hg
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
          true_and] at hg
        rcases hg with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · exact eval_zero_of_isHomogeneous_pos (by omega) (hℓ h)
        · exact eval_zero_of_isHomogeneous_pos (by omega) (hQ h)
      have h1 : (1 : MvPolynomial (Fin m × Fin 3) F) ∈
          RingHom.ker (MvPolynomial.eval (0 : Fin m × Fin 3 → F)) :=
        hle_ker (htop ▸ Submodule.mem_top)
      simp at h1
    obtain ⟨p, hp_min⟩ := K.nonempty_minimalPrimes hK_ne_top
    have hp_prime : p.IsPrime := hp_min.1.1
    have hKp : K ≤ p := hp_min.1.2
    -- Krull's height theorem: `p.height ≤ |S| ≤ 2 q`.
    have hht_le : p.height ≤ (2 * q : ℕ∞) := by
      have hkrull := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp_min
      have hcast : (S.card : ℕ∞) ≤ (2 * q : ℕ∞) := by exact_mod_cast hScard
      exact hkrull.trans hcast
    -- Every partial derivative of `G_m` lies in `K ≤ p`.
    have hpderiv_mem : ∀ v : Fin m × Fin 3, pderiv v (disjointCubic F m) ∈ p := by
      intro v
      apply hKp
      rw [heq, map_sum]
      refine Ideal.sum_mem K fun h _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hℓK : ℓ h ∈ K := Ideal.subset_span (by simp [S])
      have hQK : Q h ∈ K := Ideal.subset_span (by simp [S])
      exact Ideal.add_mem K (Ideal.mul_mem_right _ K hℓK) (Ideal.mul_mem_right _ K hQK)
    -- In each triple `s`, at least two of `X (s, 0), X (s, 1), X (s, 2)` lie in `p`.
    have hpair : ∀ s : Fin m,
        ∃ a b : Fin 3, a ≠ b ∧ X (s, a) ∈ p ∧ X (s, b) ∈ p := by
      intro s
      obtain ⟨hd0, hd1, hd2⟩ := pderiv_disjointCubic (F := F) m s
      have h12 : X (s, (1 : Fin 3)) * X (s, (2 : Fin 3)) ∈ p := hd0 ▸ hpderiv_mem (s, 0)
      have h02 : X (s, (0 : Fin 3)) * X (s, (2 : Fin 3)) ∈ p := hd1 ▸ hpderiv_mem (s, 1)
      have h01 : X (s, (0 : Fin 3)) * X (s, (1 : Fin 3)) ∈ p := hd2 ▸ hpderiv_mem (s, 2)
      by_cases h0 : X (s, (0 : Fin 3)) ∈ p
      · rcases hp_prime.mem_or_mem h12 with h1 | h2
        · exact ⟨0, 1, by decide, h0, h1⟩
        · exact ⟨0, 2, by decide, h0, h2⟩
      · have h1 : X (s, (1 : Fin 3)) ∈ p := (hp_prime.mem_or_mem h01).resolve_left h0
        have h2 : X (s, (2 : Fin 3)) ∈ p := (hp_prime.mem_or_mem h02).resolve_left h0
        exact ⟨1, 2, by decide, h1, h2⟩
    choose a b hab ha hb using hpair
    let pick : Fin (2 * m) → Fin m × Fin 3 := fun i ↦
      let s : Fin m := ⟨i.1 / 2, by omega⟩
      if i.1 % 2 = 0 then (s, a s) else (s, b s)
    have hpinj : Function.Injective pick := by
      intro i j hij
      dsimp only [pick] at hij
      have hfst : i.1 / 2 = j.1 / 2 := by
        split_ifs at hij <;> exact congrArg Fin.val (congrArg Prod.fst hij)
      have hs_eq : (⟨i.1 / 2, by omega⟩ : Fin m) = ⟨j.1 / 2, by omega⟩ := Fin.ext hfst
      apply Fin.ext
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · omega
      · simp only [hi, hj, ↓reduceIte] at hij
        have hsnd : a ⟨i.1 / 2, by omega⟩ = b ⟨j.1 / 2, by omega⟩ := congrArg Prod.snd hij
        rw [hs_eq] at hsnd
        exact absurd hsnd (hab _)
      · simp only [hi, hj, ↓reduceIte] at hij
        have hsnd : b ⟨i.1 / 2, by omega⟩ = a ⟨j.1 / 2, by omega⟩ := congrArg Prod.snd hij
        rw [hs_eq] at hsnd
        exact absurd hsnd.symm (hab _)
      · omega
    have hmem_pick : ∀ i : Fin (2 * m), X (pick i) ∈ p := by
      intro i
      dsimp only [pick]
      split_ifs
      · exact ha _
      · exact hb _
    have hht_ge : (2 * m : ℕ∞) ≤ p.height :=
      card_le_height_of_X_mem_prime (hp := hp_prime) pick hpinj hmem_pick
    have hle_enat : (2 * m : ℕ∞) ≤ (2 * q : ℕ∞) := hht_ge.trans hht_le
    have hle_nat : 2 * m ≤ 2 * q := by exact_mod_cast hle_enat
    omega

end DisjointCubic

/-! ### Proposition A.2: Asymptotic sharpness (`prop:sharpness`) -/

section SharpnessConstruction

/-- The `9 r - 2` independent variables of the sharpness quintic `H_r` (`main.tex:791-799`). -/
inductive SharpVar (r : ℕ)
  | tau
  | L (j : Fin r)
  | U (j : Fin r)
  | V (j : Fin r)
  | A (j : Fin r)
  | B (j : Fin r)
  | Y (j : Fin r)
  | P (i : Fin (r - 1))
  | E (i : Fin (r - 1))
  | Fv (i : Fin (r - 1))

/-- Equivalence between `SharpVar r` and `Option (Fin (3 * r - 1) × Fin 3)` (for `1 ≤ r`),
grouping the non-`τ` variables into `3 r - 1` disjoint triples `(L_j, U_j, V_j)`, `(Y_j, A_j, B_j)`,
and `(P_i, E_i, F_i)`. -/
def sharpVarEquiv {r : ℕ} (hr : 1 ≤ r) :
    Option (Fin (3 * r - 1) × Fin 3) ≃ SharpVar r where
  toFun o := match o with
    | none => .tau
    | some (s, c) =>
      if h1 : s.1 < r then
        match c with
        | ⟨0, _⟩ => .L ⟨s.1, h1⟩
        | ⟨1, _⟩ => .U ⟨s.1, h1⟩
        | ⟨2, _⟩ => .V ⟨s.1, h1⟩
      else if h2 : s.1 < 2 * r then
        match c with
        | ⟨0, _⟩ => .Y ⟨s.1 - r, by omega⟩
        | ⟨1, _⟩ => .A ⟨s.1 - r, by omega⟩
        | ⟨2, _⟩ => .B ⟨s.1 - r, by omega⟩
      else
        match c with
        | ⟨0, _⟩ => .P ⟨s.1 - 2 * r, by omega⟩
        | ⟨1, _⟩ => .E ⟨s.1 - 2 * r, by omega⟩
        | ⟨2, _⟩ => .Fv ⟨s.1 - 2 * r, by omega⟩
  invFun v := match v with
    | .tau => none
    | .L j => some (⟨j.1, by omega⟩, 0)
    | .U j => some (⟨j.1, by omega⟩, 1)
    | .V j => some (⟨j.1, by omega⟩, 2)
    | .Y j => some (⟨r + j.1, by omega⟩, 0)
    | .A j => some (⟨r + j.1, by omega⟩, 1)
    | .B j => some (⟨r + j.1, by omega⟩, 2)
    | .P i => some (⟨2 * r + i.1, by omega⟩, 0)
    | .E i => some (⟨2 * r + i.1, by omega⟩, 1)
    | .Fv i => some (⟨2 * r + i.1, by omega⟩, 2)
  left_inv o := by
    cases o with
    | none => rfl
    | some sc =>
      rcases sc with ⟨⟨s, hs⟩, ⟨c, hc⟩⟩
      by_cases h1 : s < r
      · simp only [h1, ↓reduceDIte]
        interval_cases c <;> simp
      · by_cases h2 : s < 2 * r
        · simp only [h1, h2, ↓reduceDIte]
          interval_cases c <;> apply congrArg some <;> apply Prod.ext <;>
            first | (apply Fin.ext; dsimp; omega) | rfl
        · simp only [h1, h2, ↓reduceDIte]
          interval_cases c <;> apply congrArg some <;> apply Prod.ext <;>
            first | (apply Fin.ext; dsimp; omega) | rfl
  right_inv v := by
    cases v with
    | tau => rfl
    | L j => simp [j.2]
    | U j => simp [j.2]
    | V j => simp [j.2]
    | Y j =>
      have h1 : ¬ (r + j.1 < r) := by omega
      have h2 : r + j.1 < 2 * r := by omega
      simp [h1, h2]
    | A j =>
      have h1 : ¬ (r + j.1 < r) := by omega
      have h2 : r + j.1 < 2 * r := by omega
      simp [h1, h2]
    | B j =>
      have h1 : ¬ (r + j.1 < r) := by omega
      have h2 : r + j.1 < 2 * r := by omega
      simp [h1, h2]
    | P i =>
      have h1 : ¬ (2 * r + i.1 < r) := by omega
      have h2 : ¬ (2 * r + i.1 < 2 * r) := by omega
      simp [h1, h2]
    | E i =>
      have h1 : ¬ (2 * r + i.1 < r) := by omega
      have h2 : ¬ (2 * r + i.1 < 2 * r) := by omega
      simp [h1, h2]
    | Fv i =>
      have h1 : ¬ (2 * r + i.1 < r) := by omega
      have h2 : ¬ (2 * r + i.1 < 2 * r) := by omega
      simp [h1, h2]

instance instFintypeSharpVar (r : ℕ) : Fintype (SharpVar r) := by
  by_cases hr : 1 ≤ r
  · exact Fintype.ofEquiv _ (sharpVarEquiv hr)
  · have hr0 : r = 0 := by omega
    subst hr0
    exact Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .tau
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by cases v with
          | tau => rfl
          | L j | U j | V j | A j | B j | Y j | P j | E j | Fv j => exact Fin.elim0 j }

/-- For `1 ≤ r`, `SharpVar r` has cardinality `9 r - 2`. -/
theorem card_sharpVar {r : ℕ} (hr : 1 ≤ r) : Fintype.card (SharpVar r) = 9 * r - 2 := by
  rw [← Fintype.card_congr (sharpVarEquiv hr)]
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Left linear vector `p = (τ, P_2, ..., P_r)^T` (`main.tex:801`). -/
def sharpP (F : Type*) [CommSemiring F] (r : ℕ) (i : Fin r) : MvPolynomial (SharpVar r) F :=
  if h : i.1 = 0 then X .tau else X (.P ⟨i.1 - 1, by omega⟩)

/-- Middle quadratic transfer matrix `M` (`main.tex:805-807`). -/
def sharpM (F : Type*) [CommSemiring F] (r : ℕ) (i j : Fin r) : MvPolynomial (SharpVar r) F :=
  if hi : i.1 = 0 then X (.A j) * X (.B j) + X .tau * X (.L j)
  else if j.1 = 0 then X (.E ⟨i.1 - 1, by omega⟩) * X (.Fv ⟨i.1 - 1, by omega⟩)
  else 0

/-- Right quadratic vector `q` (`main.tex:811-813`). -/
def sharpQ (F : Type*) [CommSemiring F] (r : ℕ) (j : Fin r) : MvPolynomial (SharpVar r) F :=
  if j.1 = 0 then X (.U j) * X (.V j) + X .tau * X (.Y j) + X .tau ^ 2
  else X (.U j) * X (.V j) + X .tau * X (.Y j)

/-- The sharpness quintic `H_r = p^T M q` (`prop:sharpness`, `main.tex:784-815`). -/
def sharpPoly (F : Type*) [CommSemiring F] (r : ℕ) : MvPolynomial (SharpVar r) F :=
  ∑ i : Fin r, ∑ j : Fin r, sharpP F r i * sharpM F r i j * sharpQ F r j

/-- `sharpPoly F r` has width-`r` two-cut representation at cuts `(1, 3)` (`main.tex:784`). -/
theorem hasTwoCutWidth_sharpPoly (F : Type*) [CommSemiring F] (r : ℕ) :
    HasTwoCutWidth 1 3 5 (sharpPoly F r) r := by
  rw [hasTwoCutWidth_iff]
  refine ⟨sharpP F r, sharpM F r, sharpQ F r, ?_, ?_, ?_, rfl⟩
  · intro i
    dsimp only [sharpP]
    split_ifs <;> exact isHomogeneous_X F _
  · intro i j
    dsimp only [sharpM]
    split_ifs
    · refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
    · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
    · exact isHomogeneous_zero _ F 2
  · intro j
    dsimp only [sharpQ]
    split_ifs
    · refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
      · simpa using (isHomogeneous_X F _).pow 2
    · refine IsHomogeneous.add ?_ ?_
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)
      · simpa using (isHomogeneous_X F _).mul (isHomogeneous_X F _)

/-- `sharpPoly F r` is homogeneous of degree `5`. -/
theorem isHomogeneous_sharpPoly (F : Type*) [CommSemiring F] (r : ℕ) :
    (sharpPoly F r).IsHomogeneous 5 := by
  rcases (hasTwoCutWidth_iff.mp (hasTwoCutWidth_sharpPoly F r)) with ⟨p, M, q, hp, hM, hq, heq⟩
  rw [heq]
  refine IsHomogeneous.sum _ _ 5 fun i _ ↦ IsHomogeneous.sum _ _ 5 fun j _ ↦ ?_
  simpa using ((hp i).mul (hM i j)).mul (hq j)

/-- Coordinate direction `e_τ` along `τ : SharpVar r`. -/
def dirTau {F : Type*} [Zero F] [One F] (r : ℕ) : SharpVar r → F
  | .tau => 1
  | _ => 0

/-- Substitution mapping `τ ↦ 0` and fixing all other variables of `SharpVar r`. -/
private def tauZeroSubst (F : Type*) [CommSemiring F] (r : ℕ) :
    SharpVar r → MvPolynomial (SharpVar r) F
  | .tau => 0
  | v => X v

/-- Specialization `τ ↦ 0` leaving all other variables of `SharpVar r` fixed (`main.tex:786`). -/
def evalTauZero (F : Type*) [CommSemiring F] (r : ℕ) :
    MvPolynomial (SharpVar r) F →ₐ[F] MvPolynomial (SharpVar r) F :=
  aeval (tauZeroSubst F r)

private lemma dirDeriv_dirTau_X_ne {F : Type*} [CommRing F] {r : ℕ} {v : SharpVar r}
    (hv : v ≠ .tau) :
    dirDeriv (dirTau (F := F) r) (X v) = 0 := by
  cases v with
  | tau => exact absurd rfl hv
  | _ => simp [dirTau]

private lemma dirDeriv_dirTau_tau {F : Type*} [CommRing F] (r : ℕ) :
    dirDeriv (dirTau (F := F) r) (X (.tau : SharpVar r)) = 1 := by
  simp [dirTau]

private lemma evalTauZero_X_ne {F : Type*} [CommSemiring F] {r : ℕ} {v : SharpVar r}
    (hv : v ≠ .tau) :
    evalTauZero F r (X v) = X v := by
  cases v with
  | tau => exact absurd rfl hv
  | _ => simp [evalTauZero, tauZeroSubst]

private lemma evalTauZero_tau {F : Type*} [CommSemiring F] (r : ℕ) :
    evalTauZero F r (X (.tau : SharpVar r)) = 0 := by
  simp [evalTauZero, tauZeroSubst]

private lemma evalTauZero_dirDerivSq_tau_of_zero {F : Type*} [CommRing F] {r : ℕ}
    {c₀ c₁ c₂ c₃ c₄ : MvPolynomial (SharpVar r) F}
    (h₀ : dirDeriv (dirTau (F := F) r) c₀ = 0)
    (h₁ : dirDeriv (dirTau (F := F) r) c₁ = 0)
    (h₂ : dirDeriv (dirTau (F := F) r) c₂ = 0)
    (h₃ : dirDeriv (dirTau (F := F) r) c₃ = 0)
    (h₄ : dirDeriv (dirTau (F := F) r) c₄ = 0) :
    evalTauZero F r
      (dirDerivSq (dirTau (F := F) r)
        (c₀ + c₁ * X .tau + c₂ * X .tau ^ 2 + c₃ * X .tau ^ 3 + c₄ * X .tau ^ 4)) =
      C (2 : F) * evalTauZero F r c₂ := by
  have hd : ∀ (c : MvPolynomial (SharpVar r) F),
      dirDeriv (dirTau (F := F) r) c = 0 →
      dirDerivSq (dirTau (F := F) r) c = 0 := fun c hc ↦ by
    rw [dirDerivSq_apply, hc, map_zero]
  have hτ : dirDeriv (dirTau (F := F) r) (X (.tau : SharpVar r)) = 1 := dirDeriv_dirTau_tau r
  have hτ2 : dirDerivSq (dirTau (F := F) r) (X (.tau : SharpVar r)) = 0 :=
    dirDerivSq_of_isHomogeneous_one (isHomogeneous_X F _) _
  have hτ_pow2 : dirDerivSq (dirTau (F := F) r) (X (.tau : SharpVar r) ^ 2) = 2 := by
    rw [sq, dirDerivSq_mul, hτ, hτ2]; ring
  have hτ_pow3 : dirDerivSq (dirTau (F := F) r) (X (.tau : SharpVar r) ^ 3) =
      6 * X (.tau : SharpVar r) := by
    rw [show (X (.tau : SharpVar r) : MvPolynomial (SharpVar r) F) ^ 3 =
      X .tau * X .tau ^ 2 by ring, dirDerivSq_mul, hτ, hτ2, hτ_pow2]
    have h1 : dirDeriv (dirTau (F := F) r) (X (.tau : SharpVar r) ^ 2) = 2 * X .tau := by
      rw [sq, Derivation.leibniz, hτ]; simp [smul_eq_mul]; ring
    rw [h1]; ring
  have hτ_pow4 : dirDerivSq (dirTau (F := F) r) (X (.tau : SharpVar r) ^ 4) =
      12 * X (.tau : SharpVar r) ^ 2 := by
    rw [show (X (.tau : SharpVar r) : MvPolynomial (SharpVar r) F) ^ 4 =
      X .tau ^ 2 * X .tau ^ 2 by ring, dirDerivSq_mul, hτ_pow2]
    have h1 : dirDeriv (dirTau (F := F) r) (X (.tau : SharpVar r) ^ 2) = 2 * X .tau := by
      rw [sq, Derivation.leibniz, hτ]; simp [smul_eq_mul]; ring
    rw [h1]; ring
  simp only [dirDerivSq_add, dirDerivSq_mul, hd c₀ h₀, hd c₁ h₁, hd c₂ h₂, hd c₃ h₃, hd c₄ h₄,
    h₁, h₂, h₃, h₄, hτ2, hτ_pow2, hτ_pow3, hτ_pow4, zero_mul, mul_zero, add_zero, zero_add]
  simp only [map_add, map_mul, map_pow, map_ofNat, evalTauZero_tau]
  ring

/-- **Proposition A.2 (exact coefficient extraction, `main.tex:815-821`)**:
`(1/2) (∂_τ^2 H_r)|_{τ=0}` equals the disjoint-monomial cubic of `3 r - 1` triples
`∑ L_j U_j V_j + ∑ Y_j A_j B_j + ∑ P_i E_i F_i`, embedded via `sharpVarEquiv`. -/
theorem half_dirDerivSq_tau_eval_zero {F : Type*} [Field F] [CharZero F]
    {r : ℕ} (hr : 1 ≤ r) :
    (2 : F)⁻¹ • evalTauZero F r (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) =
      rename (fun x ↦ sharpVarEquiv hr (some x)) (disjointCubic F (3 * r - 1)) := by
  have h2ne : (2 : F) ≠ 0 := by norm_num
  have hzero_X : ∀ v : SharpVar r, v ≠ .tau → dirDeriv (dirTau (F := F) r) (X v) = 0 :=
    fun _ hv ↦ dirDeriv_dirTau_X_ne hv
  have hzero_mul : ∀ {f g : MvPolynomial (SharpVar r) F},
      dirDeriv (dirTau (F := F) r) f = 0 → dirDeriv (dirTau (F := F) r) g = 0 →
      dirDeriv (dirTau (F := F) r) (f * g) = 0 := fun hf hg ↦ by
    rw [Derivation.leibniz, hf, hg, smul_zero, smul_zero, add_zero]
  have hzero_add : ∀ {f g : MvPolynomial (SharpVar r) F},
      dirDeriv (dirTau (F := F) r) f = 0 → dirDeriv (dirTau (F := F) r) g = 0 →
      dirDeriv (dirTau (F := F) r) (f + g) = 0 := fun hf hg ↦ by
    rw [map_add, hf, hg, add_zero]
  -- Evaluate `evalTauZero (dirDerivSq dirTau _)` on each term `(i, j)` of `sharpPoly`.
  have hterm : ∀ i j : Fin r,
      evalTauZero F r (dirDerivSq (dirTau (F := F) r)
        (sharpP F r i * sharpM F r i j * sharpQ F r j)) =
      if hi : i.1 = 0 then
        C (2 : F) * (X (.L j) * X (.U j) * X (.V j) + X (.Y j) * X (.A j) * X (.B j))
      else if j.1 = 0 then
        C (2 : F) * (X (.P ⟨i.1 - 1, by omega⟩) * X (.E ⟨i.1 - 1, by omega⟩) *
          X (.Fv ⟨i.1 - 1, by omega⟩))
      else 0 := by
    intro i j
    by_cases hi : i.1 = 0
    · simp only [hi, sharpP, sharpM, sharpQ, ↓reduceDIte]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte]
        have hexp : (X (SharpVar.tau : SharpVar r) *
              (X (SharpVar.A j) * X (SharpVar.B j) + X SharpVar.tau * X (SharpVar.L j)) *
              (X (SharpVar.U j) * X (SharpVar.V j) + X SharpVar.tau * X (SharpVar.Y j) +
                X SharpVar.tau ^ 2) : MvPolynomial (SharpVar r) F) =
            0 +
            (X (SharpVar.A j) * X (SharpVar.B j) * (X (SharpVar.U j) * X (SharpVar.V j))) *
              X SharpVar.tau +
            (X (SharpVar.L j) * (X (SharpVar.U j) * X (SharpVar.V j)) +
              X (SharpVar.A j) * X (SharpVar.B j) * X (SharpVar.Y j)) * X SharpVar.tau ^ 2 +
            (X (SharpVar.A j) * X (SharpVar.B j) + X (SharpVar.L j) * X (SharpVar.Y j)) *
              X SharpVar.tau ^ 3 +
            X (SharpVar.L j) * X SharpVar.tau ^ 4 := by ring
        rw [hexp, evalTauZero_dirDerivSq_tau_of_zero]
        · simp only [map_add, map_mul, evalTauZero_X_ne (by simp : SharpVar.L j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.U j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.V j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.A j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.B j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.Y j ≠ .tau)]
          ring
        · simp
        · exact hzero_mul (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
        · exact hzero_add
            (hzero_mul (hzero_X _ (by simp))
              (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp))))
            (hzero_mul (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
              (hzero_X _ (by simp)))
        · exact hzero_add (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
        · exact hzero_X _ (by simp)
      · simp only [hj, ↓reduceIte]
        have hexp : (X (SharpVar.tau : SharpVar r) *
              (X (SharpVar.A j) * X (SharpVar.B j) + X SharpVar.tau * X (SharpVar.L j)) *
              (X (SharpVar.U j) * X (SharpVar.V j) + X SharpVar.tau * X (SharpVar.Y j)) :
              MvPolynomial (SharpVar r) F) =
            0 +
            (X (SharpVar.A j) * X (SharpVar.B j) * (X (SharpVar.U j) * X (SharpVar.V j))) *
              X SharpVar.tau +
            (X (SharpVar.L j) * (X (SharpVar.U j) * X (SharpVar.V j)) +
              X (SharpVar.A j) * X (SharpVar.B j) * X (SharpVar.Y j)) * X SharpVar.tau ^ 2 +
            (X (SharpVar.L j) * X (SharpVar.Y j)) * X SharpVar.tau ^ 3 +
            0 * X SharpVar.tau ^ 4 := by ring
        rw [hexp, evalTauZero_dirDerivSq_tau_of_zero]
        · simp only [map_add, map_mul, evalTauZero_X_ne (by simp : SharpVar.L j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.U j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.V j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.A j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.B j ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.Y j ≠ .tau)]
          ring
        · simp
        · exact hzero_mul (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
        · exact hzero_add
            (hzero_mul (hzero_X _ (by simp))
              (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp))))
            (hzero_mul (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
              (hzero_X _ (by simp)))
        · exact hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp))
        · simp
    · simp only [hi, sharpP, sharpM, sharpQ, ↓reduceDIte]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte]
        let i' : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
        have hexp : (X (SharpVar.P i') * (X (SharpVar.E i') * X (SharpVar.Fv i')) *
            (X (SharpVar.U j) * X (SharpVar.V j) + X SharpVar.tau * X (SharpVar.Y j) +
              X SharpVar.tau ^ 2) : MvPolynomial (SharpVar r) F) =
            (X (SharpVar.P i') * (X (SharpVar.E i') * X (SharpVar.Fv i')) *
              (X (SharpVar.U j) * X (SharpVar.V j))) +
            (X (SharpVar.P i') * (X (SharpVar.E i') * X (SharpVar.Fv i')) *
              X (SharpVar.Y j)) * X SharpVar.tau +
            (X (SharpVar.P i') * (X (SharpVar.E i') * X (SharpVar.Fv i'))) *
              X SharpVar.tau ^ 2 +
            0 * X SharpVar.tau ^ 3 + 0 * X SharpVar.tau ^ 4 := by ring
        rw [hexp, evalTauZero_dirDerivSq_tau_of_zero]
        · simp only [map_mul, evalTauZero_X_ne (by simp : SharpVar.P i' ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.E i' ≠ .tau),
            evalTauZero_X_ne (by simp : SharpVar.Fv i' ≠ .tau)]
          ring
        · exact hzero_mul (hzero_mul (hzero_X _ (by simp))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp))))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
        · exact hzero_mul (hzero_mul (hzero_X _ (by simp))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp))))
            (hzero_X _ (by simp))
        · exact hzero_mul (hzero_X _ (by simp))
            (hzero_mul (hzero_X _ (by simp)) (hzero_X _ (by simp)))
        · simp
        · simp
      · simp only [hj, ↓reduceIte, mul_zero, zero_mul]
        rw [dirDerivSq_apply, map_zero, map_zero, map_zero]
  have hsum_lhs : evalTauZero F r (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) =
      C (2 : F) *
        (∑ j : Fin r, (X (.L j) * X (.U j) * X (.V j) + X (.Y j) * X (.A j) * X (.B j)) +
         ∑ i : Fin (r - 1), X (.P i) * X (.E i) * X (.Fv i)) := by
    unfold sharpPoly
    simp_rw [dirDerivSq_sum, map_sum, hterm]
    let i0 : Fin r := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : (∑ j : Fin r, (if hi : i0.1 = 0 then
          C (2 : F) * (X (SharpVar.L j) * X (SharpVar.U j) * X (SharpVar.V j) +
            X (SharpVar.Y j) * X (SharpVar.A j) * X (SharpVar.B j))
        else if j.1 = 0 then
          C (2 : F) * (X (SharpVar.P ⟨i0.1 - 1, by omega⟩) * X (SharpVar.E ⟨i0.1 - 1, by omega⟩) *
            X (SharpVar.Fv ⟨i0.1 - 1, by omega⟩))
        else 0) : MvPolynomial (SharpVar r) F) =
        C (2 : F) * ∑ j : Fin r,
          (X (SharpVar.L j) * X (SharpVar.U j) * X (SharpVar.V j) +
            X (SharpVar.Y j) * X (SharpVar.A j) * X (SharpVar.B j)) := by
      simp [i0, Finset.mul_sum]
    have hrest : (∑ i ∈ Finset.univ.erase i0, ∑ j : Fin r,
        (if hi : i.1 = 0 then
          C (2 : F) * (X (SharpVar.L j) * X (SharpVar.U j) * X (SharpVar.V j) +
            X (SharpVar.Y j) * X (SharpVar.A j) * X (SharpVar.B j))
        else if j.1 = 0 then
          C (2 : F) * (X (SharpVar.P ⟨i.1 - 1, by omega⟩) * X (SharpVar.E ⟨i.1 - 1, by omega⟩) *
            X (SharpVar.Fv ⟨i.1 - 1, by omega⟩))
        else 0) : MvPolynomial (SharpVar r) F) =
        C (2 : F) * ∑ i : Fin (r - 1),
          X (SharpVar.P i) * X (SharpVar.E i) * X (SharpVar.Fv i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun (i : Fin r) (hi : i ∈ Finset.univ.erase i0) ↦
          (⟨i.1 - 1, by
            have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            omega⟩ : Fin (r - 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have hne1 : i₁.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
        have hne2 : i₂.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨i.1 + 1, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_erase]
          exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i0] at this; omega,
            Finset.mem_univ _⟩
        · apply Fin.ext; dsimp
      · intro i hi
        have hne : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        simp only [hne, ↓reduceDIte]
        rw [Finset.sum_eq_single i0]
        · simp [i0]
        · intro j _ hj
          have hjne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hjne]
        · intro h; exact absurd (Finset.mem_univ i0) h
    rw [h0, hrest, ← mul_add]
  rw [hsum_lhs, smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h2ne, map_one, one_mul]
  -- Match the RHS `rename (sharpVarEquiv hr ∘ some) (disjointCubic F (3 * r - 1))`.
  unfold disjointCubic
  simp only [map_sum, map_mul, rename_X]
  have hpart : ∀ s : Fin (3 * r - 1),
      (X (sharpVarEquiv hr (some (s, (0 : Fin 3)))) *
        X (sharpVarEquiv hr (some (s, (1 : Fin 3)))) *
        X (sharpVarEquiv hr (some (s, (2 : Fin 3)))) : MvPolynomial (SharpVar r) F) =
      if h1 : s.1 < r then
        X (.L ⟨s.1, h1⟩) * X (.U ⟨s.1, h1⟩) * X (.V ⟨s.1, h1⟩)
      else if h2 : s.1 < 2 * r then
        X (.Y ⟨s.1 - r, by omega⟩) * X (.A ⟨s.1 - r, by omega⟩) * X (.B ⟨s.1 - r, by omega⟩)
      else
        X (.P ⟨s.1 - 2 * r, by omega⟩) * X (.E ⟨s.1 - 2 * r, by omega⟩) *
          X (.Fv ⟨s.1 - 2 * r, by omega⟩) := by
    intro s
    by_cases h1 : s.1 < r
    · simp [sharpVarEquiv, h1]
    · by_cases h2 : s.1 < 2 * r
      · simp [sharpVarEquiv, h1, h2]
      · simp [sharpVarEquiv, h1, h2]
  simp_rw [hpart]
  -- Split `Fin (3 * r - 1)` into `[0, r)`, `[r, 2r)`, `[2r, 3r - 1)`.
  rw [Finset.sum_add_distrib]
  have hsplit :
      (∑ s : Fin (3 * r - 1),
        if h1 : s.1 < r then
          X (.L ⟨s.1, h1⟩) * X (.U ⟨s.1, h1⟩) * X (.V ⟨s.1, h1⟩)
        else if h2 : s.1 < 2 * r then
          X (.Y ⟨s.1 - r, by omega⟩) * X (.A ⟨s.1 - r, by omega⟩) * X (.B ⟨s.1 - r, by omega⟩)
        else
          X (.P ⟨s.1 - 2 * r, by omega⟩) * X (.E ⟨s.1 - 2 * r, by omega⟩) *
            X (.Fv ⟨s.1 - 2 * r, by omega⟩) : MvPolynomial (SharpVar r) F) =
      (∑ j : Fin r, X (.L j) * X (.U j) * X (.V j)) +
      (∑ j : Fin r, X (.Y j) * X (.A j) * X (.B j)) +
      (∑ i : Fin (r - 1), X (.P i) * X (.E i) * X (.Fv i)) := by
    let eIdx : Fin r ⊕ Fin r ⊕ Fin (r - 1) ≃ Fin (3 * r - 1) :=
      { toFun := fun x ↦ match x with
          | .inl j => ⟨j.1, by omega⟩
          | .inr (.inl j) => ⟨r + j.1, by omega⟩
          | .inr (.inr i) => ⟨2 * r + i.1, by omega⟩
        invFun := fun s ↦
          if h1 : s.1 < r then .inl ⟨s.1, h1⟩
          else if h2 : s.1 < 2 * r then .inr (.inl ⟨s.1 - r, by omega⟩)
          else .inr (.inr ⟨s.1 - 2 * r, by omega⟩)
        left_inv := by
          rintro (j | j | i)
          · simp [j.2]
          · have h1 : ¬ (r + j.1 < r) := by omega
            have h2 : r + j.1 < 2 * r := by omega
            simp [h1, h2]
          · have h1 : ¬ (2 * r + i.1 < r) := by omega
            have h2 : ¬ (2 * r + i.1 < 2 * r) := by omega
            simp [h1, h2]
        right_inv := by
          intro s
          by_cases h1 : s.1 < r
          · simp [h1]
          · by_cases h2 : s.1 < 2 * r
            · simp only [h1, h2, ↓reduceDIte]
              apply Fin.ext; dsimp; omega
            · simp only [h1, h2, ↓reduceDIte]
              apply Fin.ext; dsimp; omega }
    rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [eIdx, j.2]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : ¬ (r + j.1 < r) := by omega
        have h2 : r + j.1 < 2 * r := by omega
        simp [eIdx, h1, h2]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ¬ (2 * r + i.1 < r) := by omega
      have h2 : ¬ (2 * r + i.1 < 2 * r) := by omega
      simp [eIdx, h1, h2]
  exact hsplit.symm

/-- **Proposition A.2 (`prop:sharpness`)**: For every `r ≥ 2` over a field of characteristic zero,
the width-`r` quintic `H_r = sharpPoly F r` satisfies
`C_1((1/2) ∂_τ^2 H_r|_{τ=0}) = 3 r - 1` (`main.tex:783-823`). -/
theorem sharpness_sliceRank {F : Type*} [Field F] [CharZero F] {r : ℕ} (hr : 2 ≤ r) :
    oneCutComplexity 1 3
      ((2 : F)⁻¹ • evalTauZero F r (dirDerivSq (dirTau (F := F) r) (sharpPoly F r))) =
      3 * r - 1 := by
  have hr1 : 1 ≤ r := by omega
  rw [half_dirDerivSq_tau_eval_zero hr1]
  have heq : rename (fun x ↦ sharpVarEquiv hr1 (some x)) (disjointCubic F (3 * r - 1)) =
      rename (sharpVarEquiv hr1)
        (rename (fun x ↦ some x) (disjointCubic F (3 * r - 1))) := by
    rw [rename_rename]
    rfl
  rw [heq, oneCutComplexity_rename_equiv (sharpVarEquiv hr1)]
  -- `Option α ≃ Unit ⊕ α`, so `rename some` preserves `oneCutComplexity`.
  let eOpt : Unit ⊕ (Fin (3 * r - 1) × Fin 3) ≃ Option (Fin (3 * r - 1) × Fin 3) :=
    { toFun := fun x ↦ match x with | .inl () => none | .inr y => some y
      invFun := fun o ↦ match o with | none => .inl () | some y => .inr y
      left_inv := fun x ↦ by cases x with | inl u => cases u; rfl | inr y => rfl
      right_inv := fun o ↦ by cases o <;> rfl }
  have heq2 : rename (fun x ↦ some x) (disjointCubic F (3 * r - 1)) =
      rename eOpt (rename Sum.inr (disjointCubic F (3 * r - 1))) := by
    rw [rename_rename]
    rfl
  rw [heq2, oneCutComplexity_rename_equiv eOpt, oneCutComplexity_rename_inr]
  exact sliceRank_disjointCubic F (3 * r - 1)

/-- Corollary of Proposition A.2 & Lemma 4.1: for every `r ≥ 2`,
`3 r - 1 ≤ C_1(∂_τ^2 H_r) ≤ 3 r` (`main.tex:757, 783-823`). -/
theorem sharpness_dirDerivSq_bounds {F : Type*} [Field F] [CharZero F] {r : ℕ} (hr : 2 ≤ r) :
    3 * r - 1 ≤ oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) ∧
      oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) ≤ 3 * r := by
  refine ⟨?_, oneCutComplexity_dirDerivSq_le_three_mul _ (hasTwoCutWidth_sharpPoly F r)⟩
  have h2inv_ne : ((2 : F)⁻¹) ≠ 0 := inv_ne_zero (by norm_num)
  rw [← sharpness_sliceRank (F := F) hr, oneCutComplexity_smul h2inv_ne]
  have hhom : (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)).IsHomogeneous 3 :=
    isHomogeneous_dirDerivSq (isHomogeneous_sharpPoly F r) _
  have hw := hasOneCutWidth_oneCutComplexity hhom (by omega : 1 ≤ 3)
  have hlin : ∀ v : SharpVar r, (tauZeroSubst F r v).IsHomogeneous 1 := fun v ↦ by
    cases v with
    | tau => exact isHomogeneous_zero _ F 1
    | _ => exact isHomogeneous_X F _
  exact oneCutComplexity_le (HasOneCutWidth.aeval_linear (tauZeroSubst F r) hlin hw)

/-- **Asymptotic optimality (`main.tex:757`)**: No universal constant `K < 3` can bound
`C_1(∂_u^2 H) ≤ K r` for all width-`r` quintic representations `H = p^T M q`. -/
theorem no_universal_transfer_constant_lt_three (F : Type*) [Field F] [CharZero F]
    {K : ℚ} (hK : K < 3) :
    ∃ (r : ℕ), 2 ≤ r ∧
      K * (r : ℚ) <
        (oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) : ℚ) := by
  have hpos : (0 : ℚ) < 3 - K := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (3 - K))
  let r : ℕ := max 2 m
  have hr2 : 2 ≤ r := le_max_left 2 m
  have hrm : (m : ℚ) ≤ (r : ℚ) := by exact_mod_cast le_max_right 2 m
  have hlb := (sharpness_dirDerivSq_bounds (F := F) hr2).1
  refine ⟨r, hr2, ?_⟩
  have hlb_q : ((3 * r - 1 : ℕ) : ℚ) ≤
      (oneCutComplexity 1 3 (dirDerivSq (dirTau (F := F) r) (sharpPoly F r)) : ℚ) := by
    exact_mod_cast hlb
  have hsub : ((3 * r - 1 : ℕ) : ℚ) = 3 * (r : ℚ) - 1 := by
    have : 1 ≤ 3 * r := by omega
    rw [Nat.cast_sub this]
    push_cast
    rfl
  have hmul : 1 < (3 - K) * (r : ℚ) := by
    have h1 : 1 / (3 - K) < (r : ℚ) := lt_of_lt_of_le hm hrm
    have := mul_lt_mul_of_pos_left h1 hpos
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  linarith

end SharpnessConstruction

end Papers.arxiv_2608_07611
