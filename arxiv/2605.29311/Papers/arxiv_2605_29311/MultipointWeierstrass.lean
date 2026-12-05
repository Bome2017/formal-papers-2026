module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang, Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.MultipointWitness

import Papers.arxiv_2605_29311.FloorCeil

/-!
# Minimal Generating Sets of Multipoint Weierstrass Semigroups

This module proves the main results of Section 4 of `arXiv:2605.29311`: the inductive inclusions
$\Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t}) \subseteq \Gamma(Q_{l_1}, \dots, Q_{l_t})$ and
$\Gamma(Q_{l_1}, \dots, Q_{l_t}) \subseteq \Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t})$, their
combination as Theorem 4.1
($\Gamma(Q_{l_1}, \dots, Q_{l_t}) = \Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t})$
for all $2 \le t \le |I|$ and $\gcd(p, \lambda) = 1$), and nonemptiness of
$\Gamma(Q_{l_1}, \dots, Q_{l_t})$. Corollaries 4.2 and 4.3 are proved in
`Papers/arxiv-2605.29311/MultipointCorollaries.lean`.

## Main declarations

- `Papers.«arxiv-2605.29311».multipointGammaParam_subset_multipointGamma`:
  $\Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t}) \subseteq \Gamma(Q_{l_1}, \dots, Q_{l_t})$.
- `Papers.«arxiv-2605.29311».multipointGamma_subset_multipointGammaParam`:
  $\Gamma(Q_{l_1}, \dots, Q_{l_t}) \subseteq \Gamma_\lambda(Q_{l_1}, \dots, Q_{l_t})$.
- `Papers.«arxiv-2605.29311».multipointGamma_eq_multipointGammaParam`,
  `Papers.«arxiv-2605.29311».multipointGamma_nonempty`,
  `Papers.«arxiv-2605.29311».multipointGamma_eq_of_equiv`:
  Theorem 4.1 (`\label{thm_minimal_set}`) for embeddings and permutations of pole indices.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{S_subseteq_Gamma}` (`main_4_.tex:680–689`):
  `multipointGammaParam_subset_multipointGamma`.
- `\label{Gamma_subseteq_S}` (`main_4_.tex:732–735`):
  `multipointGamma_subset_multipointGammaParam`.
- `\label{thm_minimal_set}` (`main_4_.tex:531–545`):
  `multipointGamma_eq_multipointGammaParam`, `multipointGamma_nonempty`,
  `multipointGamma_eq_of_equiv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_29311

open TauCeti

open _root_.Polynomial _root_.TauCeti.AlgebraicGeometry _root_.FunctionField.Weierstrass

variable {K : Type*} [Field K] {p n : ℕ} {L : K[X]} {s r : ℕ} {α : K}
variable {pPoly qPoly : ℕ → K[X]} {nExp mExp : ℕ → ℕ}
variable [heq : IsLinearizedEquation K p n L s r α pPoly qPoly nExp mExp]
variable [Fact p.Prime] [CharP K p]

/-! ### 1. Ratio-Multiplication Reduction Helper -/

section RatioHelper

/-- Multiplying a function `h ∈ Fˣ` with pole divisor `∑ r, u r • Q_{l_r}` by
`p_{l_{k₂}}(x)^d * p_{l_{k₁}}(x)^(-d)` (for distinct `k₁ ≠ k₂` with `d_{l_{k₁}} = d_{l_{k₂}} = 1`
and `u k₂ ≤ d * p ^ n`) eliminates the pole at `Q_{l_{k₂}}`, leaves all places other than
`Q_{l_{k₁}}` and `Q_{l_{k₂}}` unchanged, and produces a pole order `≤ u k₁ + d * p ^ n` at
`Q_{l_{k₁}}` (with equality whenever `0 < u k₁`). -/
private theorem exists_mem_semigroup_drop_coord {t' : ℕ}
    (idx : Fin (t' + 1) ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin (t' + 1), placeDeg pPoly (idx r₀).1 = 1)
    {u : Fin (t' + 1) → ℕ}
    (hu : u ∈ multipointWeierstrassSemigroup
      (isFunctionField (p := p) (n := n) (L := L) (α := α))
      (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx))
    {k₁ k₂ : Fin (t' + 1)} (hk12 : k₁ ≠ k₂) {d : ℕ} (hu2 : u k₂ ≤ d * p ^ n) :
    let idx' : Fin t' ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) :=
      k₂.succAboveEmb.trans idx
    ∃ b : Fin t' → ℕ,
      b ∈ multipointWeierstrassSemigroup
        (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx') ∧
      (∀ r' : Fin t', k₂.succAbove r' ≠ k₁ → b r' = u (k₂.succAbove r')) ∧
      (∀ r' : Fin t', k₂.succAbove r' = k₁ →
        b r' ≤ u k₁ + d * p ^ n ∧ (0 < u k₁ → b r' = u k₁ + d * p ^ n)) := by
  classical
  intro idx'
  let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
    (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
  let P := ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx
  let P' := ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx'
  have hPinj : Function.Injective P := ramifiedPlaceTuple_injective idx
  have hP'_eq : ∀ r' : Fin t', P' r' = P (k₂.succAbove r') := fun _ ↦ rfl
  obtain ⟨h, hh⟩ := mem_multipointWeierstrassSemigroup_iff.mp hu
  let h' : (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
    h * (pPolyUnit (p := p) (n := n) (idx k₂).1 (idx k₂).2) ^ (d : ℤ) *
      (pPolyUnit (p := p) (n := n) (idx k₁).1 (idx k₁).2) ^ (-(d : ℤ))
  have hdiv_h' : Divisor.principal hF h' =
      Divisor.principal hF h +
        ((d : ℤ) * ((p ^ n : ℕ) : ℤ)) • WeilDivisor.ofPoint (P k₂) -
        ((d : ℤ) * ((p ^ n : ℕ) : ℤ)) • WeilDivisor.ofPoint (P k₁) := by
    have hp_div : ∀ r₀ : Fin (t' + 1),
        Divisor.principal hF (pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2) =
          ((p ^ n : ℕ) : ℤ) • WeilDivisor.ofPoint (P r₀) - inftyConormDivisor := fun r₀ ↦ by
      have hne : algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp)
          (pPoly (idx r₀).1) ≠ 0 := by
        rw [← pPolyUnit_def (p := p) (n := n) (idx r₀).1 (idx r₀).2]
        exact Units.ne_zero _
      have hU : pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2 =
          Units.mk0 (algebraMap K[X] (FunctionField K L s r α pPoly qPoly nExp mExp)
            (pPoly (idx r₀).1)) hne :=
        Units.ext (pPolyUnit_def (p := p) (n := n) (idx r₀).1 (idx r₀).2)
      rw [hU, principal_pPoly (p := p) (n := n) (idx r₀).1 (idx r₀).2, hd r₀, Nat.cast_one,
        one_zsmul]
      rfl
    dsimp only [h']
    rw [Divisor.principal_mul, Divisor.principal_mul, Divisor.principal_zpow,
      Divisor.principal_zpow, hp_div k₂, hp_div k₁, smul_sub, smul_sub, smul_smul, smul_smul,
      neg_mul, neg_smul, neg_smul]
    change Divisor.principal hF h +
        (((d : ℤ) * ((p ^ n : ℕ) : ℤ)) • WeilDivisor.ofPoint (P k₂) -
          (d : ℤ) • inftyConormDivisor) +
        (-(((d : ℤ) * ((p ^ n : ℕ) : ℤ)) • WeilDivisor.ofPoint (P k₁)) -
          -((d : ℤ) • inftyConormDivisor)) = _
    abel
  have hcoeff_h : ∀ Q, max (-(Divisor.principal hF h).coeff Q) 0 =
      (multipointWeierstrassDivisor P u).coeff Q := fun Q ↦ by
    rw [Divisor.coeff_principal hF, ← Divisor.coeff_poles hF, hh]
  have hcoeff_divP : ∀ Q, (multipointWeierstrassDivisor P u).coeff Q =
      if hQ : ∃ r₀ : Fin (t' + 1), P r₀ = Q then (u hQ.choose : ℤ) else 0 := fun Q ↦ by
    rw [multipointWeierstrassDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
    by_cases hQ : ∃ r₀ : Fin (t' + 1), P r₀ = Q
    · rw [dite_eq_left hQ]
      have huniq : ∀ r₀ : Fin (t' + 1), r₀ ≠ hQ.choose →
          ((u r₀ : ℤ) • WeilDivisor.ofPoint (P r₀)) Q = 0 := fun r₀ hr₀ ↦ by
        change (u r₀ : ℤ) * (WeilDivisor.ofPoint (P r₀)).coeff Q = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne
          (fun hEq ↦ hr₀ (hPinj (hEq.symm.trans hQ.choose_spec.symm))), mul_zero]
      rw [Finset.sum_eq_single hQ.choose (fun r₀ _ hr₀ ↦ huniq r₀ hr₀)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      change (u hQ.choose : ℤ) * (WeilDivisor.ofPoint (P hQ.choose)).coeff Q = _
      rw [hQ.choose_spec, WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [dite_eq_right hQ]
      refine Finset.sum_eq_zero fun r₀ _ ↦ ?_
      change (u r₀ : ℤ) * (WeilDivisor.ofPoint (P r₀)).coeff Q = 0
      rw [WeilDivisor.coeff_ofPoint_of_ne (fun hEq ↦ hQ ⟨r₀, hEq.symm⟩), mul_zero]
  have hcoeff_at : ∀ r₀ : Fin (t' + 1),
      max (-(Divisor.principal hF h).coeff (P r₀)) 0 = (u r₀ : ℤ) := fun r₀ ↦ by
    rw [hcoeff_h (P r₀), hcoeff_divP (P r₀)]
    have hex : ∃ r₁ : Fin (t' + 1), P r₁ = P r₀ := ⟨r₀, rfl⟩
    rw [dite_eq_left hex, hPinj hex.choose_spec]
  have hcoeff_h' : ∀ Q, (Divisor.principal hF h').coeff Q =
      (Divisor.principal hF h).coeff Q +
        ((d : ℤ) * ((p ^ n : ℕ) : ℤ)) * (WeilDivisor.ofPoint (P k₂)).coeff Q -
        ((d : ℤ) * ((p ^ n : ℕ) : ℤ)) * (WeilDivisor.ofPoint (P k₁)).coeff Q := fun Q ↦ by
    rw [hdiv_h', WeilDivisor.coeff_sub, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]
  let b : Fin t' → ℕ := fun r' ↦
    if k₂.succAbove r' = k₁ then
      (max (-(Divisor.principal hF h').coeff (P k₁)) 0).toNat
    else
      u (k₂.succAbove r')
  have hb_k1_cast : ((max (-(Divisor.principal hF h').coeff (P k₁)) 0).toNat : ℤ) =
      max (-(Divisor.principal hF h').coeff (P k₁)) 0 :=
    Int.toNat_of_nonneg (le_max_right _ _)
  have hpoles_h' : Divisor.poles hF h' = multipointWeierstrassDivisor P' b := by
    refine WeilDivisor.ext fun Q ↦ ?_
    rw [Divisor.coeff_poles, ← Divisor.coeff_principal hF, hcoeff_h' Q]
    have hcoeff_divP' : (multipointWeierstrassDivisor P' b).coeff Q =
        if hQ : ∃ r' : Fin t', P' r' = Q then (b hQ.choose : ℤ) else 0 := by
      rw [multipointWeierstrassDivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
      by_cases hQ : ∃ r' : Fin t', P' r' = Q
      · rw [dite_eq_left hQ]
        have hP'inj : Function.Injective P' := ramifiedPlaceTuple_injective idx'
        have huniq : ∀ r' : Fin t', r' ≠ hQ.choose →
            ((b r' : ℤ) • WeilDivisor.ofPoint (P' r')) Q = 0 := fun r' hr' ↦ by
          change (b r' : ℤ) * (WeilDivisor.ofPoint (P' r')).coeff Q = 0
          rw [WeilDivisor.coeff_ofPoint_of_ne
            (fun hEq ↦ hr' (hP'inj (hEq.symm.trans hQ.choose_spec.symm))), mul_zero]
        rw [Finset.sum_eq_single hQ.choose (fun r' _ hr' ↦ huniq r' hr')
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        change (b hQ.choose : ℤ) * (WeilDivisor.ofPoint (P' hQ.choose)).coeff Q = _
        rw [hQ.choose_spec, WeilDivisor.coeff_ofPoint_self, mul_one]
      · rw [dite_eq_right hQ]
        refine Finset.sum_eq_zero fun r' _ ↦ ?_
        change (b r' : ℤ) * (WeilDivisor.ofPoint (P' r')).coeff Q = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun hEq ↦ hQ ⟨r', hEq.symm⟩), mul_zero]
    rw [hcoeff_divP']
    by_cases hQ2 : Q = P k₂
    · subst hQ2
      have hnot : ¬ ∃ r' : Fin t', P' r' = P k₂ := fun ⟨r', hr'⟩ ↦
        Fin.succAbove_ne k₂ r' (hPinj hr')
      rw [dite_eq_right hnot, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hk12.symm), mul_one, mul_zero, sub_zero]
      have hle : -(Divisor.principal hF h).coeff (P k₂) ≤ (u k₂ : ℤ) :=
        (le_max_left _ _).trans_eq (hcoeff_at k₂)
      have hu2Z : (u k₂ : ℤ) ≤ (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hu2
      exact max_eq_right (by linarith)
    · by_cases hQ1 : Q = P k₁
      · subst hQ1
        obtain ⟨r₁', hr₁'⟩ := Fin.exists_succAbove_eq hk12
        have hex : ∃ r' : Fin t', P' r' = P k₁ := ⟨r₁', by rw [hP'_eq, hr₁']⟩
        have hch : k₂.succAbove hex.choose = k₁ := hPinj hex.choose_spec
        have hb_ch : b hex.choose = (max (-(Divisor.principal hF h').coeff (P k₁)) 0).toNat := by
          simp [b, hch]
        rw [dite_eq_left hex, hb_ch, hb_k1_cast, hcoeff_h' (P k₁)]
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ2,
          WeilDivisor.coeff_ofPoint_of_ne hQ1, mul_zero, add_zero, sub_zero,
          hcoeff_h Q, hcoeff_divP Q]
        by_cases hQ : ∃ r₀ : Fin (t' + 1), P r₀ = Q
        · obtain ⟨r₀, rfl⟩ := hQ
          have hr₀_ne2 : r₀ ≠ k₂ := fun hEq ↦ hQ2 (congrArg P hEq)
          have hr₀_ne1 : r₀ ≠ k₁ := fun hEq ↦ hQ1 (congrArg P hEq)
          obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hr₀_ne2
          have hex : ∃ r₁ : Fin (t' + 1), P r₁ = P r₀ := ⟨r₀, rfl⟩
          have hex' : ∃ q' : Fin t', P' q' = P r₀ := ⟨r', by rw [hP'_eq, hr']⟩
          have hch : hex.choose = r₀ := hPinj hex.choose_spec
          have hch' : k₂.succAbove hex'.choose = r₀ := hPinj hex'.choose_spec
          rw [dite_eq_left hex, dite_eq_left hex', hch]
          simp [b, hch', hr₀_ne1]
        · have hnot' : ¬ ∃ q' : Fin t', P' q' = Q := fun ⟨q', hq'⟩ ↦
            hQ ⟨k₂.succAbove q', hq'⟩
          rw [dite_eq_right hQ, dite_eq_right hnot']
  refine ⟨b, mem_multipointWeierstrassSemigroup_iff.mpr ⟨h', hpoles_h'⟩,
    fun r' hr' ↦ by simp [b, hr'], fun r' hr' ↦ ?_⟩
  have hbk1 : (b r' : ℤ) = max (-(Divisor.principal hF h').coeff (P k₁)) 0 := by
    simp [b, hr']
  have hord_k1 : -(Divisor.principal hF h').coeff (P k₁) =
      -(Divisor.principal hF h).coeff (P k₁) + (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
    rw [hcoeff_h' (P k₁), WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hk12),
      WeilDivisor.coeff_ofPoint_self, mul_zero, add_zero, mul_one]; ring
  have hle_k1 : -(Divisor.principal hF h).coeff (P k₁) ≤ (u k₁ : ℤ) :=
    (le_max_left _ _).trans_eq (hcoeff_at k₁)
  refine ⟨?_, fun hu1_pos ↦ ?_⟩
  · have : (b r' : ℤ) ≤ (u k₁ : ℤ) + (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
      rw [hbk1, hord_k1]; exact max_le (by linarith) (by positivity)
    exact_mod_cast this
  · have hneg_eq : -(Divisor.principal hF h).coeff (P k₁) = (u k₁ : ℤ) := by
      have hm := hcoeff_at k₁
      have hu1Z : (0 : ℤ) < (u k₁ : ℤ) := Int.natCast_pos.mpr hu1_pos
      rcases le_total (-(Divisor.principal hF h).coeff (P k₁)) 0 with hle0 | hge0
      · rw [max_eq_right hle0] at hm; omega
      · rw [max_eq_left hge0] at hm; exact hm
    have : (b r' : ℤ) = (u k₁ : ℤ) + (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
      rw [hbk1, hord_k1, hneg_eq]
      exact max_eq_left (by positivity)
    exact_mod_cast this

include heq in
omit [CharP K p] in
/-- Auxiliary lemma: `⌈i λ n_k / p^n⌉ - ⌊i λ n_k / p^n⌋ = 1` for `i ∈ [1, p^n - 1]`,
`gcd(p, λ) = 1`, and `k ∈ poleIndexSet`. -/
private lemma ceil_sub_floor_poleMult {k : ℕ}
    (hk : k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ⌈(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = 1 := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hi_b := Finset.mem_Icc.mp hi
  have hgcd : Int.gcd (lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ))
      ((p ^ n : ℕ) : ℤ) = 1 := by
    have hc1 : Nat.Coprime lam.natAbs p := Nat.coprime_comm.mp hlam
    have hc2 : Nat.Coprime (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k) p :=
      poleMult_coprime heq hk
    rw [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      ← Nat.coprime_iff_gcd_eq_one]
    exact (hc1.mul_left hc2).pow_right n
  simpa only [mul_assoc] using
    FloorCeil.ceil_sub_floor_natCast_mul_div_of_gcd_eq_one hi_b.1 (by omega : i < p ^ n) hgcd

include heq in
omit [CharP K p] in
/-- Strict floor inequality `p^n * ⌊i λ n_k / p^n⌋ < i λ n_k` for `i ∈ [1, p^n - 1]`,
`gcd(p, λ) = 1`, and `k ∈ poleIndexSet`. -/
private lemma natCast_mul_floor_lt_poleMult {k : ℕ}
    (hk : k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    ((p ^ n : ℕ) : ℤ) *
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ <
      (i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hcf := ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) hk hlam hi
  refine FloorCeil.natCast_mul_floor_intCast_div_lt_of_not_dvd hN fun hdvd ↦ ?_
  have h0 := FloorCeil.ceil_sub_floor_intCast_div_natCast_of_dvd hN hdvd
  omega

include heq in
omit [CharP K p] in
/-- Strict ceiling inequality `i λ n_k < p^n * ⌈i λ n_k / p^n⌉` for `i ∈ [1, p^n - 1]`,
`gcd(p, λ) = 1`, and `k ∈ poleIndexSet`. -/
private lemma poleMult_lt_natCast_mul_ceil {k : ℕ}
    (hk : k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp)) {lam : ℤ}
    (hlam : Int.gcd (p : ℤ) lam = 1) {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    (i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) <
      ((p ^ n : ℕ) : ℤ) *
        ⌈(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hcf := ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) hk hlam hi
  have hle := FloorCeil.le_natCast_mul_ceil_intCast_div hN
    ((i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ))
  have hne : ((p ^ n : ℕ) : ℤ) *
      ⌈(((i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≠
      (i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) := fun hEq ↦ by
    have hdvd : ((p ^ n : ℕ) : ℤ) ∣
        (i : ℤ) * lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) := ⟨_, hEq.symm⟩
    have h0 := FloorCeil.ceil_sub_floor_intCast_div_natCast_of_dvd hN hdvd
    omega
  omega

end RatioHelper

/-! ### 2. Both Inclusions and Theorem 4.1 (`\label{S_subseteq_Gamma}`, `\label{Gamma_subseteq_S}`,
`\label{thm_minimal_set}`) -/

section MainTheorem

/-- **First inclusion (`Γ_λ ⊆ Γ`)**: for all `2 ≤ t`, distinct totally ramified
rational pole places `Q_{l_1}, …, Q_{l_t}` (`d_{l_k} = 1`), and `Int.gcd (p : ℤ) lam = 1`,
`Γ_λ(Q_{l_1}, …, Q_{l_t}) ⊆ Γ(Q_{l_1}, …, Q_{l_t})`. -/
theorem multipointGammaParam_subset_multipointGamma {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
      (nExp := nExp) (mExp := mExp) idx lam ⊆
      multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) := by
  induction t with
  | zero => omega
  | succ t' ih =>
    rcases eq_or_lt_of_le ht with ht2 | ht3
    · have ht'1 : t' = 1 := by omega
      subst ht'1
      rw [multipointGamma_pair_eq_multipointGammaParam (p := p) (n := n) idx hd hlam]
    · have ht' : 2 ≤ t' := by omega
      let n₀ := nZero s r pPoly qPoly nExp mExp
      let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      let P := ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx
      intro a ha
      have haH : a ∈ multipointWeierstrassSemigroup hF P :=
        multipointGammaParam_subset_semigroup (p := p) (n := n) idx hd lam ha
      obtain ⟨ha_pos, i, hi, j, hlo, hsum, ha_eq⟩ := ha
      rw [mem_multipointGamma_iff_of_two_le hF ht]
      let r₀ : Fin (t' + 1) := ⟨0, by omega⟩
      refine ⟨ha_pos, r₀, isMinimalInFiber_iff.mpr ⟨haH, fun u huH hu0 hule ↦ ?_⟩⟩
      by_contra hne
      have hex_lt : ∃ k₁ : Fin (t' + 1), u k₁ < a k₁ := by
        by_contra hall
        push Not at hall
        exact hne (funext fun r ↦ le_antisymm (hule r) (hall r))
      obtain ⟨k₁, hk₁_lt⟩ := hex_lt
      have hk₁_ne0 : k₁ ≠ r₀ := fun hEq ↦ by subst hEq; omega
      have hcard_rem : 1 ≤ ((Finset.univ.erase r₀).erase k₁).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hk₁_ne0, Finset.mem_univ k₁⟩),
          Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]
        omega
      obtain ⟨k₂, hk₂_mem⟩ :=
        Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase r₀).erase k₁).card)
      have hk₂_ne1 : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
      have hk₂_ne0 : k₂ ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk₂_mem)).1
      let fl2 : ℤ :=
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx k₂).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋
      let dZ : ℤ := j k₂ - fl2
      have hcf2 := ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) (idx k₂).2 hlam hi
      have hdZ_pos : 1 ≤ dZ := by linarith [hlo k₂]
      let d : ℕ := dZ.toNat
      have hd_cast : (d : ℤ) = dZ := Int.toNat_of_nonneg (by omega)
      have hu2_le : u k₂ ≤ d * p ^ n := by
        have hlt := natCast_mul_floor_lt_poleMult (p := p) (n := n) (L := L) (α := α)
          (idx k₂).2 hlam hi
        have ha2 := ha_eq k₂
        have : (u k₂ : ℤ) ≤ (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
          have : (u k₂ : ℤ) ≤ (a k₂ : ℤ) := Int.ofNat_le.mpr (hule k₂)
          rw [hd_cast]; dsimp only [dZ, fl2] at *; nlinarith
        exact_mod_cast this
      let idx' : Fin t' ↪ poleIndexSet s n₀ := k₂.succAboveEmb.trans idx
      have hd' : ∀ q' : Fin t', placeDeg pPoly (idx' q').1 = 1 := fun q' ↦ hd (k₂.succAbove q')
      obtain ⟨b, hbH, hb_ne, hb_eq⟩ :=
        exists_mem_semigroup_drop_coord (p := p) (n := n) idx hd huH hk₂_ne1.symm hu2_le
      -- Construct `c ∈ Γ_λ(idx')` by merging coordinate `k₂` into `k₁`
      let j' : Fin t' → ℤ := fun q' ↦
        if k₂.succAbove q' = k₁ then j k₁ + dZ else j (k₂.succAbove q')
      let c : Fin t' → ℕ := fun q' ↦
        if k₂.succAbove q' = k₁ then a k₁ + d * p ^ n else a (k₂.succAbove q')
      obtain ⟨k₁', hk₁'⟩ := Fin.exists_succAbove_eq hk₂_ne1.symm
      obtain ⟨r₀', hr₀'⟩ := Fin.exists_succAbove_eq hk₂_ne0.symm
      have hr₀'_ne : k₂.succAbove r₀' ≠ k₁ := hr₀'.symm ▸ hk₁_ne0.symm
      have hc_mem : c ∈ multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx' lam := by
        refine ⟨fun q' ↦ ?_, i, hi, j', fun q' ↦ ?_, ?_, fun q' ↦ ?_⟩
        · dsimp only [c]; split_ifs
          · exact Nat.add_pos_left (ha_pos k₁) _
          · exact ha_pos _
        · dsimp only [j']; split_ifs with hq
          · have : (idx' q').1 = (idx k₁).1 := congrArg (fun x ↦ (idx x).1) hq
            rw [this]; linarith [hlo k₁]
          · exact hlo (k₂.succAbove q')
        · have hsum_j' : ∑ q' : Fin t', j' q' = (∑ q : Fin (t' + 1), j q) - j k₂ + dZ := by
            have h1 : ∑ q' : Fin t', j' q' =
                (∑ q' : Fin t', j (k₂.succAbove q')) + dZ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁'),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ k₁')]
              have hrest : ∑ q' ∈ Finset.univ.erase k₁', j' q' =
                  ∑ q' ∈ Finset.univ.erase k₁', j (k₂.succAbove q') :=
                Finset.sum_congr rfl fun q' hq' ↦ by
                  have hne' : k₂.succAbove q' ≠ k₁ := fun hEq ↦
                    (Finset.mem_erase.mp hq').1
                      (Fin.succAbove_right_injective (hEq.trans hk₁'.symm))
                  simp [j', hne']
              simp only [j', hk₁', ↓reduceIte, hrest]; ring
            have h2 : ∑ q : Fin (t' + 1), j q = j k₂ + ∑ q' : Fin t', j (k₂.succAbove q') :=
              Fin.sum_univ_succAbove j k₂
            linarith
          have hsum_fl : ∑ q : Fin (t' + 1),
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ =
              fl2 + ∑ q' : Fin t',
                ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx' q').1 : ℤ) : ℤ) : ℚ) /
                  ((p ^ n : ℕ) : ℚ)⌋ :=
            Fin.sum_univ_succAbove (fun q ↦
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋) k₂
          rw [hsum_j', hsum, multipointSumTarget_def, multipointSumTarget_def, hsum_fl]
          dsimp only [dZ]; ring
        · dsimp only [c, j']; split_ifs with hq
          · have : (idx' q').1 = (idx k₁).1 := congrArg (fun x ↦ (idx x).1) hq
            rw [this, Nat.cast_add, Nat.cast_mul, hd_cast, ha_eq k₁]; ring
          · exact ha_eq (k₂.succAbove q')
      have hc_gamma := ih ht' idx' hd' hc_mem
      have hc_min := (exists_isMinimalInFiber_iff_forall hF (by omega : 1 ≤ t')
        (ramifiedPlaceTuple_injective idx')
        (fun q' ↦ (degree_ramifiedPlace _ _).trans (hd' q'))
        ((mem_multipointGamma_iff_of_two_le hF ht').mp hc_gamma).1).mp
        ((mem_multipointGamma_iff_of_two_le hF ht').mp hc_gamma).2 r₀'
      have hb_r0 : b r₀' = c r₀' := by
        rw [hb_ne r₀' hr₀'_ne]; dsimp only [c]; rw [ite_eq_right hr₀'_ne, hr₀', hu0]
      have hb_le_c : b ≤ c := fun q' ↦ by
        by_cases hq : k₂.succAbove q' = k₁
        · simp only [c, hq, ↓reduceIte]
          exact (hb_eq q' hq).1.trans (Nat.add_le_add_right (hule k₁) _)
        · rw [hb_ne q' hq]; simp only [c, hq, ↓reduceIte]; exact hule (k₂.succAbove q')
      have hb_eq_c := (isMinimalInFiber_iff.mp hc_min).2 b hbH hb_r0 hb_le_c
      have hlt_k1' : b k₁' < c k₁' := by
        simp only [c, hk₁', ↓reduceIte]
        exact (hb_eq k₁' hk₁').1.trans_lt (Nat.add_lt_add_right hk₁_lt _)
      exact absurd (congrFun hb_eq_c k₁') hlt_k1'.ne

/-- **Second inclusion (`Γ ⊆ Γ_λ`)**: for all `2 ≤ t`, distinct totally ramified
rational pole places `Q_{l_1}, …, Q_{l_t}` (`d_{l_k} = 1`), and `Int.gcd (p : ℤ) lam = 1`,
`Γ(Q_{l_1}, …, Q_{l_t}) ⊆ Γ_λ(Q_{l_1}, …, Q_{l_t})`. -/
theorem multipointGamma_subset_multipointGammaParam {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) ⊆
      multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam := by
  classical
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases eq_or_lt_of_le ht with rfl | ht3
    · rw [multipointGamma_pair_eq_multipointGammaParam (p := p) (n := n) idx hd hlam]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have ht' : 2 ≤ t' := by omega
      let n₀ := nZero s r pPoly qPoly nExp mExp
      let hF := isFunctionField (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
        (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp)
      let P := ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx
      have hPdeg : ∀ q : Fin (t' + 1), (P q).degree = 1 :=
        fun q ↦ (degree_ramifiedPlace _ _).trans (hd q)
      intro a ha
      obtain ⟨ha_pos, ha_min_ex⟩ := (mem_multipointGamma_iff_of_two_le hF ht).mp ha
      have ha_min_all :=
        (exists_isMinimalInFiber_iff_forall hF (by omega : 1 ≤ t' + 1)
          (ramifiedPlaceTuple_injective idx) hPdeg ha_pos).mp ha_min_ex
      have haH : a ∈ multipointWeierstrassSemigroup hF P :=
        (isMinimalInFiber_iff.mp (ha_min_all ⟨0, by omega⟩)).1
      -- Each coordinate `a q` is a gap of `Q_{l_q}` and shares the same index `i`
      have hcoord_gap : ∀ q : Fin (t' + 1), ∃ i_q ∈ Finset.Icc 1 (p ^ n - 1), ∃ j_q : ℤ,
          ⌈(((i_q : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌉ ≤ j_q ∧
          (a q : ℤ) = j_q * ((p ^ n : ℕ) : ℤ) -
            (i_q : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) := fun q ↦ by
        have hgap := isGap_of_mem_multipointGamma hF ht (ramifiedPlaceTuple_injective idx)
          hPdeg ha q
        obtain ⟨i_q, hi_q, j_q, hlo_q, -, heq_q⟩ :=
          (isGap_ramifiedPlace_iff_exists_param (idx q).2 (hd q) hlam (a q)).mp hgap
        exact ⟨i_q, hi_q, j_q, hlo_q, heq_q⟩
      choose i_vec hi_vec j hlo_vec ha_eq_vec using hcoord_gap
      let r₀ : Fin (t' + 1) := ⟨0, by omega⟩
      let i : ℕ := i_vec r₀
      have hi : i ∈ Finset.Icc 1 (p ^ n - 1) := hi_vec r₀
      have hi_eq : ∀ q : Fin (t' + 1), i_vec q = i := fun q ↦
        same_param_index_of_mem_multipointGamma (p := p) (n := n) ht idx hd hlam ha hi_vec
          ha_eq_vec q r₀
      have hlo : ∀ q : Fin (t' + 1),
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌉ ≤ j q := fun q ↦ by
        simpa only [hi_eq q] using hlo_vec q
      have ha_eq : ∀ q : Fin (t' + 1),
          (a q : ℤ) = j q * ((p ^ n : ℕ) : ℤ) -
            (i : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) := fun q ↦ by
        simpa only [hi_eq q] using ha_eq_vec q
      -- Pick `k₁ ≠ r₀` maximizing `j q - ⌊i λ n_{l_q} / p^n⌋` and `k₂ ∉ {r₀, k₁}`
      let fl : Fin (t' + 1) → ℤ := fun q ↦
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋
      let gapShift : Fin (t' + 1) → ℤ := fun q ↦ j q - fl q
      have hrem_ne : (Finset.univ.erase r₀).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := congrArg Finset.card hemp
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin, Finset.card_empty] at hc
        omega
      obtain ⟨k₁, hk₁_mem, hk₁_max⟩ :=
        Finset.exists_max_image (Finset.univ.erase r₀) gapShift hrem_ne
      have hk₁_ne0 : k₁ ≠ r₀ := (Finset.mem_erase.mp hk₁_mem).1
      have hcard_rem2 : 0 < ((Finset.univ.erase r₀).erase k₁).card := by
        rw [Finset.card_erase_of_mem hk₁_mem, Finset.card_erase_of_mem (Finset.mem_univ r₀),
          Finset.card_fin]
        omega
      obtain ⟨k₂, hk₂_mem⟩ := Finset.card_pos.mp hcard_rem2
      have hk₂_ne1 : k₂ ≠ k₁ := (Finset.mem_erase.mp hk₂_mem).1
      have hk₂_mem_rem : k₂ ∈ Finset.univ.erase r₀ := Finset.mem_of_mem_erase hk₂_mem
      have hk₂_ne0 : k₂ ≠ r₀ := (Finset.mem_erase.mp hk₂_mem_rem).1
      have hmax_le : gapShift k₂ ≤ gapShift k₁ := hk₁_max k₂ hk₂_mem_rem
      -- Multiply `h` by `(p_{l_{k₂}} / p_{l_{k₁}})^{gapShift k₂}`
      let dZ : ℤ := gapShift k₂
      have hcf2 := ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) (idx k₂).2 hlam hi
      have hdZ_pos : 1 ≤ dZ := by dsimp only [dZ, gapShift, fl]; linarith [hlo k₂]
      let d : ℕ := dZ.toNat
      have hd_cast : (d : ℤ) = dZ := Int.toNat_of_nonneg (by omega)
      have ha2_le : a k₂ ≤ d * p ^ n := by
        have hlt := natCast_mul_floor_lt_poleMult (p := p) (n := n) (L := L) (α := α)
          (idx k₂).2 hlam hi
        have : (a k₂ : ℤ) ≤ (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
          rw [ha_eq k₂, hd_cast]; dsimp only [dZ, gapShift, fl] at *; nlinarith
        exact_mod_cast this
      let idx' : Fin t' ↪ poleIndexSet s n₀ := k₂.succAboveEmb.trans idx
      let P' := ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx'
      obtain ⟨w, hwH, hw_ne, hw_eq⟩ :=
        exists_mem_semigroup_drop_coord (p := p) (n := n) idx hd haH hk₂_ne1.symm ha2_le
      obtain ⟨r₀', hr₀'⟩ := Fin.exists_succAbove_eq hk₂_ne0.symm
      obtain ⟨k₁', hk₁'⟩ := Fin.exists_succAbove_eq hk₂_ne1.symm
      have hr₀'_ne_k₁' : r₀' ≠ k₁' := fun hEq ↦ hk₁_ne0 (by rw [← hk₁', ← hr₀', hEq])
      have hw_r0 : w r₀' = a r₀ := by
        rw [hw_ne r₀' (hr₀'.symm ▸ hk₁_ne0.symm), hr₀']
      have hw_k1 : w k₁' = a k₁ + d * p ^ n := (hw_eq k₁' hk₁').2 (ha_pos k₁)
      -- Pick `b ∈ \tilde{Γ}(P')` with `b ≤ w` and `b r₀' = w r₀' = a r₀`
      obtain ⟨b, hb_minset, hble_w, hb_r0⟩ :=
        exists_mem_multipointMinimalGeneratingSet_le hF (by omega : 1 ≤ t') hwH r₀'
      obtain ⟨u, hu_pos, eM, v, hv_gamma, hv_ext⟩ :=
        (mem_multipointMinimalGeneratingSet_iff).mp hb_minset
      -- Prove `a k₁ < b k₁'` (otherwise extending `b` by `0` at `k₂` contradicts minimality of `a`)
      have ha1_lt_b1 : a k₁ < b k₁' := by
        by_contra hle1
        push Not at hle1
        let eFull : Fin u ↪o Fin (t' + 1) := eM.trans k₂.succAboveOrderEmb
        let bExt : Fin (t' + 1) → ℕ := tupleExtend eFull v
        have hbExt_mem : bExt ∈ multipointWeierstrassSemigroup hF P :=
          multipointMinimalGeneratingSet_subset hF P
            ((mem_multipointMinimalGeneratingSet_iff).mpr
              ⟨u, hu_pos, eFull, v, hv_gamma, rfl⟩)
        have hbExt_succ : ∀ q' : Fin t', bExt (k₂.succAbove q') = b q' := fun q' ↦ by
          rw [← hv_ext]
          by_cases hq : ∃ m : Fin u, eM m = q'
          · obtain ⟨m, rfl⟩ := hq
            change tupleExtend eFull v (eFull m) = tupleExtend eM v (eM m)
            simp
          · push Not at hq
            have hq_full : ∀ m : Fin u, k₂.succAbove q' ≠ eFull m := fun m hEq ↦
              hq m (Fin.succAbove_right_injective hEq.symm)
            dsimp only [bExt]
            rw [tupleExtend_apply_of_forall_ne eFull v hq_full,
              tupleExtend_apply_of_forall_ne eM v fun m hEq ↦ hq m hEq.symm]
        have hbExt_k2 : bExt k₂ = 0 :=
          tupleExtend_apply_of_forall_ne eFull v fun m hEq ↦
            Fin.succAbove_ne k₂ (eM m) hEq.symm
        have hbExt_r0 : bExt r₀ = a r₀ := by rw [← hr₀', hbExt_succ r₀', hb_r0, hw_r0, hr₀']
        have hbExt_le : bExt ≤ a := fun q ↦ by
          by_cases hq2 : q = k₂
          · subst hq2; rw [hbExt_k2]; exact Nat.zero_le _
          · obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq2
            rw [hbExt_succ q']
            by_cases hq1 : k₂.succAbove q' = k₁
            · have : q' = k₁' := Fin.succAbove_right_injective (hq1.trans hk₁'.symm)
              subst this; rwa [hk₁']
            · exact (hble_w q').trans_eq (hw_ne q' hq1)
        have hEq_ext :=
          (isMinimalInFiber_iff.mp (ha_min_all r₀)).2 bExt hbExt_mem hbExt_r0 hbExt_le
        have := congrFun hEq_ext k₂
        rw [hbExt_k2] at this
        exact absurd this.symm (ha_pos k₂).ne'
      -- Both `r₀'` and `k₁'` lie in `Set.range eM`, so `2 ≤ u < t' + 1`
      have hmem_range_of_pos : ∀ q' : Fin t', 0 < b q' → ∃ m : Fin u, eM m = q' := fun q' hpos ↦ by
        by_contra hnot
        push Not at hnot
        have hb0 : b q' = 0 := by
          rw [← hv_ext]
          exact tupleExtend_apply_of_forall_ne eM v fun m hEq ↦ hnot m hEq.symm
        omega
      obtain ⟨m₀, hm₀⟩ := hmem_range_of_pos r₀' (by rw [hb_r0, hw_r0]; exact ha_pos r₀)
      obtain ⟨m₁, hm₁⟩ := hmem_range_of_pos k₁' (lt_trans (ha_pos k₁) ha1_lt_b1)
      have hm₀_ne_m₁ : m₀ ≠ m₁ := fun hEq ↦ hr₀'_ne_k₁' (by rw [← hm₀, ← hm₁, hEq])
      have hu_ge2 : 2 ≤ u := by
        have hsub : ({m₀, m₁} : Finset (Fin u)) ⊆ Finset.univ := Finset.subset_univ _
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hm₀_ne_m₁, Finset.card_fin] at hcard
        exact hcard
      have hu_le_t' : u ≤ t' := by
        have := Fintype.card_le_of_injective eM eM.injective
        simpa using this
      -- Apply strong IH to `v ∈ Γ(idxM)`
      let eMFull : Fin u ↪o Fin (t' + 1) := eM.trans k₂.succAboveOrderEmb
      let idxM : Fin u ↪ poleIndexSet s n₀ := eMFull.toEmbedding.trans idx
      have hdM : ∀ m : Fin u, placeDeg pPoly (idxM m).1 = 1 := fun m ↦ hd (eMFull m)
      have hv_param : v ∈ multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idxM lam :=
        ih u (by omega) hu_ge2 idxM hdM hv_gamma
      obtain ⟨hv_pos, iM, hiM, T, hT_lo, hT_sum, hv_eq⟩ := hv_param
      have hv_m0 : v m₀ = a r₀ := by
        have : b (eM m₀) = v m₀ := by rw [← hv_ext, tupleExtend_apply_embedding]
        rw [← this, hm₀, hb_r0, hw_r0]
      have hiM_eq : iM = i := by
        have hidx0 : (idxM m₀).1 = (idx r₀).1 := by
          change (idx (k₂.succAbove (eM m₀))).1 = (idx r₀).1; rw [hm₀, hr₀']
        have hcast : (T m₀ * ((p ^ n : ℕ) : ℤ) -
            (iM : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) =
            j r₀ * ((p ^ n : ℕ) : ℤ) - (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) := by
          rw [← hidx0, ← hv_eq m₀, hv_m0, ha_eq r₀, hidx0]
        exact (gap_param_unique (K := K) (p := p) (n := n) (L := L) (α := α)
          (idx r₀).2 hlam hiM hi hcast).1
      subst hiM_eq
      -- Lower bound on `T m₁ - dZ`
      have hT1_ge : j k₁ + 1 ≤ T m₁ := by
        have hv_m1 : v m₁ = b k₁' := by
          rw [← hv_ext, ← hm₁, tupleExtend_apply_embedding]
        have hidx1 : (idxM m₁).1 = (idx k₁).1 := by
          change (idx (k₂.succAbove (eM m₁))).1 = (idx k₁).1; rw [hm₁, hk₁']
        have hltZ : (a k₁ : ℤ) < (v m₁ : ℤ) := by rw [hv_m1]; exact_mod_cast ha1_lt_b1
        rw [ha_eq k₁, hv_eq m₁, hidx1] at hltZ
        have hN : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) :=
          Int.natCast_pos.mpr (pow_pos (Fact.out : p.Prime).pos n)
        nlinarith
      have hT1_sub_lo :
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx k₁).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌉ ≤ T m₁ - dZ := by
        have hcf1 := ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) (idx k₁).2 hlam hi
        dsimp only [dZ, gapShift, fl] at hmax_le ⊢
        linarith
      -- Construct `c` supported on `S_plus = insert k₂ (image eMFull univ)`
      let S_plus : Finset (Fin (t' + 1)) := insert k₂ (Finset.univ.image eMFull)
      have hk2_not_img : k₂ ∉ Finset.univ.image eMFull := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro m hEq
        exact Fin.succAbove_ne k₂ (eM m) hEq
      have hcard_S : S_plus.card = u + 1 := by
        rw [Finset.card_insert_of_notMem hk2_not_img,
          Finset.card_image_of_injective _ eMFull.injective, Finset.card_fin]
      let ePlus : Fin (u + 1) ↪o Fin (t' + 1) := S_plus.orderEmbOfFin hcard_S
      let idxPlus : Fin (u + 1) ↪ poleIndexSet s n₀ := ePlus.toEmbedding.trans idx
      have hmem_S : ∀ q : Fin (t' + 1), q ∈ S_plus ↔ q = k₂ ∨ ∃ m : Fin u, eMFull m = q :=
        fun q ↦ by simp [S_plus]
      -- Define `JPlus : Fin (u + 1) → ℤ` and `cSub : Fin (u + 1) → ℕ`
      let JPlus : Fin (u + 1) → ℤ := fun z ↦
        if h2 : ePlus z = k₂ then j k₂
        else if hm : ∃ m : Fin u, eMFull m = ePlus z then
          if hm.choose = m₁ then T m₁ - dZ else T hm.choose
        else 0
      have hJPlus_k2 : ∀ z : Fin (u + 1), ePlus z = k₂ → JPlus z = j k₂ := fun z hz ↦ by
        simp [JPlus, hz]
      have hJPlus_m : ∀ (z : Fin (u + 1)) (m : Fin u), ePlus z = eMFull m →
          JPlus z = if m = m₁ then T m₁ - dZ else T m := fun z m hzm ↦ by
        have hne2 : ePlus z ≠ k₂ := by rw [hzm]; exact Fin.succAbove_ne k₂ (eM m)
        have hex : ∃ m' : Fin u, eMFull m' = ePlus z := ⟨m, hzm.symm⟩
        have hch : hex.choose = m := eMFull.injective (hex.choose_spec.trans hzm)
        dsimp only [JPlus]
        rw [dite_eq_right hne2, dite_eq_left hex, hch]
      -- Each `z : Fin (u + 1)` either maps to `k₂` or to `eMFull m` for unique `m : Fin u`
      have hePlus_cases : ∀ z : Fin (u + 1),
          ePlus z = k₂ ∨ ∃ m : Fin u, eMFull m = ePlus z := fun z ↦
        (hmem_S (ePlus z)).mp (Finset.orderEmbOfFin_mem S_plus hcard_S z)
      -- Check `JPlus` satisfies lower bounds, positivity, and sum target for `idxPlus`
      have hJPlus_lo : ∀ z : Fin (u + 1),
          ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idxPlus z).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌉ ≤ JPlus z := fun z ↦ by
        rcases hePlus_cases z with hz2 | ⟨m, hzm⟩
        · rw [hJPlus_k2 z hz2]
          have : (idxPlus z).1 = (idx k₂).1 := congrArg (fun x ↦ (idx x).1) hz2
          rw [this]; exact hlo k₂
        · rw [hJPlus_m z m hzm.symm]
          have : (idxPlus z).1 = (idxM m).1 := congrArg (fun x ↦ (idx x).1) hzm.symm
          rw [this]
          by_cases hm1 : m = m₁
          · subst m
            simp only [↓reduceIte]
            have hidx1 : (idxM m₁).1 = (idx k₁).1 := by
              change (idx (k₂.succAbove (eM m₁))).1 = (idx k₁).1; rw [hm₁, hk₁']
            rw [hidx1]; exact hT1_sub_lo
          · simp only [hm1, ↓reduceIte]; exact hT_lo m
      -- Equivalence `Fin (u + 1) ≃ Option (Fin u)` matching `k₂ ↦ none` and `eMFull m ↦ some m`
      have hsum_ePlus : ∀ f : Fin (t' + 1) → ℤ,
          ∑ z : Fin (u + 1), f (ePlus z) = f k₂ + ∑ m : Fin u, f (eMFull m) := fun f ↦ by
        have h1 : ∑ z : Fin (u + 1), f (ePlus z) = ∑ q ∈ S_plus, f q := by
          rw [← Finset.sum_image (f := f) (g := ePlus) (fun _ _ _ _ h ↦ ePlus.injective h)]
          congr 1; ext q
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
        rw [h1, Finset.sum_insert hk2_not_img,
          Finset.sum_image (fun _ _ _ _ h ↦ eMFull.injective h)]
      have hJPlus_sum : ∑ z : Fin (u + 1), JPlus z =
          multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
            (nExp := nExp) (mExp := mExp) idxPlus lam i := by
        let g : Fin (t' + 1) → ℤ := fun q ↦
          if q = k₂ then j k₂
          else if hm : ∃ m : Fin u, eMFull m = q then
            if hm.choose = m₁ then T m₁ - dZ else T hm.choose
          else 0
        have hg_eq : ∀ z : Fin (u + 1), JPlus z = g (ePlus z) := fun _ ↦ rfl
        have hsum_g : ∑ z : Fin (u + 1), JPlus z = j k₂ + ((∑ m : Fin u, T m) - dZ) := by
          simp_rw [hg_eq, hsum_ePlus g]
          have hg2 : g k₂ = j k₂ := by simp [g]
          have hgm : ∀ m : Fin u, g (eMFull m) = if m = m₁ then T m₁ - dZ else T m := fun m ↦ by
            have hne2 : eMFull m ≠ k₂ := Fin.succAbove_ne k₂ (eM m)
            have hex : ∃ m' : Fin u, eMFull m' = eMFull m := ⟨m, rfl⟩
            have hch : hex.choose = m := eMFull.injective hex.choose_spec
            dsimp only [g]
            rw [ite_eq_right hne2, dite_eq_left hex, hch]
          rw [hg2, Finset.sum_congr rfl fun m _ ↦ hgm m,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁)]
          simp only [↓reduceIte]
          have hrest : ∑ m ∈ Finset.univ.erase m₁, (if m = m₁ then T m₁ - dZ else T m) =
              ∑ m ∈ Finset.univ.erase m₁, T m :=
            Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]
          rw [hrest]; ring
        have hfl_sum : ∑ z : Fin (u + 1),
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idxPlus z).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ =
            fl k₂ + ∑ m : Fin u,
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idxM m).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ :=
          hsum_ePlus fl
        rw [hsum_g, hT_sum, multipointSumTarget_def, multipointSumTarget_def, hfl_sum]
        dsimp only [dZ, gapShift]; ring
      -- Define `cSub : Fin (u + 1) → ℕ` and show `cSub ∈ Γ_λ(idxPlus)`
      have hcSub_pos_int : ∀ z : Fin (u + 1),
          0 < JPlus z * ((p ^ n : ℕ) : ℤ) -
            (i : ℤ) * lam * (poleMult nExp n₀ (idxPlus z).1 : ℤ) := fun z ↦ by
        have hlt := poleMult_lt_natCast_mul_ceil (p := p) (n := n) (L := L) (α := α)
          (idxPlus z).2 hlam hi
        have hle := mul_le_mul_of_nonneg_left (hJPlus_lo z) (Int.natCast_nonneg (p ^ n))
        linarith
      let cSub : Fin (u + 1) → ℕ := fun z ↦
        (JPlus z * ((p ^ n : ℕ) : ℤ) -
          (i : ℤ) * lam * (poleMult nExp n₀ (idxPlus z).1 : ℤ)).toNat
      have hcSub_cast : ∀ z : Fin (u + 1),
          (cSub z : ℤ) = JPlus z * ((p ^ n : ℕ) : ℤ) -
            (i : ℤ) * lam * (poleMult nExp n₀ (idxPlus z).1 : ℤ) := fun z ↦
        Int.toNat_of_nonneg (hcSub_pos_int z).le
      have hcSub_param : cSub ∈ multipointGammaParam (p := p) (n := n) (s := s) (r := r)
          (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idxPlus lam :=
        ⟨fun z ↦ Int.natCast_pos.mp (hcSub_cast z ▸ hcSub_pos_int z),
          i, hi, JPlus, hJPlus_lo, hJPlus_sum, hcSub_cast⟩
      have hdPlus : ∀ z : Fin (u + 1), placeDeg pPoly (idxPlus z).1 = 1 := fun z ↦ hd (ePlus z)
      have hcSub_gamma : cSub ∈ multipointGamma hF
          (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idxPlus) :=
        multipointGammaParam_subset_multipointGamma (p := p) (n := n) (by omega) idxPlus hdPlus
          hlam hcSub_param
      let cFull : Fin (t' + 1) → ℕ := tupleExtend ePlus cSub
      have hcFull_mem : cFull ∈ multipointWeierstrassSemigroup hF P :=
        multipointMinimalGeneratingSet_subset hF P
          ((mem_multipointMinimalGeneratingSet_iff).mpr
            ⟨u + 1, by omega, ePlus, cSub, hcSub_gamma, rfl⟩)
      -- Compare `cFull` against `a`
      have hcFull_r0 : cFull r₀ = a r₀ := by
        have hr0_mem : r₀ ∈ S_plus := (hmem_S r₀).mpr (Or.inr ⟨m₀, by
          change k₂.succAbove (eM m₀) = r₀; rw [hm₀, hr₀']⟩)
        obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin (u + 1), ePlus z₀ = r₀ := by
          rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hr0_mem
        rw [← hz₀, show cFull (ePlus z₀) = cSub z₀ from tupleExtend_apply_embedding _ _ _]
        refine Nat.cast_injective (R := ℤ) ?_
        rw [hcSub_cast z₀, hJPlus_m z₀ m₀ (hz₀.trans (by
          change r₀ = k₂.succAbove (eM m₀); rw [hm₀, hr₀']))]
        simp only [hm₀_ne_m₁, ↓reduceIte]
        have hidx0 : (idxPlus z₀).1 = (idxM m₀).1 := by
          change (idx (ePlus z₀)).1 = (idx (k₂.succAbove (eM m₀))).1; rw [hz₀, hm₀, hr₀']
        rw [hidx0, ← hv_eq m₀, hv_m0, hz₀]
      have hcFull_le : cFull ≤ a := fun q ↦ by
        by_cases hqS : q ∈ S_plus
        · obtain ⟨z, rfl⟩ : ∃ z : Fin (u + 1), ePlus z = q := by
            rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hqS
          rw [show cFull (ePlus z) = cSub z from tupleExtend_apply_embedding _ _ _]
          rcases hePlus_cases z with hz2 | ⟨m, hzm⟩
          · refine le_of_eq (Nat.cast_injective (R := ℤ) ?_)
            rw [hcSub_cast z, hJPlus_k2 z hz2, ha_eq (ePlus z)]
            have hidx2 : (idxPlus z).1 = (idx k₂).1 := congrArg (fun x ↦ (idx x).1) hz2
            change j k₂ * _ - _ * _ * (poleMult nExp n₀ (idxPlus z).1 : ℤ) =
              j (ePlus z) * _ - _ * _ * (poleMult nExp n₀ (idx (ePlus z)).1 : ℤ)
            rw [hz2, hidx2]
          · refine Int.ofNat_le.mp ?_
            rw [hcSub_cast z, hJPlus_m z m hzm.symm]
            have hidxm : (idxPlus z).1 = (idxM m).1 := congrArg (fun x ↦ (idx x).1) hzm.symm
            rw [hidxm]
            by_cases hm1 : m = m₁
            · subst m
              simp only [↓reduceIte]
              have hv_m1 : v m₁ = b k₁' := by
                rw [← hv_ext, ← hm₁, tupleExtend_apply_embedding]
              have hle_b1 : (b k₁' : ℤ) ≤ (a k₁ : ℤ) + (d : ℤ) * ((p ^ n : ℕ) : ℤ) := by
                have := (hble_w k₁').trans_eq hw_k1
                exact_mod_cast this
              have hq_eq : ePlus z = k₁ := by
                rw [← hzm]; change k₂.succAbove (eM m₁) = k₁; rw [hm₁, hk₁']
              rw [hq_eq]
              have hv1 := hv_eq m₁
              rw [hv_m1] at hv1
              rw [hd_cast] at hle_b1
              linarith
            · simp only [hm1, ↓reduceIte]
              rw [← hv_eq m]
              have hne1 : k₂.succAbove (eM m) ≠ k₁ := fun hEq ↦ hm1 (eM.injective
                (Fin.succAbove_right_injective (hEq.trans hk₁'.symm) |>.trans hm₁.symm))
              have hvm : v m ≤ a (ePlus z) := by
                have hb_eq_v : v m = b (eM m) := by
                  rw [← hv_ext, tupleExtend_apply_embedding]
                rw [hb_eq_v, ← hzm]
                exact (hble_w (eM m)).trans_eq (hw_ne (eM m) hne1)
              exact_mod_cast hvm
        · have hnot : ∀ z : Fin (u + 1), q ≠ ePlus z := fun z hEq ↦
            hqS (hEq ▸ Finset.orderEmbOfFin_mem S_plus hcard_S z)
          rw [show cFull q = 0 from tupleExtend_apply_of_forall_ne ePlus cSub hnot]
          exact Nat.zero_le _
      have hcFull_eq_a : cFull = a :=
        (isMinimalInFiber_iff.mp (ha_min_all r₀)).2 cFull hcFull_mem hcFull_r0 hcFull_le
      -- Every `q : Fin (t' + 1)` has `cFull q = a q > 0`, so `S_plus = Finset.univ` and `u = t'`
      have hS_univ : S_plus = Finset.univ := by
        ext q
        simp only [Finset.mem_univ, iff_true]
        by_contra hqnot
        have hnot : ∀ z : Fin (u + 1), q ≠ ePlus z := fun z hEq ↦
          hqnot (hEq ▸ Finset.orderEmbOfFin_mem S_plus hcard_S z)
        have h0 : cFull q = 0 := tupleExtend_apply_of_forall_ne ePlus cSub hnot
        have hpos := ha_pos q
        rw [← hcFull_eq_a, h0] at hpos
        omega
      have hu_eq : u = t' := by
        have := hcard_S
        rw [hS_univ, Finset.card_fin] at this
        omega
      subst hu_eq
      -- Since `ePlus : Fin (u + 1) ↪o Fin (u + 1)` is strictly monotone on `Fin (u + 1)`,
      -- `ePlus = id`
      have hePlus_ge : ∀ k (hk : k < u + 1), k ≤ (ePlus ⟨k, hk⟩).1 := fun k ↦ by
        induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ihk =>
          intro hk
          have hlt : ePlus ⟨k, by omega⟩ < ePlus ⟨k + 1, hk⟩ :=
            ePlus.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          have hprev := ihk (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hprev hlt)
      have hePlus_le : ∀ k (hk : k < u + 1), (ePlus ⟨u - k, by omega⟩).1 ≤ u - k := fun k ↦ by
        induction k with
        | zero => intro _; exact Nat.lt_succ_iff.mp (ePlus ⟨u - 0, by omega⟩).2
        | succ k ihk =>
          intro hk
          have hlt : ePlus ⟨u - (k + 1), by omega⟩ < ePlus ⟨u - k, by omega⟩ :=
            ePlus.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hprev := ihk (by omega)
          have hlt' : (ePlus ⟨u - (k + 1), by omega⟩).1 < (ePlus ⟨u - k, by omega⟩).1 := hlt
          omega
      have hePlus_id : ∀ q : Fin (u + 1), ePlus q = q := fun q ↦ by
        ext
        have hge : q.1 ≤ (ePlus q).1 := hePlus_ge q.1 q.2
        have hle := hePlus_le (u - q.1) (by omega)
        have hsub : u - (u - q.1) = q.1 := by omega
        have hle' : (ePlus q).1 ≤ q.1 := by
          have hqeq : (⟨u - (u - q.1), by omega⟩ : Fin (u + 1)) = q := Fin.ext hsub
          rw [hqeq, hsub] at hle
          exact hle
        omega
      have hidxPlus_eq : idxPlus = idx := by
        ext q; exact congrArg (fun x ↦ (idx x).1) (hePlus_id q)
      have hcSub_eq_a : cSub = a := by
        ext q
        rw [← hcFull_eq_a]
        have := tupleExtend_apply_embedding ePlus cSub q
        rw [hePlus_id q] at this
        exact this.symm
      rw [← hcSub_eq_a, ← hidxPlus_eq]
      exact hcSub_param

/-- **Main characterization of multipoint minimal generating sets**: for all `2 ≤ t`, distinct
totally ramified rational pole places `Q_{l_1}, …, Q_{l_t}` (`d_{l_k} = 1`), and
`Int.gcd (p : ℤ) lam = 1`, `Γ(Q_{l_1}, …, Q_{l_t}) = Γ_λ(Q_{l_1}, …, Q_{l_t})`. -/
theorem multipointGamma_eq_multipointGammaParam {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) =
      multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam :=
  Set.Subset.antisymm
    (multipointGamma_subset_multipointGammaParam (p := p) (n := n) ht idx hd hlam)
    (multipointGammaParam_subset_multipointGamma (p := p) (n := n) ht idx hd hlam)

/-- **Nonemptiness of `Γ(Q_{l_1}, …, Q_{l_t})`**: for every `2 ≤ t` and embedding
`idx : Fin t ↪ poleIndexSet s n₀` into rational pole places (`d_{l_k} = 1`),
`Γ(Q_{l_1}, …, Q_{l_t}).Nonempty`. -/
theorem multipointGamma_nonempty {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) :
    (multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
      (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx)).Nonempty := by
  classical
  have hn : 0 < n := heq.n_pos
  let n₀ := nZero s r pPoly qPoly nExp mExp
  have hlam1 : Int.gcd (p : ℤ) 1 = 1 := by simp
  rw [multipointGamma_eq_multipointGammaParam (p := p) (n := n) ht idx hd hlam1]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hN2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  have hN : 0 < p ^ n := by omega
  have h1_mem : 1 ∈ Finset.Icc 1 (p ^ n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  let r₀ : Fin t := ⟨0, by omega⟩
  let ceilK : Fin t → ℤ := fun q ↦
    ⌈((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉
  let j : Fin t → ℤ := fun q ↦
    if q = r₀ then
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx 1 1 -
        ∑ q' ∈ Finset.univ.erase r₀, ceilK q'
    else
      ceilK q
  have hsum_j : ∑ q : Fin t, j q =
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx 1 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    have hrest : ∑ q ∈ Finset.univ.erase r₀, j q = ∑ q ∈ Finset.univ.erase r₀, ceilK q :=
      Finset.sum_congr rfl fun q hq ↦ by simp [j, (Finset.mem_erase.mp hq).1]
    simp only [j, ↓reduceIte, hrest]; ring
  have hlo : ∀ q : Fin t, ceilK q ≤ j q := fun q ↦ by
    by_cases hq : q = r₀
    · subst hq
      simp only [j, ↓reduceIte]
      have hsum_ceil : ∑ q' : Fin t, ceilK q' =
          ceilK r₀ + ∑ q' ∈ Finset.univ.erase r₀, ceilK q' :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r₀)).symm
      have hceil1 : ⌈((((1 : ℕ) : ℤ) * (1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 1 := by
        simpa using FloorCeil.ceil_natCast_div_eq_one (N := p ^ n) (i := 1) (by omega) (by omega)
      have hcf_all : ∀ q' : Fin t,
          ceilK q' -
            ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q').1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ = 1 := fun q' ↦
        ceil_sub_floor_poleMult (p := p) (n := n) (L := L) (α := α) (idx q').2 hlam1 h1_mem
      have hsub_fl :
          (∑ q' : Fin t,
              ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q').1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋) - ∑ q' : Fin t, ceilK q' = -(t : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ q' : Fin t,
            ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q').1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ - ceilK q' = -1 := fun q' ↦ by linarith [hcf_all q']
        rw [Finset.sum_congr rfl fun q' _ ↦ this q', Finset.sum_const, Finset.card_fin]
        simp
      have hm_eq : (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) =
          ∑ k ∈ poleIndexSet s n₀, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ) := by
        rw [totalPoleOrder_def]; push_cast; rfl
      have hterm_ge1 : ∀ k ∈ poleIndexSet s n₀,
          (1 : ℤ) ≤ ((poleMult nExp n₀ k : ℤ) -
            ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋) * (placeDeg pPoly k : ℤ) := fun k hk ↦ by
        have hnk : 1 ≤ poleMult nExp n₀ k := poleMult_pos heq hk
        have hdk : 1 ≤ placeDeg pPoly k := placeDeg_pos heq hk
        have hfl_le := FloorCeil.natCast_mul_floor_intCast_div_le hN
          (((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ))
        have hfl_nn : 0 ≤ ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ := by
          exact Int.floor_nonneg.mpr (by positivity)
        have hdiff_ge1 : 1 ≤ (poleMult nExp n₀ k : ℤ) -
            ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ := by
          have hfl_le' : ((p ^ n : ℕ) : ℤ) *
              ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ ≤ (poleMult nExp n₀ k : ℤ) := by
            simpa only [Nat.cast_one, one_mul] using hfl_le
          have : (2 : ℤ) * ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ ≤ (poleMult nExp n₀ k : ℤ) := by
            have h2Z : (2 : ℤ) ≤ ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hN2
            nlinarith
          omega
        have hdkZ : (1 : ℤ) ≤ (placeDeg pPoly k : ℤ) := by exact_mod_cast hdk
        nlinarith
      have hsum_I : (t : ℤ) ≤
          ∑ k ∈ poleIndexSet s n₀,
            ((poleMult nExp n₀ k : ℤ) -
              ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋) * (placeDeg pPoly k : ℤ) := by
        have hcard_le : t ≤ (poleIndexSet s n₀).card := by
          have := Fintype.card_le_of_injective idx idx.injective
          simpa using this
        have h1 : ((poleIndexSet s n₀).card : ℤ) = ∑ _k ∈ poleIndexSet s n₀, (1 : ℤ) := by
          simp
        calc (t : ℤ) ≤ ((poleIndexSet s n₀).card : ℤ) := by exact_mod_cast hcard_le
          _ = ∑ _k ∈ poleIndexSet s n₀, (1 : ℤ) := h1
          _ ≤ _ := Finset.sum_le_sum hterm_ge1
      rw [multipointSumTarget_def, hceil1, mul_one, hm_eq]
      have hfactor :
          (∑ k ∈ poleIndexSet s n₀, (poleMult nExp n₀ k : ℤ) * (placeDeg pPoly k : ℤ)) -
            (∑ k ∈ poleIndexSet s n₀,
              ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) =
          ∑ k ∈ poleIndexSet s n₀,
            ((poleMult nExp n₀ k : ℤ) -
              ⌊((((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋) * (placeDeg pPoly k : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    · simp [j, hq]
  have hpos_int : ∀ q : Fin t,
      0 < j q * ((p ^ n : ℕ) : ℤ) -
        ((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q).1 : ℤ) := fun q ↦ by
    have hlt := poleMult_lt_natCast_mul_ceil (p := p) (n := n) (L := L) (α := α)
      (idx q).2 hlam1 h1_mem
    have hle := mul_le_mul_of_nonneg_left (hlo q) (Int.natCast_nonneg (p ^ n))
    dsimp only [ceilK] at hle
    linarith
  let a : Fin t → ℕ := fun q ↦
    (j q * ((p ^ n : ℕ) : ℤ) -
      ((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q).1 : ℤ)).toNat
  have ha_cast : ∀ q : Fin t,
      (a q : ℤ) = j q * ((p ^ n : ℕ) : ℤ) -
        ((1 : ℕ) : ℤ) * (1 : ℤ) * (poleMult nExp n₀ (idx q).1 : ℤ) := fun q ↦
    Int.toNat_of_nonneg (hpos_int q).le
  exact ⟨a, fun q ↦ Int.natCast_pos.mp (ha_cast q ▸ hpos_int q), 1, h1_mem, j, hlo, hsum_j, ha_cast⟩

/-- **Permutation-indexed characterization of `Γ(Q_{l(0)}, …, Q_{l(t-1)})`**: given an ordering
`l : Fin |I| ≃ poleIndexSet s n₀`, `2 ≤ t ≤ |I|`, `d_{l(k)} = 1` for `k < t`, and
`gcd(p, λ) = 1`, `Γ(Q_{l(0)}, …, Q_{l(t-1)}) = Γ_λ(Q_{l(0)}, …, Q_{l(t-1)})` and is nonempty. -/
theorem multipointGamma_eq_of_equiv {t : ℕ} (ht : 2 ≤ t)
    (ht_le : t ≤ (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card)
    (l : Fin (poleIndexSet s (nZero s r pPoly qPoly nExp mExp)).card ≃
      poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (l (Fin.castLE ht_le r₀)).1 = 1)
    {lam : ℤ} (hlam : Int.gcd (p : ℤ) lam = 1) :
    let idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp) :=
      (Fin.castLEEmb ht_le).trans l.toEmbedding
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) =
      multipointGammaParam (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam ∧
      (multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx)).Nonempty :=
  ⟨multipointGamma_eq_multipointGammaParam (p := p) (n := n) ht _ hd hlam,
    multipointGamma_nonempty (p := p) (n := n) ht _ hd⟩

end MainTheorem

end Papers.arxiv_2605_29311

end
