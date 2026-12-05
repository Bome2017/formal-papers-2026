module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huachao Zhang, Chang-An Zhao,
"Weierstrass semigroups at totally ramified places of degree one on linearized function fields",
arXiv:2605.29311, https://arxiv.org/abs/2605.29311. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2605_29311.MultipointWeierstrass

import Papers.arxiv_2605_29311.FloorCeil

/-!
# Specializations of Multipoint Minimal Generating Sets

This module derives the two main specializations of Theorem 4.1 in Section 4 of
`arXiv:2605.29311`: the $\lambda = -1$ specialization (Corollary 4.2, `\label{Gamma_simply}`)
together with its explicit $y^i$ witness pole divisor, and the congruent-multiplicity
specialization (Corollary 4.3, `\label{Gamma_some_equal}`) together with its repaired shifted
witness exponents $-(j_k + i b_k)$ for $1 \le k \le u$.

## Main declarations

- `Papers.«arxiv-2605.29311».multipointGamma_eq_neg_one`,
  `Papers.«arxiv-2605.29311».poles_multipointWitness_neg_one`:
  Corollary 4.2 (`\label{Gamma_simply}`), $\lambda = -1$ specialization and explicit $y^i$ witness.
- `Papers.«arxiv-2605.29311».multipointGamma_eq_some_equal`,
  `Papers.«arxiv-2605.29311».poles_multipointWitness_some_equal`:
  Corollary 4.3 (`\label{Gamma_some_equal}`), congruent-multiplicity form and repaired witness
  exponents `-(j_k + i b_k)` for $1 \le k \le u$.

## Source correspondence

From `main_4_.tex` (`arXiv:2605.29311`):
- `\label{Gamma_simply}` (`main_4_.tex:549–560`):
  `multipointGamma_eq_neg_one`, `poles_multipointWitness_neg_one`.
- `\label{Gamma_some_equal}` (`main_4_.tex:563–580`):
  `multipointGamma_eq_some_equal`, `poles_multipointWitness_some_equal`.

## Formalization notes

- In `\label{Gamma_some_equal}` (`main_4_.tex:573–579`), the change of variables
  $j_k = j'_k - i b_k$ ($1 \le k \le u$, where $\lambda n_{l_k} = -1 + b_k p^n$) shifts the
  exponents of $p_{l_k}(x)$ in the witnessing function to $-(j_k + i b_k)$; the unshifted exponent
  $-j_k$ in `main_4_.tex:577` does not generally realize the claimed pole divisor when $b_k \neq 0$.
  `poles_multipointWitness_some_equal` proves the repaired shifted formula; see
  `README.md#formalization-notes` and `ConcreteCurves.lean` (`Cor43Counterexample`).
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

/-! ### 1. Specialization `λ = -1` (`\label{Gamma_simply}`) -/

section NegOneSpecialization

/-- **Specialization of `Γ` at `λ = -1`**: for `2 ≤ t` and rational pole places `Q_{l_k}`,
`Γ(Q_{l_1}, …, Q_{l_t}) = {(j_1 p^n + i n_{l_1}, …, j_t p^n + i n_{l_t}) ∈ ℕ^t | 1 ≤ i ≤ p^n - 1,
j_k ≥ ⌈-i n_{l_k} / p^n⌉, ∑ j_k = ∑_{k ∈ I} ⌈i n_k / p^n⌉ d_k - ∑_{k=1}^t ⌈i n_{l_k} / p^n⌉}`. -/
theorem multipointGamma_eq_neg_one {t : ℕ} (ht : 2 ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) =
      {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℤ,
          (∀ r₀ : Fin t,
            ⌈((-(i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ∧
          (∑ r₀ : Fin t, j r₀ =
            (∑ k ∈ poleIndexSet s n₀,
              ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
                (placeDeg pPoly k : ℤ)) -
            ∑ r₀ : Fin t,
              ⌈(((i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) ∧
          ∀ r₀ : Fin t,
            (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) +
              (i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ)} := by
  intro n₀
  have hlam : Int.gcd (p : ℤ) (-1) = 1 := by simp
  rw [multipointGamma_eq_multipointGammaParam (p := p) (n := n) ht idx hd hlam,
    multipointGammaParam_def]
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  ext a
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hi_b := Finset.mem_Icc.mp hi
  have hceil_neg : ⌈(((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
    have hq : (((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ) =
        -((i : ℚ) / ((p ^ n : ℕ) : ℚ)) := by push_cast; ring
    rw [hq, FloorCeil.ceil_neg_rat, FloorCeil.floor_natCast_div_eq_zero (by omega : i < p ^ n),
      neg_zero]
  have hfl_neg : ∀ k : ℕ,
      ⌊(((i : ℤ) * (-1 : ℤ) *
          (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌋ =
        -⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ := fun k ↦ by
    have hq : (((i : ℤ) * (-1 : ℤ) *
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ) =
        -((((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hq, FloorCeil.floor_neg_rat]
  have hsum_eq : multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly)
      (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx (-1) i =
      (∑ k ∈ poleIndexSet s n₀,
        ⌈(((i : ℤ) * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ *
          (placeDeg pPoly k : ℤ)) -
      ∑ r₀ : Fin t,
        ⌈(((i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
    rw [multipointSumTarget_def, hceil_neg, mul_zero, zero_sub]
    simp_rw [hfl_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg]
    rfl
  refine exists_congr fun j ↦ ?_
  have hlo_iff : (∀ r₀ : Fin t,
      ⌈(((i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ↔
      (∀ r₀ : Fin t,
        ⌈((-(i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) := by
    refine forall_congr' fun r₀ ↦ ?_
    have : (((i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) =
        ((-(i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [this]
  have ha_iff : (∀ r₀ : Fin t,
      (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) -
        (i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ)) ↔
      (∀ r₀ : Fin t,
        (a r₀ : ℤ) = j r₀ * ((p ^ n : ℕ) : ℤ) +
          (i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ)) :=
    forall_congr' fun r₀ ↦ by constructor <;> intro h <;> linarith
  rw [hlo_iff, hsum_eq, ha_iff]

/-- **Explicit `y^i` witness pole divisor at `λ = -1`**:
`((∏_{r₀} p_{l_{r₀}}(x)^(-j_{r₀})) * (∏_{k ∈ I \ im(l)} p_k(x)^⌈i n_k / p^n⌉) * y^i)_∞ =
∑_{r₀} (j_{r₀} p^n + i n_{l_{r₀}}) Q_{l_{r₀}}`. -/
theorem poles_multipointWitness_neg_one {t : ℕ}
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) (j : Fin t → ℤ)
    (hlo : ∀ r₀ : Fin t,
      ⌈((-(i : ℤ) *
          (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀)
    (hsum : ∑ r₀ : Fin t, j r₀ =
      (∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
        ⌈(((i : ℤ) *
            (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ * (placeDeg pPoly k : ℤ)) -
      ∑ r₀ : Fin t,
        ⌈(((i : ℤ) *
            (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    let w : (FunctionField K L s r α pPoly qPoly nExp mExp)ˣ :=
      (∏ r₀ : Fin t,
        (pPolyUnit (p := p) (n := n) (idx r₀).1 (idx r₀).2) ^ (-j r₀)) *
      (∏ k ∈ ((poleIndexSet s n₀).attach.filter fun k ↦ ∀ r₀ : Fin t, idx r₀ ≠ k),
        (pPolyUnit (p := p) (n := n) k.1 k.2) ^
          ⌈(((i : ℤ) * (poleMult nExp n₀ k.1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉) *
      (genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
        (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0) ^ (i : ℤ)
    Divisor.poles (isFunctionField (p := p) (n := n) (L := L) (α := α)) w =
      ∑ r₀ : Fin t,
        (j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) := by
  intro n₀ w
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hi_b := Finset.mem_Icc.mp hi
  have hceil_neg : ⌈(((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
    have hq : (((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ) =
        -((i : ℚ) / ((p ^ n : ℕ) : ℚ)) := by push_cast; ring
    rw [hq, FloorCeil.ceil_neg_rat, FloorCeil.floor_natCast_div_eq_zero (by omega : i < p ^ n),
      neg_zero]
  have hfl_neg : ∀ k : ℕ,
      ⌊(((i : ℤ) * (-1 : ℤ) *
          (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌋ =
        -⌈(((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)⌉ := fun k ↦ by
    have hq : (((i : ℤ) * (-1 : ℤ) *
        (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ) =
        -((((i : ℤ) * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
          ((p ^ n : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hq, FloorCeil.floor_neg_rat]
  have hw_eq : w = multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
      (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx (-1) i j := by
    rw [multipointWitness_def, multipointBaseZ_def]
    dsimp only [w]
    have hbase :
        (genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0) ^ (i : ℤ) =
        (genYSubUnit (p := p) (n := n) (L := L) (s := s) (r := r) (α := α) (pPoly := pPoly)
          (qPoly := qPoly) (nExp := nExp) (mExp := mExp) 0) ^ (-(i : ℤ) * (-1 : ℤ)) *
          (∏ k ∈ (zeroIndexSet r n₀).attach,
            (qPolyUnit (p := p) (n := n) k.1 k.2) ^
              ((zeroMult mExp n₀ k.1 : ℤ) *
                ⌈(((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉)) *
          (∏ β ∈ @Finset.erase _ (Classical.decEq _) Finset.univ 0,
            genYSubUnit (p := p) (n := n) 0 / genYSubUnit (p := p) (n := n) β) ^
              ⌈(((i : ℤ) * (-1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ := by
      rw [hceil_neg]
      simp [mul_neg]
    rw [← hbase]
    congr 2
    exact Finset.prod_congr rfl fun k _ ↦ by rw [hfl_neg k.1, neg_neg]
  have hlo' : ∀ r₀ : Fin t,
      ⌈(((i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀ := fun r₀ ↦ by
    have : (((i : ℤ) * (-1 : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) =
        ((-(i : ℤ) * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [this]; exact hlo r₀
  have hsum' : ∑ r₀ : Fin t, j r₀ =
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx (-1) i := by
    rw [hsum, multipointSumTarget_def, hceil_neg, mul_zero, zero_sub]
    simp_rw [hfl_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, sub_eq_add_neg]
  rw [hw_eq, poles_multipointWitness (p := p) (n := n) idx hd (-1) i j hlo' hsum']
  exact Finset.sum_congr rfl fun r₀ _ ↦ by congr 1; ring

end NegOneSpecialization

/-! ### 2. Congruent-Multiplicity Specialization (`\label{Gamma_some_equal}`) -/

section SomeEqualSpecialization

/-- **Congruent-multiplicity specialization of `Γ`**: if `2 ≤ t`, `u ≤ t`, `d_{l_k} = 1` for all
`k`, `n_{l_k} ≡ n_{l_0} [MOD p^n]` for all `k < u`, and `λ` satisfies
`p^n ∣ λ * (-n_{l_0}) - 1`, then `Γ(Q_{l_0}, …, Q_{l_{t-1}})` equals the shifted family with
coordinates `j_k p^n + i` (`j_k ≥ 0`) for `k < u` and `j_k p^n - i λ n_{l_k}`
(`j_k ≥ ⌈i λ n_{l_k} / p^n⌉`) for `u ≤ k < t`. -/
theorem multipointGamma_eq_some_equal {t u : ℕ} (ht : 2 ≤ t) (hut : u ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1)
    (hcong : ∀ r₀ : Fin t, r₀.1 < u →
      poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 ≡
        poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx ⟨0, by omega⟩).1 [MOD p ^ n])
    {lam : ℤ}
    (hinv : ((p ^ n : ℕ) : ℤ) ∣
      lam * (-(poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx ⟨0, by omega⟩).1 : ℤ)) - 1) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    multipointGamma (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (ramifiedPlaceTuple (p := p) (n := n) (L := L) (α := α) idx) =
      {a | (∀ r₀ : Fin t, 0 < a r₀) ∧
        ∃ i ∈ Finset.Icc 1 (p ^ n - 1), ∃ j : Fin t → ℤ,
          (∀ r₀ : Fin t,
            if r₀.1 < u then 0 ≤ j r₀
            else ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀) ∧
          (∑ r₀ : Fin t, j r₀ =
            (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
                ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
              (∑ k ∈ poleIndexSet s n₀,
                ⌊(((i : ℤ) * lam * (poleMult nExp n₀ k : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ *
                  (placeDeg pPoly k : ℤ)) - (u : ℤ) +
              ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1),
                ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
                  ((p ^ n : ℕ) : ℚ)⌋) ∧
          ∀ r₀ : Fin t,
            (a r₀ : ℤ) = if r₀.1 < u then j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ)
              else j r₀ * ((p ^ n : ℕ) : ℤ) -
                (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)} := by
  intro n₀
  have hn_pos := heq.n_pos
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hlam : Int.gcd (p : ℤ) lam = 1 := by
    have hp_dvd_pn : (p : ℤ) ∣ ((p ^ n : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hn_pos))
    obtain ⟨c, hc⟩ := hp_dvd_pn.trans hinv
    have hnot : ¬ (p : ℤ) ∣ lam := fun ⟨d, hd'⟩ ↦ by
      have : (p : ℤ) ∣ 1 := ⟨-(d * (poleMult nExp n₀ (idx ⟨0, by omega⟩).1 : ℤ)) - c, by
        rw [hd'] at hc; linarith⟩
      have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp this
      exact (Fact.out : p.Prime).not_dvd_one hp1
    have hcop : Nat.Coprime p lam.natAbs :=
      (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦
        hnot (Int.natCast_dvd.mpr hdvd)
    rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact hcop
  -- For each `r₀.1 < u`, obtain `b r₀ : ℤ` with `lam * n_{l_{r₀}} = -1 + b r₀ * p^n`
  have hb_ex : ∀ r₀ : Fin t, r₀.1 < u → ∃ b : ℤ,
      lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) = -1 + b * ((p ^ n : ℕ) : ℤ) := fun r₀ hr₀ ↦ by
    have hmod := Int.natCast_modEq_iff.mpr (hcong r₀ hr₀)
    obtain ⟨q1, hq1⟩ := Int.modEq_iff_dvd.mp hmod
    obtain ⟨q0, hq0⟩ := hinv
    refine ⟨-(q0 + lam * q1), ?_⟩
    linear_combination -hq0 - lam * hq1
  let b : Fin t → ℤ := fun r₀ ↦
    if h : r₀.1 < u then (hb_ex r₀ h).choose else 0
  have hb_spec : ∀ r₀ : Fin t, r₀.1 < u →
      lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) = -1 + b r₀ * ((p ^ n : ℕ) : ℤ) := fun r₀ hr₀ ↦ by
    simp only [b, dite_eq_left hr₀]; exact (hb_ex r₀ hr₀).choose_spec
  have hceil_b : ∀ {i : ℕ}, i ∈ Finset.Icc 1 (p ^ n - 1) → ∀ r₀ : Fin t, r₀.1 < u →
      ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        (i : ℤ) * b r₀ := fun {i} hi r₀ hr₀ ↦ by
    have hi_b := Finset.mem_Icc.mp hi
    have hrew : (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) =
        -(i : ℤ) + ((i : ℤ) * b r₀) * ((p ^ n : ℕ) : ℤ) := by
      have := hb_spec r₀ hr₀; linear_combination (i : ℤ) * this
    rw [hrew, FloorCeil.ceil_add_mul_natCast_div hN]
    have h0 : ⌈((-(i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
      simpa using FloorCeil.ceil_neg_natCast_div_eq_zero (by omega : i < p ^ n)
    rw [h0, zero_add]
  have hfloor_b : ∀ {i : ℕ}, i ∈ Finset.Icc 1 (p ^ n - 1) → ∀ r₀ : Fin t, r₀.1 < u →
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
        (i : ℤ) * b r₀ - 1 := fun {i} hi r₀ hr₀ ↦ by
    have hi_b := Finset.mem_Icc.mp hi
    have hrew : (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) =
        -(i : ℤ) + ((i : ℤ) * b r₀) * ((p ^ n : ℕ) : ℤ) := by
      have := hb_spec r₀ hr₀; linear_combination (i : ℤ) * this
    rw [hrew, FloorCeil.floor_add_mul_natCast_div hN]
    have hneg1 : ⌊((-(i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = -1 := by
      simpa using FloorCeil.floor_neg_natCast_div_eq_neg_one hi_b.1 (by omega : i ≤ p ^ n)
    rw [hneg1]; ring
  have hcard_lt : (Finset.univ.filter (fun q : Fin t ↦ q.1 < u)).card = u := by
    have himg : Finset.univ.filter (fun q : Fin t ↦ q.1 < u) =
        Finset.univ.image (Fin.castLE hut) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hq ↦ ⟨⟨q.1, hq⟩, by ext; rfl⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]; exact x.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hut), Finset.card_fin]
  rw [multipointGamma_eq_multipointGammaParam (p := p) (n := n) ht idx hd hlam,
    multipointGammaParam_def]
  ext a
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have hsplit_sum : ∀ f : Fin t → ℤ,
      ∑ r₀ : Fin t, f r₀ =
        (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), f r₀) +
        (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), f r₀) := fun f ↦ by
    have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun q : Fin t ↦ q.1 < u) f
    simpa only [not_lt] using this.symm
  constructor
  · rintro ⟨j', hlo', hsum', ha'⟩
    let j : Fin t → ℤ := fun r₀ ↦ if r₀.1 < u then j' r₀ - (i : ℤ) * b r₀ else j' r₀
    refine ⟨j, fun r₀ ↦ ?_, ?_, fun r₀ ↦ ?_⟩
    · dsimp only [j]; split_ifs with hr₀
      · linarith [hlo' r₀, hceil_b hi r₀ hr₀]
      · exact hlo' r₀
    · rw [hsplit_sum j]
      have h1 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j r₀ =
          (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j' r₀) -
            ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀ := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r₀ hr₀ ↦ by simp [j, (Finset.mem_filter.mp hr₀).2]
      have h2 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j r₀ =
          ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j' r₀ :=
        Finset.sum_congr rfl fun r₀ hr₀ ↦ by
          have hge := (Finset.mem_filter.mp hr₀).2
          simp [j, Nat.not_lt.mpr hge]
      have hfl_lt :
          ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u),
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ =
            (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀) - (u : ℤ) := by
        rw [Finset.sum_congr rfl fun r₀ hr₀ ↦ hfloor_b hi r₀ (Finset.mem_filter.mp hr₀).2,
          Finset.sum_sub_distrib, Finset.sum_const, hcard_lt]; simp
      have hsum_j' := hsplit_sum j'
      have hsum_fl := hsplit_sum fun r₀ ↦
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋
      rw [multipointSumTarget_def] at hsum'
      linarith
    · dsimp only [j]; split_ifs with hr₀
      · rw [ha' r₀]
        have := hb_spec r₀ hr₀; linear_combination -(i : ℤ) * this
      · exact ha' r₀
  · rintro ⟨j, hlo, hsum, ha⟩
    let j' : Fin t → ℤ := fun r₀ ↦ if r₀.1 < u then j r₀ + (i : ℤ) * b r₀ else j r₀
    refine ⟨j', fun r₀ ↦ ?_, ?_, fun r₀ ↦ ?_⟩
    · dsimp only [j']; split_ifs with hr₀
      · have h0 := hlo r₀; simp only [hr₀, ↓reduceIte] at h0
        linarith [hceil_b hi r₀ hr₀]
      · have h0 := hlo r₀; simp only [hr₀, ↓reduceIte] at h0; exact h0
    · rw [hsplit_sum j', multipointSumTarget_def]
      have h1 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j' r₀ =
          (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j r₀) +
            ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r₀ hr₀ ↦ by simp [j', (Finset.mem_filter.mp hr₀).2]
      have h2 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j' r₀ =
          ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j r₀ :=
        Finset.sum_congr rfl fun r₀ hr₀ ↦ by
          have hge := (Finset.mem_filter.mp hr₀).2
          simp [j', Nat.not_lt.mpr hge]
      have hfl_lt :
          ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u),
              ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
                ((p ^ n : ℕ) : ℚ)⌋ =
            (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀) - (u : ℤ) := by
        rw [Finset.sum_congr rfl fun r₀ hr₀ ↦ hfloor_b hi r₀ (Finset.mem_filter.mp hr₀).2,
          Finset.sum_sub_distrib, Finset.sum_const, hcard_lt]; simp
      have hsum_j := hsplit_sum j
      have hsum_fl := hsplit_sum fun r₀ ↦
        ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋
      linarith
    · dsimp only [j']; split_ifs with hr₀
      · have h0 := ha r₀; simp only [hr₀, ↓reduceIte] at h0
        rw [h0]
        have := hb_spec r₀ hr₀; linear_combination (i : ℤ) * this
      · have h0 := ha r₀; simp only [hr₀, ↓reduceIte] at h0; exact h0

/-- **Shifted witness pole divisor for congruent multiplicities**: under
`lam * n_{l_k} = -1 + b_k p^n` for `k < u`, the pole divisor
`∑_{k < u} (j_k p^n + i) Q_{l_k} + ∑_{u ≤ k < t} (j_k p^n - i λ n_{l_k}) Q_{l_k}` is realized by
`multipointWitness idx lam i j'` with shifted exponents `j'_k = j_k + i b_k` for `k < u` and
`j'_k = j_k` for `u ≤ k < t`. -/
theorem poles_multipointWitness_some_equal {t u : ℕ} (hut : u ≤ t)
    (idx : Fin t ↪ poleIndexSet s (nZero s r pPoly qPoly nExp mExp))
    (hd : ∀ r₀ : Fin t, placeDeg pPoly (idx r₀).1 = 1) {lam : ℤ} {b : Fin t → ℤ}
    (hb : ∀ r₀ : Fin t, r₀.1 < u →
      lam * (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) =
        -1 + b r₀ * ((p ^ n : ℕ) : ℤ))
    {i : ℕ} (hi : i ∈ Finset.Icc 1 (p ^ n - 1)) (j : Fin t → ℤ)
    (hlo : ∀ r₀ : Fin t,
      if r₀.1 < u then 0 ≤ j r₀
      else ⌈(((i : ℤ) * lam *
          (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j r₀)
    (hsum : ∑ r₀ : Fin t, j r₀ =
      (totalPoleOrder s r pPoly qPoly nExp mExp : ℤ) *
          ⌈(((i : ℤ) * lam : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ -
        (∑ k ∈ poleIndexSet s (nZero s r pPoly qPoly nExp mExp),
          ⌊(((i : ℤ) * lam *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) k : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋ * (placeDeg pPoly k : ℤ)) - (u : ℤ) +
        ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1),
          ⌊(((i : ℤ) * lam *
              (poleMult nExp (nZero s r pPoly qPoly nExp mExp) (idx r₀).1 : ℤ) : ℤ) : ℚ) /
            ((p ^ n : ℕ) : ℚ)⌋) :
    let n₀ := nZero s r pPoly qPoly nExp mExp
    let j' : Fin t → ℤ := fun r₀ ↦ if r₀.1 < u then j r₀ + (i : ℤ) * b r₀ else j r₀
    Divisor.poles (isFunctionField (p := p) (n := n) (L := L) (α := α))
        (multipointWitness (K := K) (p := p) (n := n) (L := L) (s := s) (r := r) (α := α)
          (pPoly := pPoly) (qPoly := qPoly) (nExp := nExp) (mExp := mExp) idx lam i j') =
      ∑ r₀ : Fin t,
        (if r₀.1 < u then j r₀ * ((p ^ n : ℕ) : ℤ) + (i : ℤ)
         else j r₀ * ((p ^ n : ℕ) : ℤ) -
           (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ)) •
          WeilDivisor.ofPoint (ramifiedPlace (p := p) (n := n) (idx r₀).1 (idx r₀).2) := by
  intro n₀ j'
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hi_b := Finset.mem_Icc.mp hi
  have hceil_b : ∀ r₀ : Fin t, r₀.1 < u →
      ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ =
        (i : ℤ) * b r₀ := fun r₀ hr₀ ↦ by
    have hrew : (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) =
        -(i : ℤ) + ((i : ℤ) * b r₀) * ((p ^ n : ℕ) : ℤ) := by
      have := hb r₀ hr₀; linear_combination (i : ℤ) * this
    rw [hrew, FloorCeil.ceil_add_mul_natCast_div hN]
    have h0 : ⌈((-(i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌉ = 0 := by
      simpa using FloorCeil.ceil_neg_natCast_div_eq_zero (by omega : i < p ^ n)
    rw [h0, zero_add]
  have hfloor_b : ∀ r₀ : Fin t, r₀.1 < u →
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ =
        (i : ℤ) * b r₀ - 1 := fun r₀ hr₀ ↦ by
    have hrew : (i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) =
        -(i : ℤ) + ((i : ℤ) * b r₀) * ((p ^ n : ℕ) : ℤ) := by
      have := hb r₀ hr₀; linear_combination (i : ℤ) * this
    rw [hrew, FloorCeil.floor_add_mul_natCast_div hN]
    have hneg1 : ⌊((-(i : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋ = -1 := by
      simpa using FloorCeil.floor_neg_natCast_div_eq_neg_one hi_b.1 (by omega : i ≤ p ^ n)
    rw [hneg1]; ring
  have hcard_lt : (Finset.univ.filter (fun q : Fin t ↦ q.1 < u)).card = u := by
    have himg : Finset.univ.filter (fun q : Fin t ↦ q.1 < u) =
        Finset.univ.image (Fin.castLE hut) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun hq ↦ ⟨⟨q.1, hq⟩, by ext; rfl⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]; exact x.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hut), Finset.card_fin]
  have hsplit_sum : ∀ f : Fin t → ℤ,
      ∑ r₀ : Fin t, f r₀ =
        (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), f r₀) +
        (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), f r₀) := fun f ↦ by
    have := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin t)))
      (p := fun q : Fin t ↦ q.1 < u) f
    simpa only [not_lt] using this.symm
  have hlo' : ∀ r₀ : Fin t,
      ⌈(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
        ((p ^ n : ℕ) : ℚ)⌉ ≤ j' r₀ := fun r₀ ↦ by
    dsimp only [j']; split_ifs with hr₀
    · have h0 := hlo r₀; simp only [hr₀, ↓reduceIte] at h0
      linarith [hceil_b r₀ hr₀]
    · have h0 := hlo r₀; simp only [hr₀, ↓reduceIte] at h0; exact h0
  have hsum' : ∑ r₀ : Fin t, j' r₀ =
      multipointSumTarget (p := p) (n := n) (s := s) (r := r) (pPoly := pPoly) (qPoly := qPoly)
        (nExp := nExp) (mExp := mExp) idx lam i := by
    rw [hsplit_sum j', multipointSumTarget_def]
    have h1 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j' r₀ =
        (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), j r₀) +
          ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r₀ hr₀ ↦ by simp [j', (Finset.mem_filter.mp hr₀).2]
    have h2 : ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j' r₀ =
        ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ u ≤ q.1), j r₀ :=
      Finset.sum_congr rfl fun r₀ hr₀ ↦ by
        have hge := (Finset.mem_filter.mp hr₀).2
        simp [j', Nat.not_lt.mpr hge]
    have hfl_lt :
        ∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u),
            ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) /
              ((p ^ n : ℕ) : ℚ)⌋ =
          (∑ r₀ ∈ Finset.univ.filter (fun q : Fin t ↦ q.1 < u), (i : ℤ) * b r₀) - (u : ℤ) := by
      rw [Finset.sum_congr rfl fun r₀ hr₀ ↦ hfloor_b r₀ (Finset.mem_filter.mp hr₀).2,
        Finset.sum_sub_distrib, Finset.sum_const, hcard_lt]; simp
    have hsum_j := hsplit_sum j
    have hsum_fl := hsplit_sum fun r₀ ↦
      ⌊(((i : ℤ) * lam * (poleMult nExp n₀ (idx r₀).1 : ℤ) : ℤ) : ℚ) / ((p ^ n : ℕ) : ℚ)⌋
    linarith
  rw [poles_multipointWitness (p := p) (n := n) idx hd lam i j' hlo' hsum']
  refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  dsimp only [j']; split_ifs with hr₀
  · congr 1
    have := hb r₀ hr₀; linear_combination -(i : ℤ) * this
  · rfl

end SomeEqualSpecialization

end Papers.arxiv_2605_29311

end
