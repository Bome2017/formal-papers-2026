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

public import Papers.arxiv_2606_14399.Example10_1
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Unqualified Conjecture 1 Refutation, Concrete Drinfeld Builders, and Main-Theorem Non-Vacuity

This module formalizes:
1. Refutation of the unqualified Conjecture 1 statement (`DDC.tex:312-324`):
   `not_conjectureOneRaw`, using the rank-`1` triangular Carlitz module where
   $\mathrm{Ext}^1_{0,\tau}(\Phi, C) = 0$.
2. Concrete Drinfeld module and `RatFunc (ZMod p)` helper lemmas (`mkSimpleDrinfeld`,
   `inDerIn_eq_zero_of_natDegree_lt`, `inner_eq_iff_of_rank_ne`, and rational-function
   nonvanishing tools).
3. Joint non-vacuity witness instantiating `main_theorem` on explicit non-monic, non-reduced
   triangular $t$-modules over `RatFunc (ZMod 2)` (`main_theorem_nonvacuous_witness`).

## Main declarations

* `Papers.arxiv_2606_14399.mkSimpleDrinfeld`
* `Papers.arxiv_2606_14399.not_conjectureOneRaw`
* `Papers.arxiv_2606_14399.main_theorem_nonvacuous_witness`

## Source correspondence

* `DDC.tex:312-324`: `not_conjectureOneRaw`.
* `DDC.tex:1023-1026`: `main_theorem_nonvacuous_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14399

open Matrix DrinfeldModular TauCeti.OreExtension

universe u v w

/-! ### 1. Skew-Polynomial, Rank, and Rational-Function Helpers -/

section ConcreteHelpers

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma fsp_ext_cw {R : Type w} [CommRing R] [Algebra F R] {p q : FrobeniusSkewPoly F R}
    (h : ∀ n, p.coeff n = q.coeff n) : p = q := TauCeti.OreExtension.ext h

private lemma C_sub_cw {L : Type w} [Field L] [Algebra F L] (a b : L) :
    (C (a - b) : FrobeniusSkewPoly F L) = C a - C b := map_sub _ a b

theorem frobPow_frobPow_of_add_cw {L : Type w} [Field L] [Algebra F L] {m n p : ℕ}
    (h : m + n = p) (x : L) : frobPow F L m (frobPow F L n x) = frobPow F L p x := by
  rw [← h, ← frobPow_add]

theorem coeff_C_mul_X_pow_cw {L : Type w} [Field L] [Algebra F L] (a : L) (k n : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then a else 0 := by
  rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp only [eq_comm]

theorem coeff_X_pow_nat_cw {L : Type w} [Field L] [Algebra F L] (k n : ℕ) :
    ((X : FrobeniusSkewPoly F L) ^ k).coeff n = if n = k then 1 else 0 := by
  simpa [C_one] using coeff_C_mul_X_pow_cw (F := F) (1 : L) k n

theorem natDegree_C_mul_X_pow_le_cw {L : Type w} [Field L] [Algebra F L] (a : L) (k : ℕ) :
    (C a * (X : FrobeniusSkewPoly F L) ^ k).natDegree ≤ k := by
  rw [C_mul_X_pow_eq_monomial]; exact natDegree_monomial_le k a

theorem natDegree_X_pow_cw (k : ℕ) : ((X : FrobeniusSkewPoly F K) ^ k).natDegree = k :=
  natDegree_X_pow k

theorem natDegree_X_cw : (X : FrobeniusSkewPoly F K).natDegree = 1 :=
  natDegree_X

theorem natDegree_C_cw (a : K) : (C a : FrobeniusSkewPoly F K).natDegree = 0 :=
  natDegree_C a

theorem coeff_rank_of_isMonic_cw {θ : K} {ψ : DrinfeldModule F K θ} (hψ : ψ.IsMonic) :
    ψ.atT.coeff ψ.rank = 1 := by
  rw [DrinfeldModule.rank_def, ← leadingCoeff_def, (DrinfeldModule.isMonic_iff ψ).mp hψ]

private lemma natDegree_add_eq_right_of_lt {p q : FrobeniusSkewPoly F K}
    (hpq : p.natDegree < q.natDegree) : (p + q).natDegree = q.natDegree := by
  refine le_antisymm ((natDegree_add_le _ _).trans (max_le hpq.le le_rfl)) ?_
  by_contra hlt
  have h0 : (p + q).coeff q.natDegree = 0 := coeff_eq_zero_of_natDegree_lt (not_le.mp hlt)
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hpq, zero_add, ← leadingCoeff_def] at h0
  have hq0 : q = 0 := leadingCoeff_eq_zero.mp h0
  simp [hq0] at hpq

theorem inDerIn_eq_zero_of_natDegree_lt {θ : K} {ψ₁ ψ₂ : DrinfeldModule F K θ}
    (hr : ψ₂.rank < ψ₁.rank) {δ : FrobeniusSkewPoly F K}
    (h : InDerIn ψ₁ ψ₂ δ) (hdeg : δ.natDegree < ψ₁.rank) : δ = 0 := by
  rcases (inDerIn_iff ψ₁ ψ₂ δ).mp h with ⟨u, rfl⟩
  by_cases hu : u = 0
  · simp [hu]
  · exfalso
    have hit_ne (σ : K →+* K) (n : ℕ) {x : K} (hx : x ≠ 0) : (σ : K → K)^[n] x ≠ 0 := by
      induction n with
      | zero => exact hx
      | succ k ih => simpa [Function.iterate_succ_apply'] using
          (map_ne_zero_iff σ σ.injective).mpr ih
    have hne1 : (ψ₁.atT * u).coeff (ψ₁.atT.natDegree + u.natDegree) ≠ 0 := by
      rw [coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_eq_zero.not.mpr (DrinfeldModule.atT_ne_zero ψ₁))
        (hit_ne (FiniteField.frobeniusAlgHom F K).toRingHom _ (leadingCoeff_eq_zero.not.mpr hu))
    have h2lt : (u * ψ₂.atT).natDegree < ψ₁.atT.natDegree + u.natDegree := by
      have hle := natDegree_mul_le u ψ₂.atT
      rw [← DrinfeldModule.rank_def] at hle
      rw [← DrinfeldModule.rank_def]
      omega
    have hlt : (u * ψ₂.atT - ψ₁.atT * u).natDegree < ψ₁.atT.natDegree + u.natDegree := by
      rw [← DrinfeldModule.rank_def]
      exact hdeg.trans_le (Nat.le_add_right _ _)
    have hz : (u * ψ₂.atT - ψ₁.atT * u).coeff (ψ₁.atT.natDegree + u.natDegree) = 0 :=
      coeff_eq_zero_of_natDegree_lt hlt
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt h2lt, zero_sub, neg_eq_zero] at hz
    exact hne1 hz

theorem inner_eq_iff_of_rank_ne {θ : K} (ψ₁ ψ₂ : DrinfeldModule F K θ)
    (hr : ψ₂.rank < ψ₁.rank) {u₁ u₂ : FrobeniusSkewPoly F K}
    (h : u₁ * ψ₂.atT - ψ₁.atT * u₁ = u₂ * ψ₂.atT - ψ₁.atT * u₂) : u₁ = u₂ := by
  rw [← sub_eq_zero]
  by_contra hne
  have hzero : (u₁ - u₂) * ψ₂.atT - ψ₁.atT * (u₁ - u₂) = 0 := by
    rw [sub_mul, mul_sub]
    have hrearr : (u₁ * ψ₂.atT - u₂ * ψ₂.atT) - (ψ₁.atT * u₁ - ψ₁.atT * u₂) =
        (u₁ * ψ₂.atT - ψ₁.atT * u₁) - (u₂ * ψ₂.atT - ψ₁.atT * u₂) := by abel
    rw [hrearr, h, sub_self]
  have h1 := natDegree_mul_of_ne_zero (DrinfeldModule.atT_ne_zero ψ₁) hne
  have h2 := natDegree_mul_of_ne_zero hne (DrinfeldModule.atT_ne_zero ψ₂)
  have heq : (u₁ - u₂) * ψ₂.atT = ψ₁.atT * (u₁ - u₂) := sub_eq_zero.mp hzero
  have hdeg := congrArg TauCeti.OreExtension.natDegree heq
  rw [h1, h2, ← DrinfeldModule.rank_def, ← DrinfeldModule.rank_def] at hdeg
  omega

/-- Construct an explicit Drinfeld module $\theta + q + a \tau^r$ with $\deg_\tau q < r$ and
$a \neq 0$. -/
@[expose]
def mkSimpleDrinfeld (θ a : K) (ha : a ≠ 0) (r : ℕ) (hr : 1 ≤ r)
    (q : FrobeniusSkewPoly F K) (hq0 : diffConstAlgHom F K q = 0)
    (hqdeg : q.natDegree < r) : DrinfeldModule F K θ where
  atT := C θ + q + C a * X ^ r
  diffConst_eq := by
    simp only [map_add, diffConstAlgHom_C, hq0, add_zero, map_mul, map_pow,
      diffConstAlgHom_X, zero_pow (by omega : r ≠ 0), mul_zero]
  pos_rank := by
    have hq1 : (C θ + q).natDegree < r :=
      (natDegree_add_le _ _).trans_lt
        (max_lt (by rw [natDegree_C]; exact Nat.succ_le_iff.mp hr) hqdeg)
    have hlead : (C a * (X : FrobeniusSkewPoly F K) ^ r).natDegree = r := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial r ha]
    rw [natDegree_add_eq_right_of_lt (by rw [hlead]; exact hq1), hlead]
    exact hr

theorem mkSimpleDrinfeld_atT (θ a : K) (ha : a ≠ 0) (r : ℕ) (hr : 1 ≤ r)
    (q : FrobeniusSkewPoly F K) (hq0 : diffConstAlgHom F K q = 0)
    (hqdeg : q.natDegree < r) :
    (mkSimpleDrinfeld θ a ha r hr q hq0 hqdeg).atT = C θ + q + C a * X ^ r := rfl

theorem mkSimpleDrinfeld_rank (θ a : K) (ha : a ≠ 0) (r : ℕ) (hr : 1 ≤ r)
    (q : FrobeniusSkewPoly F K) (hq0 : diffConstAlgHom F K q = 0)
    (hqdeg : q.natDegree < r) :
    (mkSimpleDrinfeld θ a ha r hr q hq0 hqdeg).rank = r := by
  rw [DrinfeldModule.rank_def, mkSimpleDrinfeld_atT]
  have hq1 : (C θ + q).natDegree < r :=
    (natDegree_add_le _ _).trans_lt
      (max_lt (by rw [natDegree_C]; exact Nat.succ_le_iff.mp hr) hqdeg)
  have hlead : (C a * (X : FrobeniusSkewPoly F K) ^ r).natDegree = r := by
    rw [C_mul_X_pow_eq_monomial, natDegree_monomial r ha]
  rw [natDegree_add_eq_right_of_lt (by rw [hlead]; exact hq1), hlead]

theorem mkSimpleDrinfeld_leadCoeff (θ a : K) (ha : a ≠ 0) (r : ℕ) (hr : 1 ≤ r)
    (q : FrobeniusSkewPoly F K) (hq0 : diffConstAlgHom F K q = 0)
    (hqdeg : q.natDegree < r) :
    (mkSimpleDrinfeld θ a ha r hr q hq0 hqdeg).leadCoeff = a := by
  have hdeg : (C θ + q + C a * (X : FrobeniusSkewPoly F K) ^ r).natDegree = r := by
    rw [← mkSimpleDrinfeld_atT θ a ha r hr q hq0 hqdeg, ← DrinfeldModule.rank_def]
    exact mkSimpleDrinfeld_rank θ a ha r hr q hq0 hqdeg
  have hq1 : (C θ + q).natDegree < r :=
    (natDegree_add_le _ _).trans_lt
      (max_lt (by rw [natDegree_C]; exact Nat.succ_le_iff.mp hr) hqdeg)
  rw [DrinfeldModule.leadCoeff_def, mkSimpleDrinfeld_atT, leadingCoeff_def, hdeg, coeff_add,
    coeff_eq_zero_of_natDegree_lt hq1, zero_add, C_mul_X_pow_eq_monomial, coeff_monomial,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

theorem mkSimpleDrinfeld_isMonic (θ : K) (r : ℕ) (hr : 1 ≤ r)
    (q : FrobeniusSkewPoly F K) (hq0 : diffConstAlgHom F K q = 0)
    (hqdeg : q.natDegree < r) :
    (mkSimpleDrinfeld θ 1 one_ne_zero r hr q hq0 hqdeg).IsMonic := by
  rw [DrinfeldModule.isMonic_iff, ← DrinfeldModule.leadCoeff_def]
  exact mkSimpleDrinfeld_leadCoeff θ 1 one_ne_zero r hr q hq0 hqdeg

theorem ratFunc_poly_coeff_ne_zero (p : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p))
    (k : ℕ) (hk : P.coeff k ≠ 0) :
    algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P ≠ 0 := by
  intro h
  have hP : P = 0 :=
    IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p)) (by simpa using h)
  exact hk (by simp [hP])

theorem ratFunc_X_pow_sub_X_pow_ne_zero (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≠ n) :
    (RatFunc.X : RatFunc (ZMod p)) ^ m - RatFunc.X ^ n ≠ 0 := by
  have h := ratFunc_poly_coeff_ne_zero p (Polynomial.X ^ m - Polynomial.X ^ n) m (by simp [hmn])
  simpa [map_sub, map_pow, RatFunc.algebraMap_X] using h

theorem ratFunc_X_pow_add_X_pow_ne_zero (p : ℕ) [Fact p.Prime] {m n : ℕ} (hmn : m ≠ n) :
    (RatFunc.X : RatFunc (ZMod p)) ^ m + RatFunc.X ^ n ≠ 0 := by
  have h := ratFunc_poly_coeff_ne_zero p (Polynomial.X ^ m + Polynomial.X ^ n) m (by simp [hmn])
  simpa [map_add, map_pow, RatFunc.algebraMap_X] using h

theorem ratFunc_frobPow_X (p : ℕ) [Fact p.Prime] (k : ℕ) :
    frobPow (ZMod p) (RatFunc (ZMod p)) k RatFunc.X = RatFunc.X ^ (p ^ k) := by
  rw [frobPow_apply, Nat.card_eq_fintype_card, ZMod.card]

theorem ratFunc_zmod2_two_eq_zero : (2 : RatFunc (ZMod 2)) = 0 := by
  have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hc := congrArg (algebraMap (ZMod 2) (RatFunc (ZMod 2))) h
  rwa [map_natCast, map_zero] at hc

theorem ratFunc_zmod2_neg_eq (x : RatFunc (ZMod 2)) : -x = x :=
  (eq_neg_iff_add_eq_zero.mpr (by rw [← two_mul, ratFunc_zmod2_two_eq_zero, zero_mul])).symm

theorem fsp_zmod2_neg_eq (p : FrobeniusSkewPoly (ZMod 2) (RatFunc (ZMod 2))) : -p = p :=
  (fsp_ext_cw fun n ↦ by rw [coeff_neg, ratFunc_zmod2_neg_eq]).symm

theorem ratFunc_zmod3_two_ne_zero : (2 : RatFunc (ZMod 3)) ≠ 0 := fun h ↦ by
  have h2 : algebraMap (ZMod 3) (RatFunc (ZMod 3)) ((2 : ℕ) : ZMod 3) = 0 := by
    rw [map_natCast]; exact h
  exact (by decide : ((2 : ℕ) : ZMod 3) ≠ 0)
    ((map_eq_zero_iff _ (RingHom.injective _)).mp h2)

end ConcreteHelpers

/-! ### 2. Refutation of Unqualified `ConjectureOneRaw` (`DDC.tex:312-324`) -/

section RefuteConjectureOneRaw

variable {F : Type u} {K : Type v} [Field F] [Fintype F] [Field K] [Algebra F K]

private lemma carlitz_surjective_algClosed {L : Type w} [Field L] [IsAlgClosed L]
    [Algebra F L] (θ : L) (p : FrobeniusSkewPoly F L)
    (hp : diffConstAlgHom F L p = 0) :
    ∃ u : FrobeniusSkewPoly F L, p = u * (C θ + X) - (C θ + X) * u := by
  suffices ∀ N, p.natDegree ≤ N → ∃ u, p = u * (C θ + X) - (C θ + X) * u from
    this p.natDegree le_rfl
  intro N; induction N generalizing p with
  | zero =>
    intro hdeg
    have hp0 : p = 0 := fsp_ext_cw fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [← diffConstAlgHom_eq_coeff_zero, hp]; simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    exact ⟨0, by simp [hp0]⟩
  | succ N ih =>
    intro hdeg
    by_cases hp0 : p = 0
    · exact ⟨0, by simp [hp0]⟩
    · by_cases hlt : p.natDegree ≤ N
      · exact ih p hp hlt
      · have hdeq : p.natDegree = N + 1 := by omega
        let q := Nat.card F
        have hq : 1 < q := Finite.one_lt_card
        let P : Polynomial L :=
          Polynomial.X ^ q - Polynomial.X + Polynomial.C (p.coeff (N + 1))
        have hPdeg : 0 < P.natDegree := by
          have h1 : (Polynomial.X ^ q : Polynomial L).natDegree = q := Polynomial.natDegree_X_pow q
          have h2 : (-Polynomial.X + Polynomial.C (p.coeff (N + 1)) : Polynomial L).natDegree ≤
              1 := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
          have heq : P = Polynomial.X ^ q + (-Polynomial.X + Polynomial.C (p.coeff (N + 1))) := by
            dsimp [P]; ring
          rw [heq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; omega), h1]; omega
        obtain ⟨u0, hu0⟩ :=
          IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp hPdeg).ne'
        have hu0_eq : u0 - u0 ^ q = p.coeff (N + 1) := by
          have := hu0; simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this
          calc u0 - u0 ^ q = -(u0 ^ q - u0 + p.coeff (N + 1)) + p.coeff (N + 1) := by ring
            _ = p.coeff (N + 1) := by rw [this, neg_zero, zero_add]
        let uLead : FrobeniusSkewPoly F L := C u0 * X ^ N
        have huLead_comm : uLead * (C θ + X) - (C θ + X) * uLead =
            C (u0 * (frobPow F L N θ - θ)) * X ^ N + C (p.coeff (N + 1)) * X ^ (N + 1) := by
          dsimp [uLead]
          rw [mul_add, add_mul,
            show C u0 * (X : FrobeniusSkewPoly F L) ^ N * C θ = C (u0 * frobPow F L N θ) * X ^ N by
              rw [mul_assoc, tau_pow_mul_C, ← mul_assoc, ← C_mul],
            show C u0 * (X : FrobeniusSkewPoly F L) ^ N * X = C u0 * X ^ (N + 1) by
              rw [mul_assoc, ← pow_succ],
            show C θ * (C u0 * (X : FrobeniusSkewPoly F L) ^ N) = C (u0 * θ) * X ^ N by
              rw [← mul_assoc, ← C_mul, mul_comm θ u0],
            show X * (C u0 * (X : FrobeniusSkewPoly F L) ^ N) =
                C (frobPow F L 1 u0) * X ^ (N + 1) by
              rw [← mul_assoc, ← pow_one (X : FrobeniusSkewPoly F L), tau_pow_mul_C, pow_one,
                mul_assoc, ← pow_succ'],
            ← hu0_eq, frobPow_one F L u0,
            show u0 * (frobPow F L N θ - θ) = u0 * frobPow F L N θ - u0 * θ by ring,
            C_sub_cw (F := F), C_sub_cw (F := F), sub_mul, sub_mul]
          dsimp [q]; abel
        let p' := p - (uLead * (C θ + X) - (C θ + X) * uLead)
        have hp'0 : diffConstAlgHom F L p' = 0 := by
          have hc : diffConstAlgHom F L (uLead * (C θ + X) - (C θ + X) * uLead) = 0 := by
            simp [map_sub, map_mul, mul_comm]
          dsimp [p']; rw [map_sub, hp, hc, sub_zero]
        have hp'deg : p'.natDegree ≤ N := TauCeti.OreExtension.natDegree_le_iff.mpr fun m hm ↦ by
          dsimp [p']
          rw [coeff_sub, huLead_comm, coeff_add, coeff_C_mul_X_pow_cw, coeff_C_mul_X_pow_cw,
            ite_eq_right_iff.mpr (by omega)]
          rcases eq_or_ne m (N + 1) with rfl | hm_ne
          · simp
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [hm_ne]
        by_cases hN0 : N = 0
        · have : p'.natDegree ≤ 0 := hN0 ▸ hp'deg
          have hp'_zero : p' = 0 := fsp_ext_cw fun n ↦ by
            rcases eq_or_ne n 0 with rfl | hn
            · rw [← diffConstAlgHom_eq_coeff_zero, hp'0]; simp
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
          exact ⟨uLead, by dsimp [p'] at hp'_zero; exact sub_eq_zero.mp hp'_zero⟩
        · obtain ⟨u', hu'⟩ := ih p' hp'0 hp'deg
          refine ⟨uLead + u', ?_⟩
          rw [add_mul, mul_add (C θ + X),
            show uLead * (C θ + X) + u' * (C θ + X) - ((C θ + X) * uLead + (C θ + X) * u') =
              (uLead * (C θ + X) - (C θ + X) * uLead) +
                (u' * (C θ + X) - (C θ + X) * u') by abel,
            ← hu']
          dsimp [p']; abel

/-- Unqualified Conjecture 1 (`ConjectureOneRaw`, `DDC.tex:312-324`) fails for rank-1
triangular $t$-modules: for $\Phi = \Upsilon(C, C, 0)$ (where $C$ is the Carlitz module),
$\mathrm{Ext}^1_{0,\tau}(\Phi, C) = 0$ forces the dual and extension $t$-modules to have
dimension $0$, contradicting exactness of $0 \to \Phi \to E \to \mathbb{G}_a^s \to 0$. -/
theorem not_conjectureOneRaw (θ : K) : ¬ ConjectureOneRaw F K θ := by
  intro hC
  rw [conjectureOneRaw_iff] at hC
  let C := carlitzTModule F K θ
  let Φ := triangularTModule F K C C 0
  obtain ⟨m₁, m₂, mE, s, Φdual, ΦdblDual, E, ι, π, hRD, _, _, hRE, hSES⟩ :=
    (cartierNishi_iff F K _).mp (hC 2 Φ (triangularTModule_isTriangular F K C C 0))
  have hm₁ : m₁ = 0 := by
    let L := AlgebraicClosure K
    rw [representsDual_iff] at hRD
    rcases hRD with ⟨e, _, _⟩
    let eL := e L
    have hsub_extZ : Subsingleton (ExtZeroOne (Φ.baseChange (Algebra.algHom F K L))
        (carlitzTModule F L ((Algebra.algHom F K L) θ)).toTModule) := by
      refine ⟨fun x y ↦ ?_⟩
      refine ExtZeroOne.induction_on x fun δ₁ ↦ ?_
      refine ExtZeroOne.induction_on y fun δ₂ ↦ ?_
      rw [ExtZeroOne.mk_eq_mk_iff, mem_derInSubmodule_iff_atX]
      let f := Algebra.algHom F K L
      have h0 : (δ₁.1 - δ₂.1) ∈ derZeroSubmodule (Φ.baseChange f)
          (carlitzTModule F L (f θ)).toTModule :=
        Submodule.sub_mem _ δ₁.2 δ₂.2
      rw [mem_derZeroSubmodule_iff] at h0
      have hc0 := congrArg (fun M : Matrix (Fin 1) (Fin 2) L ↦ M 0 0) h0
      have hc1 := congrArg (fun M : Matrix (Fin 1) (Fin 2) L ↦ M 0 1) h0
      simp only [Matrix.map_apply, Matrix.zero_apply] at hc0 hc1
      obtain ⟨u₀, hu₀⟩ := carlitz_surjective_algClosed (F := F) (f θ)
        ((δ₁.1 - δ₂.1) Polynomial.X 0 0) hc0
      obtain ⟨u₁, hu₁⟩ := carlitz_surjective_algClosed (F := F) (f θ)
        ((δ₁.1 - δ₂.1) Polynomial.X 0 1) hc1
      refine ⟨!![u₀, u₁], Matrix.ext fun i j ↦ ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      fin_cases j
      · dsimp only
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        simp [Φ, C, f, triangularTModule_atT, carlitzTModule_atT, hu₀]
      · dsimp only
        rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        simp [Φ, C, f, triangularTModule_atT, carlitzTModule_atT, hu₁]
    have hsub_pts : Subsingleton (Fin m₁ → L) := eL.toEquiv.subsingleton
    by_contra hm1_ne
    have hpos : 0 < m₁ := Nat.pos_of_ne_zero hm1_ne
    have h01 := hsub_pts.elim (fun _ : Fin m₁ ↦ (0 : L)) (fun _ ↦ (1 : L))
    exact zero_ne_one (congrFun h01 ⟨0, hpos⟩)
  subst hm₁
  have hmE : mE = 0 := by
    rw [representsExtOne_iff] at hRE
    rcases hRE with ⟨e, _, _⟩
    let eK := e K
    have hsub_ext1 : Subsingleton (ExtOne (Φdual.baseChange (Algebra.algHom F K K))
        (carlitzTModule F K ((Algebra.algHom F K K) θ)).toTModule) := by
      refine ⟨fun x y ↦ ?_⟩
      refine ExtOne.induction_on x fun δ₁ ↦ ?_
      refine ExtOne.induction_on y fun δ₂ ↦ ?_
      exact congrArg ExtOne.mk (Biderivation.ext_atX (Matrix.ext fun _ j ↦ Fin.elim0 j))
    have hsub_pts : Subsingleton (Fin mE → K) := eK.toEquiv.subsingleton
    by_contra hmE_ne
    have hpos : 0 < mE := Nat.pos_of_ne_zero hmE_ne
    have h01 := hsub_pts.elim (fun _ : Fin mE ↦ (0 : K)) (fun _ ↦ (1 : K))
    exact zero_ne_one (congrFun h01 ⟨0, hpos⟩)
  subst hmE
  rw [TModule.isShortExact_iff] at hSES
  have hinj := (hSES.2 K).1
  have heq : ι.apply K (fun _ : Fin 2 ↦ (0 : K)) = ι.apply K (fun _ : Fin 2 ↦ (1 : K)) := by
    ext i; exact Fin.elim0 i
  exact zero_ne_one (congrFun (hinj heq) 0)

end RefuteConjectureOneRaw

/-! ### 3. Joint Non-Vacuity Witness for `main_theorem` -/

section NonVacuity

/-- Joint non-vacuity witness for `main_theorem`: over `F = ZMod 2`, `K = RatFunc (ZMod 2)`,
with non-monic Drinfeld modules $\psi_1 = \theta + \theta\tau^5$,
$\psi_2 = \theta + \theta\tau^3$, and non-reduced biderivation
$\delta = \tau^4 + (\tau \psi_2 - \psi_1 \tau)$ ($\deg_\tau \delta = 6$),
all hypotheses of `main_theorem` hold jointly and yield `CartierNishi`. -/
theorem main_theorem_nonvacuous_witness :
    let F := ZMod 2
    let K := RatFunc (ZMod 2)
    let θ : K := RatFunc.X
    have hθ : θ ≠ 0 := by
      simpa [RatFunc.algebraMap_X] using
        ratFunc_poly_coeff_ne_zero 2 Polynomial.X 1 (by simp)
    let ψ₁ : DrinfeldModule F K θ := mkSimpleDrinfeld θ θ hθ 5 (by decide) 0 (by simp) (by simp)
    let ψ₂ : DrinfeldModule F K θ := mkSimpleDrinfeld θ θ hθ 3 (by decide) 0 (by simp) (by simp)
    let δ : FrobeniusSkewPoly F K := X ^ 4 + (X * ψ₂.atT - ψ₁.atT * X)
    ¬ ψ₁.IsMonic ∧ ¬ ψ₂.IsMonic ∧ 1 < ψ₂.rank ∧ ψ₂.rank < ψ₁.rank ∧
    ¬ IsReduced F K ψ₁ ψ₂ δ ∧ (triangularTModule F K ψ₁ ψ₂ δ).NoNilpotence ∧
    IsALD F K ψ₁ ψ₂ δ ∧ CartierNishi F K (triangularTModule F K ψ₁ ψ₂ δ) := by
  intro F K θ hθ ψ₁ ψ₂ δ
  have hr₁ : ψ₁.rank = 5 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hr₂ : ψ₂.rank = 3 := mkSimpleDrinfeld_rank _ _ _ _ _ _ _ _
  have hlc₁ : ψ₁.leadCoeff = θ := mkSimpleDrinfeld_leadCoeff _ _ _ _ _ _ _ _
  have hlc₂ : ψ₂.leadCoeff = θ := mkSimpleDrinfeld_leadCoeff _ _ _ _ _ _ _ _
  have hθ_ne_one : θ ≠ 1 := by
    intro h
    have hP := ratFunc_poly_coeff_ne_zero 2 (Polynomial.X - 1) 1
      (by simp [Polynomial.coeff_one])
    apply hP; rw [map_sub, map_one, RatFunc.algebraMap_X]; exact sub_eq_zero.mpr h
  have hnm₁ : ¬ ψ₁.IsMonic := fun h ↦ by
    rw [DrinfeldModule.isMonic_iff, ← DrinfeldModule.leadCoeff_def, hlc₁] at h
    exact hθ_ne_one h
  have hnm₂ : ¬ ψ₂.IsMonic := fun h ↦ by
    rw [DrinfeldModule.isMonic_iff, ← DrinfeldModule.leadCoeff_def, hlc₂] at h
    exact hθ_ne_one h
  have hc6 : δ.coeff 6 = -θ := by
    have h1 : ψ₁.atT = C θ + C θ * X ^ 5 := by
      rw [mkSimpleDrinfeld_atT]; simp
    have h2 : ψ₂.atT = C θ + C θ * X ^ 3 := by
      rw [mkSimpleDrinfeld_atT]; simp
    have hexp : δ = X ^ 4 + (C (frobPow F K 1 θ) * X + C (frobPow F K 1 θ) * X ^ 4 -
        (C θ * X + C θ * X ^ 6)) := by
      dsimp [δ]
      rw [h1, h2, mul_add, add_mul,
        show (X : FrobeniusSkewPoly F K) * C θ = C (frobPow F K 1 θ) * X by
          rw [← pow_one (X : FrobeniusSkewPoly F K), tau_pow_mul_C, pow_one],
        show (X : FrobeniusSkewPoly F K) * (C θ * X ^ 3) = C (frobPow F K 1 θ) * X ^ 4 by
          rw [← mul_assoc, ← pow_one (X : FrobeniusSkewPoly F K), tau_pow_mul_C, pow_one,
            mul_assoc, ← pow_succ'],
        show (C θ * (X : FrobeniusSkewPoly F K) ^ 5) * X = C θ * X ^ 6 by
          rw [mul_assoc, ← pow_succ]]
    have hcx1 : (C (frobPow F K 1 θ) * (X : FrobeniusSkewPoly F K)).coeff 6 = 0 := by
      rw [← pow_one (X : FrobeniusSkewPoly F K), coeff_C_mul_X_pow_cw]; simp
    have hcx2 : (C θ * (X : FrobeniusSkewPoly F K)).coeff 6 = 0 := by
      rw [← pow_one (X : FrobeniusSkewPoly F K), coeff_C_mul_X_pow_cw]; simp
    rw [hexp, coeff_add, coeff_sub, coeff_add, coeff_add, coeff_X_pow_nat_cw,
      hcx1, coeff_C_mul_X_pow_cw, hcx2, coeff_C_mul_X_pow_cw]
    simp
  have hnred : ¬ IsReduced F K ψ₁ ψ₂ δ := by
    rw [isReduced_iff, hr₁, hr₂]
    intro hlt
    have hlt6 : δ.natDegree < 6 := hlt.trans_le (by decide)
    have hz := coeff_eq_zero_of_natDegree_lt hlt6
    rw [hc6, neg_eq_zero] at hz
    exact hθ hz
  have hnn : (triangularTModule F K ψ₁ ψ₂ δ).NoNilpotence := by
    rw [triangularTModule_noNilpotence_iff]
    dsimp [δ]
    simp [map_add, map_sub, map_mul, mul_comm]
  have hALD : IsALD F K ψ₁ ψ₂ δ := by
    rw [isALD_iff]
    refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
      Module.Finite.self K, X ^ 4, ?_, ?_, ?_⟩
    · rw [inDerIn_iff]
      refine ⟨baseChangeAlgHom F K (Algebra.algHom F K K) X, ?_⟩
      rw [DrinfeldModule.baseChange_atT, DrinfeldModule.baseChange_atT, ← map_mul, ← map_mul,
        ← map_sub, ← show baseChangeAlgHom F K (Algebra.algHom F K K) (δ - X ^ 4) =
          baseChangeAlgHom F K (Algebra.algHom F K K) δ - X ^ 4 by simp [map_sub],
        show δ - X ^ 4 = X * ψ₂.atT - ψ₁.atT * X by dsimp [δ]; abel]
    · simp only [hr₁, hr₂]
      exact (natDegree_X_pow_cw 4).le.trans_lt (by decide)
    · simp only [hr₂]
      exact (natDegree_X_pow_cw 4).le.trans (by decide)
  exact ⟨hnm₁, hnm₂, by omega, by omega, hnred, hnn, hALD,
    main_theorem ψ₁ ψ₂ δ hnn (by omega) (by omega) hALD⟩

end NonVacuity

end Papers.arxiv_2606_14399

end
