module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.SmoothCoefficientAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Variational Formula for Wick Expectations

Formalizes Proposition 4.17 and Remark 4.18 of Jiuhe Liu, "An Algebraic Proof of Gauge-Fixing
Independence" (`arXiv:2609.05872v1`):

* Bosonic and fermionic propagator variational identities under an arbitrary $\mathbb{C}$-derivation
  $\partial_t : A \to A$ (`deriv_ghostWick`);
* Proposition 4.17 (`seriesDeriv_wickExpectation` for general $\mathbb{C}$-derivations and
  `smoothDeriv_wickExpectation` for $A = C^\infty(I, \mathbb{C})$);
* Remark 4.18 (`seriesDeriv_wickExpectation_covariance`), the free-exponent covariance form of the
  variational identity.

## Main declarations

* `deriv_ghostWick`: fermionic Wick variational formula on `GhostAlgebra A m`.
* `seriesDeriv_wickExpectation`: Proposition 4.17 variational formula for Wick expectations.
* `smoothDeriv_wickExpectation`: Proposition 4.17 specialized to $A = C^\infty(I, \mathbb{C})$.
* `seriesDeriv_wickExpectation_covariance`: Remark 4.18 covariance form.

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Proposition 4.17 and Remark 4.18 (lines 715--830) of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators
open FormalBRSTSeries

section VariationalFormula

variable {A : Type*} [CommRing A] [Algebra ℂ A] {n m : ℕ}

omit [Algebra ℂ A] in
/-- Pulling an updated coordinate factor $X^w$ at position $l$ to the front of an ordered bosonic
product $X^{s_0} \cdots X^{s_M}$. -/
private theorem prod_varX_update (w : Fin (n + m)) :
    ∀ {M : ℕ} (s : Fin (M + 1) → Fin (n + m)) (l : Fin (M + 1)),
      (List.ofFn fun i : Fin (M + 1) ↦
        (varX (Function.update s l w i) : FormalBRSTSeries A n m)).prod =
      varX w *
        (List.ofFn fun x : Fin M ↦ (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod
  | 0, s, l => by
    have hl0 : l = 0 := Fin.eq_zero l
    subst hl0
    simp
  | M + 1, s, l => by
    refine Fin.cases ?_ (fun l' ↦ ?_) l
    · rw [List.ofFn_succ, List.prod_cons]
      simp only [Function.update_self]
      congr 1
    · rw [List.ofFn_succ, List.prod_cons]
      have h0 : Function.update s l'.succ w 0 = s 0 :=
        Function.update_of_ne (Fin.succ_ne_zero l').symm _ _
      have htail : (fun i : Fin (M + 1) ↦ Function.update s l'.succ w i.succ) =
          Function.update (s ∘ Fin.succ) l' w := by
        ext i
        by_cases hi : i = l'
        · subst hi; simp
        · have his : i.succ ≠ l'.succ := fun h ↦ hi (Fin.succ_injective _ h)
          simp [Function.update_of_ne hi, Function.update_of_ne his]
      have ih := prod_varX_update w (s ∘ Fin.succ) l'
      have hhead : (List.ofFn fun i : Fin (M + 1) ↦
          (varX (Function.update s l'.succ w i.succ) : FormalBRSTSeries A n m)).prod =
          (List.ofFn fun i : Fin (M + 1) ↦
            (varX (Function.update (s ∘ Fin.succ) l' w i) : FormalBRSTSeries A n m)).prod :=
        congrArg List.prod (congrArg List.ofFn
          (funext fun i ↦ congrArg varX (congrFun htail i)))
      rw [h0, hhead, ih]
      have hcomm : Commute (varX (s 0) : FormalBRSTSeries A n m) (varX w) :=
        commute_of_mem_paritySubmodule_zero (varX_mem_paritySubmodule_zero (s 0)) _
      have hrest : (varX (s 0) : FormalBRSTSeries A n m) *
          (List.ofFn fun x : Fin M ↦
            (varX ((s ∘ Fin.succ) (l'.succAbove x)) : FormalBRSTSeries A n m)).prod =
          (List.ofFn fun x : Fin (M + 1) ↦
            (varX (s (l'.succ.succAbove x)) : FormalBRSTSeries A n m)).prod := by
        rw [List.ofFn_succ, List.prod_cons]
        have hz : l'.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        rw [hz]
        congr 1
        exact congrArg List.prod (congrArg List.ofFn
          (funext fun x ↦ by simp [Fin.succ_succAbove_succ]))
      calc varX (s 0) * (varX w * _)
          = (varX (s 0) * varX w) * _ := (mul_assoc _ _ _).symm
        _ = (varX w * varX (s 0)) * _ := by rw [hcomm.eq]
        _ = varX w * (varX (s 0) * _) := mul_assoc _ _ _
        _ = varX w * _ := by rw [hrest]

/-- Variational identity for `bosonPairingSum (B⁻¹) s` via single-slot `Function.update`. -/
private theorem deriv_bosonPairingSum_nonsing_inv (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {N : ℕ} (s : Fin N → Fin (n + m)) :
    dt (bosonPairingSum (B⁻¹) s) =
      -halfCoeff A *
        ∑ l : Fin N, ∑ w : Fin (n + m),
          (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
            bosonPairingSum (B⁻¹) (Function.update s l w) := by
  have hBinv_symm : (B⁻¹).IsSymm := isSymm_nonsing_inv hB
  rw [bosonPairingSum_def, map_sum]
  have hD_term : ∀ D : TauCeti.PerfectMatching (Fin N),
      (∑ l : Fin N, ∑ w : Fin (n + m),
        (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
          perfectMatchingWeight (B⁻¹) (Function.update s l w) D) =
      -2 * dt (perfectMatchingWeight (B⁻¹) s D) := by
    intro D
    let U : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i < D.val i
    let termL : Fin N → A := fun l ↦
      ∑ w : Fin (n + m),
        (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
          perfectMatchingWeight (B⁻¹) (Function.update s l w) D
    have hpart : (Finset.univ : Finset (Fin N)) = U ∪ U.image D.val := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_image, true_iff, U]
      by_cases hlt : l < D.val l
      · exact Or.inl hlt
      · right
        have hne : D.val l ≠ l := D.apply_ne l
        have hgt : D.val l < l := lt_of_le_of_ne (not_lt.mp hlt) hne
        exact ⟨D.val l, by rw [D.apply_apply]; exact hgt, D.apply_apply l⟩
    have hdisj : Disjoint U (U.image D.val) := by
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, U] at hl₁ hl₂
      obtain ⟨k, hk_lt, rfl⟩ := hl₂
      rw [D.apply_apply] at hl₁
      exact lt_asymm hk_lt hl₁
    have hinj : Function.Injective D.val := fun a b h ↦ by
      have h1 := congrArg D.val h
      rwa [D.apply_apply, D.apply_apply] at h1
    have hsplit_univ : (∑ l : Fin N, termL l) =
        ∑ k ∈ U, (termL k + termL (D.val k)) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ hinj h),
        Finset.sum_add_distrib]
    have hk_left : ∀ k ∈ U, ∀ w : Fin (n + m),
        perfectMatchingWeight (B⁻¹) (Function.update s k w) D =
          (B⁻¹) w (s (D.val k)) *
            ∏ i ∈ U.erase k, (B⁻¹) (s i) (s (D.val i)) := by
      intro k hk w
      rw [perfectMatchingWeight_def]
      change (∏ i ∈ U, (B⁻¹) (Function.update s k w i) (Function.update s k w (D.val i))) = _
      rw [← Finset.mul_prod_erase U _ hk]
      congr 1
      · rw [Function.update_self, Function.update_of_ne (D.apply_ne k)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hdik : D.val i ≠ k := fun h ↦ by
          have hi_eq : i = D.val k := by rw [← h, D.apply_apply]
          have hi_lt : i < D.val i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hk_lt : k < D.val k := (Finset.mem_filter.mp hk).2
          rw [h, hi_eq] at hi_lt
          exact lt_asymm hk_lt hi_lt
        rw [Function.update_of_ne hik, Function.update_of_ne hdik]
    have hk_right : ∀ k ∈ U, ∀ w : Fin (n + m),
        perfectMatchingWeight (B⁻¹) (Function.update s (D.val k) w) D =
          (B⁻¹) (s k) w *
            ∏ i ∈ U.erase k, (B⁻¹) (s i) (s (D.val i)) := by
      intro k hk w
      rw [perfectMatchingWeight_def]
      change (∏ i ∈ U,
        (B⁻¹) (Function.update s (D.val k) w i) (Function.update s (D.val k) w (D.val i))) = _
      rw [← Finset.mul_prod_erase U _ hk]
      congr 1
      · rw [Function.update_of_ne (D.apply_ne k).symm, Function.update_self]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hi_ne_dk : i ≠ D.val k := fun h ↦ by
          have hi_lt : i < D.val i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
          have hk_lt : k < D.val k := (Finset.mem_filter.mp hk).2
          rw [h, D.apply_apply] at hi_lt
          exact lt_asymm hk_lt hi_lt
        have hdi_ne_dk : D.val i ≠ D.val k := fun h ↦ hik (hinj h)
        rw [Function.update_of_ne hi_ne_dk, Function.update_of_ne hdi_ne_dk]
    have hterm_k : ∀ k ∈ U,
        termL k = -dt ((B⁻¹) (s k) (s (D.val k))) *
          ∏ i ∈ U.erase k, (B⁻¹) (s i) (s (D.val i)) := by
      intro k hk
      dsimp only [termL]
      rw [Finset.sum_congr rfl fun w _ ↦ by rw [hk_left k hk w],
        deriv_nonsing_inv_apply dt hBdet (s k) (s (D.val k)), neg_neg, Finset.sum_mul]
      generalize (fun u w : Fin (n + m) ↦ (B⁻¹) (s k) u * dt (B u w)) = F
      generalize (fun w : Fin (n + m) ↦ (B⁻¹) w (s (D.val k))) = G
      generalize (∏ i ∈ U.erase k, (B⁻¹) (s i) (s (D.val i))) = c
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    have hterm_dk : ∀ k ∈ U,
        termL (D.val k) = -dt ((B⁻¹) (s k) (s (D.val k))) *
          ∏ i ∈ U.erase k, (B⁻¹) (s i) (s (D.val i)) := by
      intro k hk
      dsimp only [termL]
      rw [Finset.sum_congr rfl fun w _ ↦ by rw [hk_right k hk w],
        deriv_nonsing_inv_apply dt hBdet (s k) (s (D.val k)), neg_neg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hb1 : (B⁻¹) (s (D.val k)) u = (B⁻¹) u (s (D.val k)) := (hBinv_symm.apply _ _).symm
      have hb2 : B u w = B w u := (hB.apply _ _).symm
      rw [hb1, hb2]
      ring
    change (∑ l : Fin N, termL l) = -2 * dt (perfectMatchingWeight (B⁻¹) s D)
    rw [hsplit_univ, perfectMatchingWeight_def]
    change (∑ k ∈ U, (termL k + termL (D.val k))) =
      -2 * dt (∏ i ∈ U, (B⁻¹) (s i) (s (D.val i)))
    rw [derivation_finset_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hterm_k k hk, hterm_dk k hk]
    ring
  have hsum_swap :
      (∑ l : Fin N, ∑ w : Fin (n + m),
        (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
          bosonPairingSum (B⁻¹) (Function.update s l w)) =
      -2 * ∑ D : TauCeti.PerfectMatching (Fin N), dt (perfectMatchingWeight (B⁻¹) s D) := by
    simp only [bosonPairingSum_def, Finset.mul_sum]
    calc (∑ l : Fin N, ∑ w : Fin (n + m), ∑ D : TauCeti.PerfectMatching (Fin N),
            (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
              perfectMatchingWeight (B⁻¹) (Function.update s l w) D)
        = ∑ l : Fin N, ∑ D : TauCeti.PerfectMatching (Fin N), ∑ w : Fin (n + m),
            (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
              perfectMatchingWeight (B⁻¹) (Function.update s l w) D :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ D : TauCeti.PerfectMatching (Fin N), ∑ l : Fin N, ∑ w : Fin (n + m),
            (∑ u : Fin (n + m), (B⁻¹) (s l) u * dt (B u w)) *
              perfectMatchingWeight (B⁻¹) (Function.update s l w) D := Finset.sum_comm
      _ = ∑ D : TauCeti.PerfectMatching (Fin N), (-2 * dt (perfectMatchingWeight (B⁻¹) s D)) :=
            Finset.sum_congr rfl fun D _ ↦ hD_term D
  rw [hsum_swap, ← mul_assoc]
  have hhalf : (-halfCoeff A) * (-2 : A) = 1 := by
    calc (-halfCoeff A) * (-2 : A) = halfCoeff A * 2 := by ring
      _ = 1 := halfCoeff_mul_two
  rw [hhalf, one_mul]

/-- Bosonic variational formula on an ordered coordinate product $g = X^{s_0} \cdots X^{s_{N-1}}$.
-/
private theorem seriesDeriv_wickExpectation_prod_varX (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    (P : Matrix (Fin m) (Fin m) A) {N : ℕ} (s : Fin N → Fin (n + m)) :
    let g := (List.ofFn fun i : Fin N ↦ (varX (s i) : FormalBRSTSeries A n m)).prod
    seriesDeriv dt (wickExpectation B P g) =
      wickExpectation B P
        (-halfSeries * invIH *
          (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) * g) +
      ofCoeff (halfCoeff A *
        ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) *
        wickExpectation B P g := by
  intro g
  by_cases hEv : Even N
  · cases N with
    | zero =>
      have hg1 : g = 1 := by simp [g]
      rw [hg1, wickExpectation_one, seriesDeriv_one, mul_one, mul_one]
      have hcov : wickExpectation B P
          (-halfSeries * invIH *
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) =
          -ofCoeff (halfCoeff A *
            ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
        rw [neg_mul, neg_mul, map_neg, mul_assoc, halfSeries_def,
          wickExpectation_ofCoeff_mul, wickExpectation_invIH_mul, map_sum]
        have hinner : ∀ i : Fin (n + m),
            wickExpectation B P (∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) =
              ihSeries * ofCoeff (∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
          intro i
          rw [map_sum, ← algebraMap_eq_ofCoeff, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, wickExpectation_ofCoeff_mul, wickExpectation_varX_mul_varX hB P i j,
            ← mul_assoc, mul_comm (ofCoeff (dt (B i j))) ihSeries, mul_assoc,
            ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum]
        have hsum_c : (∑ i : Fin (n + m),
            (ofCoeff (∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) : LaurentPowerSeries A)) =
            ofCoeff (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) := by
          simp only [← algebraMap_eq_ofCoeff, map_sum]
        rw [hsum_c]
        congr 1
        rw [← mul_assoc invIH ihSeries, invIH_mul_ihSeries, one_mul, ← algebraMap_eq_ofCoeff,
          ← algebraMap_eq_ofCoeff, ← map_mul, algebraMap_eq_ofCoeff]
      rw [hcov, neg_add_cancel]
    | succ M =>
      have hBinv_symm : (B⁻¹).IsSymm := isSymm_nonsing_inv hB
      let Mmat : Fin (n + m) → Fin (n + m) → A := fun x w ↦
        ∑ u : Fin (n + m), (B⁻¹) x u * dt (B u w)
      have hlhs1 : seriesDeriv dt (wickExpectation B P g) =
          -ofCoeff (halfCoeff A) *
            ∑ l : Fin (M + 1), ∑ w : Fin (n + m),
              ofCoeff (Mmat (s l) w) *
                wickExpectation B P
                  (varX w * (List.ofFn fun x : Fin M ↦
                    (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod) := by
        dsimp only [g]
        rw [wickExpectation_prod_varX hB P s]
        simp only [hEv, ↓reduceIte]
        rw [seriesDeriv_laurentMonomial, Derivation.leibniz, deriv_iCoeff_pow_eq_zero,
          smul_zero, add_zero, smul_eq_mul, deriv_bosonPairingSum_nonsing_inv dt hB hBdet s]
        have hexpand_sum : ∀ (S : Finset (Fin (M + 1))) (H : Fin (M + 1) → A),
            laurentMonomial (((M + 1) / 2 : ℕ) : ℤ) (∑ l ∈ S, H l) =
              ∑ l ∈ S, laurentMonomial (((M + 1) / 2 : ℕ) : ℤ) (H l) := by
          intro S H
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, laurentMonomial_add, ih, Finset.sum_insert ha]
        have hexpand_w : ∀ (S : Finset (Fin (n + m))) (H : Fin (n + m) → A),
            laurentMonomial (((M + 1) / 2 : ℕ) : ℤ) (∑ w ∈ S, H w) =
              ∑ w ∈ S, laurentMonomial (((M + 1) / 2 : ℕ) : ℤ) (H w) := by
          intro S H
          classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, laurentMonomial_add, ih, Finset.sum_insert ha]
        have hrew : (iCoeff A) ^ ((M + 1) / 2) *
            (-halfCoeff A * ∑ l : Fin (M + 1), ∑ w : Fin (n + m),
              Mmat (s l) w * bosonPairingSum (B⁻¹) (Function.update s l w)) =
            ∑ l : Fin (M + 1), ∑ w : Fin (n + m),
              (-halfCoeff A) * Mmat (s l) w *
                ((iCoeff A) ^ ((M + 1) / 2) * bosonPairingSum (B⁻¹) (Function.update s l w)) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
        rw [hrew, hexpand_sum, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hexpand_w, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← prod_varX_update w s l, wickExpectation_prod_varX hB P (Function.update s l w)]
        simp only [hEv, ↓reduceIte]
        rw [← laurentMonomial_zero_eq_ofCoeff (c := halfCoeff A),
          ← laurentMonomial_zero_eq_ofCoeff (c := Mmat (s l) w),
          laurentMonomial_mul, laurentMonomial_mul, zero_add, zero_add]
        apply FormalBRSTSeries.ext
        funext idx
        rw [neg_coeff]
        simp only [laurentMonomial_def]
        by_cases hidx : idx = ((((M + 1) / 2 : ℕ) : ℤ), 0)
        · subst hidx
          simp only [monomial_coeff_self, ← map_neg]
          congr 1; ring
        · rw [monomial_coeff_of_ne hidx, monomial_coeff_of_ne hidx, neg_zero]
      have hlhs2 :
          (∑ l : Fin (M + 1), ∑ w : Fin (n + m),
            ofCoeff (Mmat (s l) w) *
              wickExpectation B P
                (varX w * (List.ofFn fun x : Fin M ↦
                  (varX (s (l.succAbove x)) : FormalBRSTSeries A n m)).prod)) =
          ∑ x : Fin (n + m), ∑ w : Fin (n + m),
            ofCoeff (Mmat x w) * wickExpectation B P (varX w * partialX x g) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hpx : ∀ x : Fin (n + m),
            wickExpectation B P (varX w * partialX x g) =
              ∑ l : Fin (M + 1),
                if s l = x then
                  wickExpectation B P
                    (varX w * (List.ofFn fun y : Fin M ↦
                      (varX (s (l.succAbove y)) : FormalBRSTSeries A n m)).prod)
                else 0 := by
          intro x
          dsimp only [g]
          rw [partialX_prod_varX x s, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> simp
        have hrhs_w :
            (∑ x : Fin (n + m),
              ofCoeff (Mmat x w) * wickExpectation B P (varX w * partialX x g)) =
            ∑ x : Fin (n + m), ∑ l : Fin (M + 1),
              ofCoeff (Mmat x w) *
                if s l = x then
                  wickExpectation B P
                    (varX w * (List.ofFn fun y : Fin M ↦
                      (varX (s (l.succAbove y)) : FormalBRSTSeries A n m)).prod)
                else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hpx x, Finset.mul_sum]
        rw [hrhs_w]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        symm
        rw [Finset.sum_eq_single (s l)]
        · simp
        · intro x _ hne
          have hsl : s l ≠ x := Ne.symm hne
          simp [hsl]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hlhs1, hlhs2]
      have hibp_step : ∀ x w : Fin (n + m),
          wickExpectation B P (varX w * partialX x g) =
            invIH * (∑ i : Fin (n + m), ofCoeff (B i x) *
              wickExpectation B P (varX i * (varX w * g))) -
            (if w = x then wickExpectation B P g else 0) := by
        intro x w
        have hleib : partialX x (varX w * g) =
            (if w = x then g else 0) + varX w * partialX x g := by
          rw [partialX_mul, partialX_varX]
          split_ifs <;> simp
        have hsub : varX w * partialX x g =
            partialX x (varX w * g) - (if w = x then g else 0) := by
          rw [hleib]; abel
        have hibp0 := wickExpectation_partialX_ibp hB hBdet P x (varX w * g)
        rw [neg_mul, map_add, map_neg, neg_add_eq_zero] at hibp0
        rw [hsub, map_sub, ← hibp0, wickExpectation_invIH_mul, map_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_assoc, wickExpectation_ofCoeff_mul]
        · split_ifs <;> simp
      have hB_Mmat : ∀ i w : Fin (n + m),
          (∑ x : Fin (n + m), B i x * Mmat x w) = dt (B i w) := by
        intro i w
        dsimp only [Mmat]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ u : Fin (n + m),
            (∑ x : Fin (n + m), B i x * ((B⁻¹) x u * dt (B u w))) =
              (if i = u then 1 else 0) * dt (B u w) := by
          intro u
          have hpull : (∑ x : Fin (n + m), B i x * ((B⁻¹) x u * dt (B u w))) =
              (∑ x : Fin (n + m), B i x * (B⁻¹) x u) * dt (B u w) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
          have hm : (∑ x : Fin (n + m), B i x * (B⁻¹) x u) = (B * B⁻¹) i u :=
            Matrix.mul_apply.symm
          rw [hpull, hm, Matrix.mul_nonsing_inv B hBdet, Matrix.one_apply]
        rw [Finset.sum_congr rfl fun u _ ↦ hstep u]
        simp
      have htr_Mmat : (∑ w : Fin (n + m), Mmat w w) =
          ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j := by
        dsimp only [Mmat]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : (B⁻¹) j i = (B⁻¹) i j := hBinv_symm.apply i j
        rw [hsym, mul_comm]
      have hsplit_sub :
          -ofCoeff (halfCoeff A) *
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) * wickExpectation B P (varX w * partialX x g)) =
          (-ofCoeff (halfCoeff A) *
            ∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) *
                (invIH * ∑ i : Fin (n + m), ofCoeff (B i x) *
                  wickExpectation B P (varX i * (varX w * g)))) +
          (ofCoeff (halfCoeff A) *
            ∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) * (if w = x then wickExpectation B P g else 0)) := by
        have hsum_eq :
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) * wickExpectation B P (varX w * partialX x g)) =
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) *
                (invIH * ∑ i : Fin (n + m), ofCoeff (B i x) *
                  wickExpectation B P (varX i * (varX w * g)))) -
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) * (if w = x then wickExpectation B P g else 0)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [hibp_step x w, mul_sub]
        rw [hsum_eq]
        generalize (∑ x : Fin (n + m), ∑ w : Fin (n + m),
          ofCoeff (Mmat x w) *
            (invIH * ∑ i : Fin (n + m), ofCoeff (B i x) *
              wickExpectation B P (varX i * (varX w * g)))) = S₁
        generalize (∑ x : Fin (n + m), ∑ w : Fin (n + m),
          ofCoeff (Mmat x w) * (if w = x then wickExpectation B P g else 0)) = S₂
        ring
      rw [hsplit_sub]
      congr 1
      · have hfirst_sum :
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) *
                (invIH * ∑ i : Fin (n + m), ofCoeff (B i x) *
                  wickExpectation B P (varX i * (varX w * g)))) =
            invIH * ∑ i : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (dt (B i w)) * wickExpectation B P (varX i * (varX w * g)) := by
          trans ∑ w : Fin (n + m), invIH * ∑ i : Fin (n + m),
              ofCoeff (∑ x : Fin (n + m), B i x * Mmat x w) *
                wickExpectation B P (varX i * (varX w * g))
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            trans ∑ x : Fin (n + m), invIH * ∑ i : Fin (n + m),
                ofCoeff (B i x * Mmat x w) * wickExpectation B P (varX i * (varX w * g))
            · refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← mul_assoc, mul_comm (ofCoeff (Mmat x w)) invIH, mul_assoc, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc (ofCoeff (Mmat x w)), ← algebraMap_eq_ofCoeff,
                ← algebraMap_eq_ofCoeff, ← map_mul, mul_comm (Mmat x w), algebraMap_eq_ofCoeff]
            · rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_mul]
              congr 1
              simp only [← algebraMap_eq_ofCoeff, map_sum]
          · rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            rw [hB_Mmat i w]
        rw [hfirst_sum]
        have hrhs_first :
            wickExpectation B P
              (-halfSeries * invIH *
                (∑ i : Fin (n + m), ∑ w : Fin (n + m),
                  ofCoeff (dt (B i w)) * varX i * varX w) * g) =
            -ofCoeff (halfCoeff A) *
              (invIH * ∑ i : Fin (n + m), ∑ w : Fin (n + m),
                ofCoeff (dt (B i w)) * wickExpectation B P (varX i * (varX w * g))) := by
          rw [neg_mul, neg_mul, neg_mul, map_neg, mul_assoc (halfSeries : FormalBRSTSeries A n m),
            mul_assoc (halfSeries : FormalBRSTSeries A n m), halfSeries_def,
            wickExpectation_ofCoeff_mul, neg_mul, mul_assoc (invIH : FormalBRSTSeries A n m),
            wickExpectation_invIH_mul]
          congr 1
          refine congrArg (ofCoeff (halfCoeff A) * ·) (congrArg (invIH * ·) ?_)
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [mul_assoc (ofCoeff (dt (B i w))), mul_assoc (ofCoeff (dt (B i w))),
            wickExpectation_ofCoeff_mul, mul_assoc (varX i)]
        exact hrhs_first.symm
      · have hdiag :
            (∑ x : Fin (n + m), ∑ w : Fin (n + m),
              ofCoeff (Mmat x w) * (if w = x then wickExpectation B P g else 0)) =
            ofCoeff (∑ w : Fin (n + m), Mmat w w) * wickExpectation B P g := by
          have h1 : ∀ x : Fin (n + m),
              (∑ w : Fin (n + m),
                ofCoeff (Mmat x w) * (if w = x then wickExpectation B P g else 0)) =
              ofCoeff (Mmat x x) * wickExpectation B P g := by
            intro x
            rw [Finset.sum_eq_single x]
            · simp
            · intro w _ hne; simp [hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
          rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.sum_mul]
          congr 1
          simp only [← algebraMap_eq_ofCoeff, map_sum]
        rw [hdiag, htr_Mmat, ← mul_assoc, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff,
          ← map_mul, algebraMap_eq_ofCoeff]
  · have hg0 : wickExpectation B P g = 0 := by
      dsimp only [g]
      rw [wickExpectation_prod_varX hB P s]
      simp [hEv]
    rw [hg0, map_zero, mul_zero, add_zero]
    symm
    rw [neg_mul, neg_mul, neg_mul, map_neg, neg_eq_zero, mul_assoc, mul_assoc, halfSeries_def,
      wickExpectation_ofCoeff_mul, wickExpectation_invIH_mul, Finset.sum_mul, map_sum]
    have hsum0 : (∑ i : Fin (n + m),
        wickExpectation B P
          ((∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) * g)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      let s2 : Fin (N + 2) → Fin (n + m) :=
        Fin.cons (α := fun _ ↦ Fin (n + m)) i (Fin.cons (α := fun _ ↦ Fin (n + m)) j s)
      have hs2 : varX i * (varX j * g) =
          (List.ofFn fun k : Fin (N + 2) ↦ (varX (s2 k) : FormalBRSTSeries A n m)).prod := by
        dsimp only [s2, g]
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
        rfl
      have hNot2 : ¬Even (N + 2) := fun ⟨q, hq⟩ ↦ hEv ⟨q - 1, by omega⟩
      rw [mul_assoc (ofCoeff (dt (B i j))), mul_assoc (ofCoeff (dt (B i j))),
        wickExpectation_ofCoeff_mul, mul_assoc (varX i), hs2, wickExpectation_prod_varX hB P s2]
      simp [hNot2]
    rw [hsum0, mul_zero, mul_zero]

omit [Algebra ℂ A] in
private theorem ghostCBarProd_update (b : Fin m) :
    ∀ {K : ℕ} (t : Fin (K + 1) → Fin m) (j : Fin (K + 1)),
      (ghostCBarProd (Function.update t j b) : GhostAlgebra A m) =
        (-1 : A) ^ (j : ℕ) • (ghostCBar b * ghostCBarProd (t ∘ j.succAbove))
  | 0, t, j => by
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    rw [ghostCBarProd_succ]
    have htail : Function.update t 0 b ∘ Fin.succ = t ∘ (0 : Fin 1).succAbove := by
      ext x; exact Fin.elim0 x
    rw [htail]
    simp
  | K + 1, t, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [ghostCBarProd_succ]
      have h0 : Function.update t 0 b 0 = b := Function.update_self 0 b t
      have htail : Function.update t 0 b ∘ Fin.succ = t ∘ (0 : Fin (K + 2)).succAbove := by
        ext x
        simp [Function.comp_apply]
      rw [h0, htail]
      simp
    · rw [ghostCBarProd_succ]
      have h0 : Function.update t j'.succ b 0 = t 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j').symm _ _
      have htail : Function.update t j'.succ b ∘ Fin.succ =
          Function.update (t ∘ Fin.succ) j' b := by
        ext x
        by_cases hx : x = j'
        · subst hx; simp
        · have hxs : x.succ ≠ j'.succ := fun h ↦ hx (Fin.succ_injective _ h)
          simp [Function.update_of_ne hx, Function.update_of_ne hxs]
      rw [h0, htail, ghostCBarProd_update b (t ∘ Fin.succ) j', mul_smul_comm]
      have hanti : (ghostCBar (t 0) : GhostAlgebra A m) * ghostCBar b =
          -(ghostCBar b * ghostCBar (t 0)) :=
        anticommute_of_mem_ghostParity_one (ghostCBar_mem_parity_one _)
          (ghostCBar_mem_parity_one _)
      have hrest : (ghostCBar (t 0) : GhostAlgebra A m) *
          ghostCBarProd ((t ∘ Fin.succ) ∘ j'.succAbove) =
          ghostCBarProd (t ∘ j'.succ.succAbove) := by
        rw [ghostCBarProd_succ]
        have hz : j'.succ.succAbove 0 = 0 := by ext; simp [Fin.succAbove]
        have htl : (t ∘ j'.succ.succAbove) ∘ Fin.succ = (t ∘ Fin.succ) ∘ j'.succAbove := by
          ext x
          simp only [Function.comp_apply, Fin.succ_succAbove_succ]
        rw [Function.comp_apply, hz, htl]
      calc ((-1 : A) ^ (j' : ℕ) •
            ((ghostCBar (t 0) : GhostAlgebra A m) *
              (ghostCBar b * ghostCBarProd ((t ∘ Fin.succ) ∘ j'.succAbove))))
          = (-1 : A) ^ (j' : ℕ) •
              (((ghostCBar (t 0) : GhostAlgebra A m) * ghostCBar b) *
                ghostCBarProd ((t ∘ Fin.succ) ∘ j'.succAbove)) := by rw [mul_assoc]
        _ = -((-1 : A) ^ (j' : ℕ) •
              ((ghostCBar b : GhostAlgebra A m) * ghostCBarProd (t ∘ j'.succ.succAbove))) := by
              rw [hanti, neg_mul, mul_assoc, hrest, smul_neg]
        _ = (-1 : A) ^ (j'.succ : ℕ) •
              ((ghostCBar b : GhostAlgebra A m) * ghostCBarProd (t ∘ j'.succ.succAbove)) := by
              rw [Fin.val_succ, pow_succ', neg_one_mul, neg_smul]

omit [Algebra ℂ A] in
private theorem ghostDeriv_ghostCProd_eq_zero {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) :
    ∀ {M : ℕ} (s : Fin M → Fin m), ghostDeriv dt (ghostCProd s : GhostAlgebra A m) = 0
  | 0, _ => by simp [ghostCProd_zero]
  | M + 1, s => by
    rw [ghostCProd_succ, ghostDeriv_mul, ghostDeriv_ghostC,
      ghostDeriv_ghostCProd_eq_zero dt (s ∘ Fin.succ), zero_mul, mul_zero, add_zero]

omit [Algebra ℂ A] in
private theorem ghostDeriv_ghostCBarProd_eq_zero {R : Type*} [CommRing R] [Algebra R A]
    (dt : Derivation R A A) :
    ∀ {M : ℕ} (t : Fin M → Fin m), ghostDeriv dt (ghostCBarProd t : GhostAlgebra A m) = 0
  | 0, _ => by simp [ghostCBarProd_zero]
  | M + 1, t => by
    rw [ghostCBarProd_succ, ghostDeriv_mul, ghostDeriv_ghostCBar,
      ghostDeriv_ghostCBarProd_eq_zero dt (t ∘ Fin.succ), zero_mul, mul_zero, add_zero]

omit [Algebra ℂ A] in
/-- Reindexed minor determinant formula $\det G = \sum_\sigma \mathrm{sign}(\sigma)
\prod_j (P^{-1})_{t_j, s_{\sigma(j)}}$. -/
private theorem ghostMinor_det_eq_sum_perm_right (P : Matrix (Fin m) (Fin m) A) {M : ℕ}
    (s t : Fin M → Fin m) :
    (ghostMinor P s t).det =
      ∑ σ : Equiv.Perm (Fin M), Equiv.Perm.sign σ • ∏ j : Fin M, (P⁻¹) (t j) (s (σ j)) := by
  rw [ghostMinor_det_eq_sum_perm]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin M))) _ _ fun σ ↦ ?_
  change Equiv.Perm.sign σ • (∏ i : Fin M, (P⁻¹) (t (σ i)) (s i)) =
    Equiv.Perm.sign σ⁻¹ • (∏ j : Fin M, (P⁻¹) (t j) (s (σ⁻¹ j)))
  rw [Equiv.Perm.sign_inv]
  congr 1
  symm
  refine Fintype.prod_equiv σ⁻¹ _ _ fun i ↦ ?_
  simp

/-- Fermionic variational formula for ordered Grassmann products
`ghostCProd s * ghostCBarProd t`. -/
private theorem deriv_ghostWick_ordered (dt : Derivation ℂ A A)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    {M₁ M₂ : ℕ} (s : Fin M₁ → Fin m) (t : Fin M₂ → Fin m) :
    dt (ghostWick P (ghostCProd s * ghostCBarProd t)) =
      (∑ a : Fin m, ∑ b : Fin m,
        dt (P a b) * ghostWick P (ghostC a * ghostCBar b * (ghostCProd s * ghostCBarProd t))) -
      (∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) *
        ghostWick P (ghostCProd s * ghostCBarProd t) := by
  by_cases hM : M₁ = M₂
  · subst hM
    cases M₁ with
    | zero =>
      simp only [ghostCProd_zero, ghostCBarProd_zero, mul_one, ghostWick_one,
        Derivation.map_one_eq_zero, ghostWick_ghostC_mul_ghostCBar]
      symm
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
    | succ K =>
      let Nmat : Fin m → Fin m → A := fun x b ↦ ∑ a : Fin m, (P⁻¹) x a * dt (P a b)
      have hstep1 : dt (ghostWick P (ghostCProd s * ghostCBarProd t)) =
          -∑ j : Fin (K + 1), ∑ b : Fin m,
            Nmat (t j) b *
              ghostWick P (ghostCProd s * ghostCBarProd (Function.update t j b)) := by
        rw [ghostWick_ghostCProd_mul_ghostCBarProd, ghostMinor_det_eq_sum_perm_right,
          Derivation.leibniz, deriv_ghostSign_eq_zero, smul_zero, add_zero, smul_eq_mul, map_sum]
        have hσ_deriv : ∀ σ : Equiv.Perm (Fin (K + 1)),
            dt (Equiv.Perm.sign σ • ∏ j : Fin (K + 1), (P⁻¹) (t j) (s (σ j))) =
              -∑ j : Fin (K + 1), ∑ b : Fin m,
                Nmat (t j) b *
                  (Equiv.Perm.sign σ •
                    ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (σ k))) := by
          intro σ
          simp only [Units.smul_def, map_zsmul]
          rw [derivation_finset_prod]
          have hinner : ∀ j : Fin (K + 1),
              dt ((P⁻¹) (t j) (s (σ j))) *
                (∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k))) =
              -∑ b : Fin m, Nmat (t j) b *
                ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (σ k)) := by
            intro j
            rw [deriv_nonsing_inv_apply dt hPdet (t j) (s (σ j)), neg_mul]
            congr 1
            have hswap_sum :
                (∑ i : Fin m, ∑ b : Fin m,
                  (P⁻¹) (t j) i * dt (P i b) * (P⁻¹) b (s (σ j))) *
                  (∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k))) =
                ∑ b : Fin m, (∑ i : Fin m,
                  (P⁻¹) (t j) i * dt (P i b) * (P⁻¹) b (s (σ j))) *
                  (∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k))) := by
              generalize (fun i b : Fin m ↦
                (P⁻¹) (t j) i * dt (P i b) * (P⁻¹) b (s (σ j))) = F
              generalize (∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k))) = c
              rw [Finset.sum_comm, Finset.sum_mul]
            rw [hswap_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hprod_upd : (∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (σ k))) =
                (P⁻¹) b (s (σ j)) * ∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k)) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun k hk ↦ ?_
              rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            rw [hprod_upd]
            dsimp only [Nmat]
            generalize ((P⁻¹) b (s (σ j))) = x
            generalize (∏ k ∈ Finset.univ.erase j, (P⁻¹) (t k) (s (σ k))) = y
            have hl : (∑ i : Fin m, (P⁻¹) (t j) i * dt (P i b) * x) * y =
                ∑ a : Fin m, ((P⁻¹) (t j) a * dt (P a b) * x) * y := Finset.sum_mul _ _ _
            have hr : (∑ a : Fin m, (P⁻¹) (t j) a * dt (P a b)) * (x * y) =
                ∑ a : Fin m, ((P⁻¹) (t j) a * dt (P a b)) * (x * y) := Finset.sum_mul _ _ _
            rw [hl, hr]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_neg_distrib, zsmul_neg]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [zsmul_eq_mul, zsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl fun σ _ ↦ hσ_deriv σ, Finset.sum_neg_distrib, mul_neg]
        congr 1
        simp only [ghostWick_ghostCProd_mul_ghostCBarProd, ghostMinor_det_eq_sum_perm_right]
        rw [Finset.mul_sum]
        calc (∑ x : Equiv.Perm (Fin (K + 1)), ghostSign A (K + 1) *
                ∑ j : Fin (K + 1), ∑ b : Fin m,
                  Nmat (t j) b *
                    (Equiv.Perm.sign x •
                      ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (x k))))
            = ∑ x : Equiv.Perm (Fin (K + 1)), ∑ j : Fin (K + 1), ∑ b : Fin m,
                Nmat (t j) b *
                  (ghostSign A (K + 1) *
                    (Equiv.Perm.sign x •
                      ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (x k)))) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ = ∑ j : Fin (K + 1), ∑ x : Equiv.Perm (Fin (K + 1)), ∑ b : Fin m,
                Nmat (t j) b *
                  (ghostSign A (K + 1) *
                    (Equiv.Perm.sign x •
                      ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (x k)))) :=
              Finset.sum_comm
          _ = ∑ j : Fin (K + 1), ∑ b : Fin m,
                Nmat (t j) b *
                  (ghostSign A (K + 1) *
                    ∑ x : Equiv.Perm (Fin (K + 1)),
                      Equiv.Perm.sign x •
                        ∏ k : Fin (K + 1), (P⁻¹) (Function.update t j b k) (s (x k))) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
      let u0 : GhostAlgebra A m := ghostCProd s * ghostCBarProd t
      have hstep2 :
          (∑ j : Fin (K + 1), ∑ b : Fin m,
            Nmat (t j) b *
              ghostWick P (ghostCProd s * ghostCBarProd (Function.update t j b))) =
          ∑ x : Fin m, ∑ b : Fin m,
            Nmat x b * ghostWick P (ghostCBar b * ghostContractCBar x u0) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcon : ∀ x : Fin m,
            ghostWick P (ghostCBar b * ghostContractCBar x u0) =
              ∑ j : Fin (K + 1),
                if t j = x then
                  ghostWick P (ghostCProd s * ghostCBarProd (Function.update t j b))
                else 0 := by
          intro x
          dsimp only [u0]
          rw [ghostContractCBar_mul, ghostContractCBar_ghostCProd, zero_mul, zero_add,
            ghostInvolute_ghostCProd, ghostContractCBar_ghostCBarProd, smul_mul_assoc,
            mul_smul_comm, ← mul_assoc (ghostCBar b), ghostCBar_mul_ghostCProd b s,
            smul_mul_assoc, smul_smul]
          have hsign2 : (-1 : A) ^ (K + 1) * (-1 : A) ^ (K + 1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]
            norm_num
          rw [hsign2, one_smul, mul_assoc, Finset.mul_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with htj
          · rw [mul_smul_comm ((-1 : A) ^ (j : ℕ)) (ghostCBar b), ← ghostCBarProd_update b t j]
          · simp
        have hrhs_b :
            (∑ x : Fin m, Nmat x b * ghostWick P (ghostCBar b * ghostContractCBar x u0)) =
            ∑ x : Fin m, ∑ j : Fin (K + 1),
              Nmat x b *
                if t j = x then
                  ghostWick P (ghostCProd s * ghostCBarProd (Function.update t j b))
                else 0 :=
          Finset.sum_congr rfl fun x _ ↦ by rw [hcon x, Finset.mul_sum]
        rw [hrhs_b]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        symm
        rw [Finset.sum_eq_single (t j)]
        · simp
        · intro x _ hne
          have htj : t j ≠ x := Ne.symm hne
          simp [htj]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hstep1, hstep2]
      have hward_step : ∀ x b : Fin m,
          ghostWick P (ghostCBar b * ghostContractCBar x u0) =
            (if b = x then ghostWick P u0 else 0) -
              ∑ c : Fin m, P c x * ghostWick P (ghostC c * ghostCBar b * u0) := by
        intro x b
        have hleib := ghostContractCBar_mul x (ghostCBar b) u0
        rw [ghostContractCBar_ghostCBar, ghostInvolute_ghostCBar, neg_mul] at hleib
        have hrel : ghostCBar b * ghostContractCBar x u0 =
            (if b = x then u0 else 0) - ghostContractCBar x (ghostCBar b * u0) := by
          have h1 : (if b = x then (1 : GhostAlgebra A m) else 0) * u0 =
              if b = x then u0 else 0 := by split_ifs <;> simp
          rw [h1] at hleib
          calc ghostCBar b * ghostContractCBar x u0
              = (if b = x then u0 else 0) -
                  ((if b = x then u0 else 0) + -(ghostCBar b * ghostContractCBar x u0)) := by abel
            _ = (if b = x then u0 else 0) - ghostContractCBar x (ghostCBar b * u0) := by
                rw [← hleib]
        rw [hrel, map_sub, ghostWick_ghostContractCBar hPdet x (ghostCBar b * u0)]
        congr 1
        · split_ifs <;> simp
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [mul_assoc (ghostC c)]
      have hP_Nmat : ∀ c b : Fin m,
          (∑ x : Fin m, P c x * Nmat x b) = dt (P c b) := by
        intro c b
        dsimp only [Nmat]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ a : Fin m,
            (∑ x : Fin m, P c x * ((P⁻¹) x a * dt (P a b))) =
              (if c = a then 1 else 0) * dt (P a b) := by
          intro a
          have hpull : (∑ x : Fin m, P c x * ((P⁻¹) x a * dt (P a b))) =
              (∑ x : Fin m, P c x * (P⁻¹) x a) * dt (P a b) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
          have hm : (∑ x : Fin m, P c x * (P⁻¹) x a) = (P * P⁻¹) c a :=
            Matrix.mul_apply.symm
          rw [hpull, hm, Matrix.mul_nonsing_inv P hPdet, Matrix.one_apply]
        rw [Finset.sum_congr rfl fun a _ ↦ hstep a]
        simp
      rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hward_step x b]]
      simp only [mul_sub, Finset.sum_sub_distrib, neg_sub]
      congr 1
      · trans ∑ b : Fin m, ∑ c : Fin m,
            (∑ x : Fin m, P c x * Nmat x b) * ghostWick P (ghostC c * ghostCBar b * u0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hP_Nmat c b]
      · have hdiag : (∑ x : Fin m, ∑ b : Fin m,
            Nmat x b * (if b = x then ghostWick P u0 else 0)) =
            (∑ x : Fin m, Nmat x x) * ghostWick P u0 := by
          have h1 : ∀ x : Fin m,
              (∑ b : Fin m, Nmat x b * (if b = x then ghostWick P u0 else 0)) =
                Nmat x x * ghostWick P u0 := by
            intro x
            rw [Finset.sum_eq_single x]
            · simp
            · intro b _ hne; simp [hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
          rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.sum_mul]
        rw [hdiag]
        congr 1
        dsimp only [Nmat]
        exact Finset.sum_comm
  · have hu0 : ghostWick P (ghostCProd s * ghostCBarProd t) = 0 :=
      ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P hM s t
    rw [hu0, map_zero, mul_zero, sub_zero]
    symm
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    let s' : Fin (M₁ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) a s
    let t' : Fin (M₂ + 1) → Fin m := Fin.cons (α := fun _ ↦ Fin m) b t
    have hord : ((ghostC a * ghostCBar b) * (ghostCProd s * ghostCBarProd t) :
        GhostAlgebra A m) = (-1 : A) ^ M₁ • (ghostCProd s' * ghostCBarProd t') := by
      calc ((ghostC a * ghostCBar b) * (ghostCProd s * ghostCBarProd t) : GhostAlgebra A m)
          = ghostC a * ((ghostCBar b * ghostCProd s) * ghostCBarProd t) := by
              simp only [mul_assoc]
        _ = (-1 : A) ^ M₁ • (ghostC a * (ghostCProd s * (ghostCBar b * ghostCBarProd t))) := by
              rw [ghostCBar_mul_ghostCProd b s, smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = (-1 : A) ^ M₁ • (ghostCProd s' * ghostCBarProd t') := by
              dsimp only [s', t']
              rw [ghostCProd_succ, ghostCBarProd_succ]
              have hs_tail : Fin.cons (α := fun _ ↦ Fin m) a s ∘ Fin.succ = s := by ext x; rfl
              have ht_tail : Fin.cons (α := fun _ ↦ Fin m) b t ∘ Fin.succ = t := by ext x; rfl
              rw [hs_tail, ht_tail]
              simp only [Fin.cons_zero, mul_assoc]
    have hne1 : M₁ + 1 ≠ M₂ + 1 := fun heq ↦ hM (by omega)
    rw [hord, map_smul, ghostWick_ghostCProd_mul_ghostCBarProd_of_ne P hne1, smul_zero, mul_zero]

/-- Fermionic variational formula for arbitrary $u \in \bigwedge^* A\{c, \bar{c}\}$. -/
theorem deriv_ghostWick (dt : Derivation ℂ A A)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det) (u : GhostAlgebra A m) :
    dt (ghostWick P u) =
      ghostWick P (ghostDeriv dt u) +
      (∑ a : Fin m, ∑ b : Fin m, dt (P a b) * ghostWick P (ghostC a * ghostCBar b * u)) -
      (∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) * ghostWick P u := by
  let lhsMap : GhostAlgebra A m →ₗ[A] A :=
    { toFun := fun v ↦ dt (ghostWick P v) - ghostWick P (ghostDeriv dt v)
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun r x ↦ by
        have hgd : ghostDeriv dt (r • x) = dt r • x + r • ghostDeriv dt x := by
          rw [Algebra.smul_def, ghostDeriv_mul, ghostDeriv_algebraMap, ← Algebra.smul_def,
            ← Algebra.smul_def]
        rw [map_smul, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hgd,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  let rhsMap : GhostAlgebra A m →ₗ[A] A :=
    (∑ a : Fin m, ∑ b : Fin m,
      dt (P a b) • (ghostWick P).comp (LinearMap.mulLeft A (ghostC a * ghostCBar b))) -
    (∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) • ghostWick P
  suffices hlin : lhsMap u = rhsMap u by
    dsimp only [lhsMap, rhsMap] at hlin
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul] at hlin
    calc dt (ghostWick P u)
        = ghostWick P (ghostDeriv dt u) + (dt (ghostWick P u) - ghostWick P (ghostDeriv dt u)) :=
            by abel
      _ = _ := by rw [hlin]; abel
  have hu_mem := mem_ghostOrderedSpan u
  rw [ghostOrderedSpan_def] at hu_mem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_mem
  · rintro w ⟨M₁, M₂, s, t, rfl⟩
    dsimp only [lhsMap, rhsMap]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    rw [ghostDeriv_mul, ghostDeriv_ghostCProd_eq_zero, ghostDeriv_ghostCBarProd_eq_zero,
      zero_mul, mul_zero, add_zero, map_zero, sub_zero]
    exact deriv_ghostWick_ordered dt hPdet s t
  · simp
  · intro x y _ _ hx hy; rw [map_add, map_add, hx, hy]
  · intro r x _ hx; rw [map_smul, map_smul, hx]

private theorem wickExpectation_monomial_h_mul_local (B : Matrix (Fin (n + m)) (Fin (n + m)) A)
    (P : Matrix (Fin m) (Fin m) A) (α : ℤ) (f : FormalBRSTSeries A n m) :
    wickExpectation B P (monomial (α, 0) 1 * f) =
      laurentMonomial α 1 * wickExpectation B P f := by
  induction α using Int.induction_on with
  | zero =>
    have h0 : (monomial (0, 0) 1 : FormalBRSTSeries A n m) = 1 := rfl
    have hl0 : (laurentMonomial 0 (1 : A) : LaurentPowerSeries A) = 1 := by
      rw [laurentMonomial_zero_eq_ofCoeff, ← one_eq_ofCoeff_one]
    rw [h0, hl0, one_mul, one_mul]
  | succ k ih =>
    have hstep1 : (monomial ((k : ℤ) + 1, 0) 1 : FormalBRSTSeries A n m) =
        varH * monomial (k, 0) 1 := by
      rw [varH_def, monomial_mul_monomial, mul_one]
      congr 1; ext <;> [ (dsimp; omega); simp ]
    have hstep2 : (laurentMonomial ((k : ℤ) + 1) (1 : A) : LaurentPowerSeries A) =
        varH * laurentMonomial k 1 := by
      have hv : (varH : LaurentPowerSeries A) = laurentMonomial 1 (1 : A) := by
        rw [varH_def, laurentMonomial_def, map_one]
      rw [hv, laurentMonomial_mul, mul_one]
      congr 1; omega
    rw [hstep1, mul_assoc, wickExpectation_varH_mul, ih, hstep2, mul_assoc]
  | pred k ih =>
    have hstep1 : (monomial (-(k : ℤ) - 1, 0) 1 : FormalBRSTSeries A n m) =
        varHInv * monomial (-(k : ℤ), 0) 1 := by
      rw [varHInv_def, monomial_mul_monomial, mul_one]
      congr 1; ext <;> [ (dsimp; omega); simp ]
    have hstep2 : (laurentMonomial (-(k : ℤ) - 1) (1 : A) : LaurentPowerSeries A) =
        varHInv * laurentMonomial (-(k : ℤ)) 1 := by
      have hv : (varHInv : LaurentPowerSeries A) = laurentMonomial (-1) (1 : A) := by
        rw [varHInv_def, laurentMonomial_def, map_one]
      rw [hv, laurentMonomial_mul, mul_one]
      congr 1; omega
    rw [hstep1, mul_assoc, wickExpectation_varHInv_mul, ih, hstep2, mul_assoc]

/-- **Proposition 4.17** (`deformation of expectation`, general $\mathbb{C}$-derivation form):
For any $\mathbb{C}$-derivation $\partial_t : A \to A$, symmetric invertible matrix $B$,
invertible matrix $P$, and $\theta \in R$,
$$\frac{\partial}{\partial t}\langle \theta \rangle_{B, P} =
  \left\langle \frac{\partial}{\partial t}\theta
    - \frac{1}{2ih}\sum_{i, j} (\partial_t B_{ij}) X^i X^j \theta
    + \sum_{a, b} c^a \bar{c}_b (\partial_t P_a^b) \theta \right\rangle_{B, P}
  + \left(\frac{1}{2}\sum_{i, j} (\partial_t B_{ij})(B^{-1})^{ij}
    - \sum_{a, b} (P^{-1})^a_b \partial_t P_a^b\right)\langle \theta \rangle_{B, P}.$$ -/
theorem seriesDeriv_wickExpectation (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    (θ : FormalBRSTSeries A n m) :
    seriesDeriv dt (wickExpectation B P θ) =
      wickExpectation B P
        (seriesDeriv dt θ
          - halfSeries * invIH *
              (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) * θ
          + (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b))) * θ) +
      ofCoeff
        (halfCoeff A *
          (∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j) -
          ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)) *
        wickExpectation B P θ := by
  let qBos : FormalBRSTSeries A n m :=
    -halfSeries * invIH *
      ∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j
  let qFerm : FormalBRSTSeries A n m :=
    ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b))
  let trB : A := halfCoeff A * ∑ i : Fin (n + m), ∑ j : Fin (n + m), dt (B i j) * (B⁻¹) i j
  let trP : A := ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * dt (P a b)
  let Φ₁ : FormalBRSTSeries A n m →+ LaurentPowerSeries A :=
    (seriesDeriv dt).toAddMonoidHom.comp (wickExpectation B P).toAddMonoidHom
  let Φ₂ : FormalBRSTSeries A n m →+ LaurentPowerSeries A :=
    { toFun := fun r ↦
        wickExpectation B P (seriesDeriv dt r + qBos * r + qFerm * r) +
          ofCoeff (trB - trP) * wickExpectation B P r
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by
        have harg : seriesDeriv dt (r₁ + r₂) + qBos * (r₁ + r₂) + qFerm * (r₁ + r₂) =
            (seriesDeriv dt r₁ + qBos * r₁ + qFerm * r₁) +
              (seriesDeriv dt r₂ + qBos * r₂ + qFerm * r₂) := by
          rw [map_add, mul_add, mul_add]; abel
        rw [harg, (wickExpectation B P).map_add r₁ r₂, mul_add]
        simp only [map_add]
        abel }
  have hrhs_eq : Φ₂ θ =
      wickExpectation B P
        (seriesDeriv dt θ
          - halfSeries * invIH *
              (∑ i : Fin (n + m), ∑ j : Fin (n + m), ofCoeff (dt (B i j)) * varX i * varX j) * θ
          + (∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b))) * θ) +
      ofCoeff (trB - trP) * wickExpectation B P θ := by
    dsimp only [Φ₂, qBos, qFerm, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 2
    simp only [neg_mul]
    abel
  rw [← hrhs_eq]
  change Φ₁ θ = Φ₂ θ
  let sShift : ℤ := -(min 0 (min (minDeg qBos) (minDeg qFerm)))
  refine eq_of_monomial_laurent Φ₁ Φ₂ sShift
    (fun γ {r} hr ↦ ?_) (fun γ {r} hr ↦ ?_) (fun idx u ↦ ?_) θ
  · dsimp only [Φ₁, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    have hr' : r ∈ filtrationSubmodule (2 * γ + 1) :=
      filtrationSubmodule_antitone (by omega) hr
    have hw : wickExpectation B P r ∈ filtrationSubmodule (2 * γ + 1) :=
      wickExpectation_mem_filtrationSubmodule B P hr'
    exact laurentCoeff_eq_zero_of_mem_filtrationSubmodule
      (seriesDeriv_mem_filtrationSubmodule dt hw)
  · dsimp only [Φ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hr' : r ∈ filtrationSubmodule (2 * γ + 1) :=
      filtrationSubmodule_antitone (by omega) hr
    have hd : seriesDeriv dt r ∈ filtrationSubmodule (2 * γ + 1) :=
      seriesDeriv_mem_filtrationSubmodule dt hr'
    have hqb : qBos * r ∈ filtrationSubmodule (2 * γ + 1) :=
      filtrationSubmodule_antitone (by omega)
        (mul_mem_filtrationSubmodule (self_mem_filtrationSubmodule_minDeg qBos) hr)
    have hqf : qFerm * r ∈ filtrationSubmodule (2 * γ + 1) :=
      filtrationSubmodule_antitone (by omega)
        (mul_mem_filtrationSubmodule (self_mem_filtrationSubmodule_minDeg qFerm) hr)
    have hsum_mem := (filtrationSubmodule (2 * γ + 1)).add_mem
      ((filtrationSubmodule (2 * γ + 1)).add_mem hd hqb) hqf
    have hc_mem : (ofCoeff (trB - trP) : LaurentPowerSeries A) ∈ filtrationSubmodule 0 := by
      rw [mem_filtrationSubmodule_iff]
      intro j hj
      have hj0 : j = (0, 0) := by
        by_contra hne0
        exact hj (ofCoeff_coeff_of_ne hne0 _)
      subst hj0; simp [bosonDeg_eq_two_mul_add_length]
    have hmul_mem : ofCoeff (trB - trP) * wickExpectation B P r ∈
        filtrationSubmodule (2 * γ + 1) := by
      simpa using mul_mem_filtrationSubmodule hc_mem
        (wickExpectation_mem_filtrationSubmodule B P hr')
    rw [laurentCoeff_add,
      laurentCoeff_wickExpectation_eq_zero_of_mem_filtrationSubmodule B P hsum_mem,
      laurentCoeff_eq_zero_of_mem_filtrationSubmodule hmul_mem, add_zero]
  · dsimp only [Φ₁, Φ₂, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rcases idx with ⟨α, β⟩
    let s := finsuppCoords β
    let g := (List.ofFn fun l : Fin (finsuppList β).length ↦
      (varX (s l) : FormalBRSTSeries A n m)).prod
    have hg_eq : g = monomial (0, β) 1 := by
      dsimp only [g]
      rw [prod_varX_eq_monomial s, coordsToFinsupp_finsuppCoords]
    have hmon_decomp : (monomial (α, β) u : FormalBRSTSeries A n m) =
        (monomial (α, 0) 1 * g) * ofGhost u := by
      rw [hg_eq, ofGhost_def, monomial_mul_monomial, monomial_mul_monomial, mul_one, one_mul]
      congr 1; ext <;> simp
    have hhm_bos : IsPureBosonic (monomial (α, 0) 1 : FormalBRSTSeries A n m) := by
      rw [isPureBosonic_iff]
      intro j
      by_cases h : j = (α, 0)
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩
    have hg_bos : IsPureBosonic g := by
      rw [hg_eq, isPureBosonic_iff]
      intro j
      by_cases h : j = (0, β)
      · subst h; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [monomial_coeff_of_ne h]⟩
    have hqBos_bos : IsPureBosonic qBos := by
      dsimp only [qBos]
      have h1 : IsPureBosonic (-halfSeries * invIH : FormalBRSTSeries A n m) := by
        have hnh : (-halfSeries : FormalBRSTSeries A n m) = ofCoeff (-halfCoeff A) := by
          rw [halfSeries_def, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, map_neg]
        have hni : (invIH : FormalBRSTSeries A n m) = ofCoeff (-iCoeff A) * varHInv := by
          rw [← neg_neg (invIH : FormalBRSTSeries A n m), neg_invIH, iOverH_def, iSeries_def,
            ← neg_mul, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, map_neg]
        rw [hnh, hni]
        exact isPureBosonic_mul (isPureBosonic_ofCoeff _)
          (isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv)
      have hsum_bos : ∀ S : Finset (Fin (n + m)),
          IsPureBosonic (∑ i ∈ S, ∑ j : Fin (n + m),
            (ofCoeff (dt (B i j)) * varX i * varX j : FormalBRSTSeries A n m)) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty =>
          have hz0 : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
            rw [← algebraMap_eq_ofCoeff, map_zero]
          rw [Finset.sum_empty, hz0]
          exact isPureBosonic_ofCoeff 0
        | insert i S hi ihS =>
          rw [Finset.sum_insert hi]
          have hsum_j : ∀ T : Finset (Fin (n + m)),
              IsPureBosonic (∑ j ∈ T,
                (ofCoeff (dt (B i j)) * varX i * varX j : FormalBRSTSeries A n m)) := by
            intro T
            induction T using Finset.induction_on with
            | empty =>
              have hz0 : (0 : FormalBRSTSeries A n m) = ofCoeff (0 : A) := by
                rw [← algebraMap_eq_ofCoeff, map_zero]
              rw [Finset.sum_empty, hz0]
              exact isPureBosonic_ofCoeff 0
            | insert j T hj ihT =>
              rw [Finset.sum_insert hj]
              exact isPureBosonic_add
                (isPureBosonic_mul
                  (isPureBosonic_mul (isPureBosonic_ofCoeff _) (isPureBosonic_varX i))
                  (isPureBosonic_varX j)) ihT
          exact isPureBosonic_add (hsum_j Finset.univ) ihS
      exact isPureBosonic_mul h1 (hsum_bos Finset.univ)
    have hwick_mon : wickExpectation B P (monomial (α, β) u) =
        laurentMonomial α 1 * wickExpectation B P g * ofCoeff (ghostWick P u) := by
      rw [hmon_decomp, wickExpectation_mul_ofGhost B P (isPureBosonic_mul hhm_bos hg_bos) u,
        wickExpectation_monomial_h_mul_local, wickExpectation_ofGhost]
    have hdl_zero : seriesDeriv dt (laurentMonomial α (1 : A)) = 0 := by
      rw [seriesDeriv_laurentMonomial, Derivation.map_one_eq_zero]
      simp [laurentMonomial_def]
    have hlhs : seriesDeriv dt (wickExpectation B P (monomial (α, β) u)) =
        laurentMonomial α 1 * seriesDeriv dt (wickExpectation B P g) *
          ofCoeff (ghostWick P u) +
        laurentMonomial α 1 * wickExpectation B P g *
          ofCoeff (dt (ghostWick P u)) := by
      rw [hwick_mon, seriesDeriv_mul, seriesDeriv_mul, hdl_zero, zero_mul, zero_add,
        seriesDeriv_ofCoeff]
    have hd_mon : wickExpectation B P (seriesDeriv dt (monomial (α, β) u)) =
        laurentMonomial α 1 * wickExpectation B P g *
          ofCoeff (ghostWick P (ghostDeriv dt u)) := by
      rw [seriesDeriv_monomial]
      have hm2 : (monomial (α, β) (ghostDeriv dt u) : FormalBRSTSeries A n m) =
          (monomial (α, 0) 1 * g) * ofGhost (ghostDeriv dt u) := by
        rw [hg_eq, ofGhost_def, monomial_mul_monomial, monomial_mul_monomial, mul_one, one_mul]
        congr 1; ext <;> simp
      rw [hm2, wickExpectation_mul_ofGhost B P (isPureBosonic_mul hhm_bos hg_bos),
        wickExpectation_monomial_h_mul_local, wickExpectation_ofGhost]
    have hqb_mon : wickExpectation B P (qBos * monomial (α, β) u) =
        laurentMonomial α 1 * wickExpectation B P (qBos * g) * ofCoeff (ghostWick P u) := by
      have hcomm_h : Commute qBos (monomial (α, 0) 1) :=
        (commute_of_mem_paritySubmodule_zero
          (isPureBosonic_mem_paritySubmodule_zero hhm_bos) qBos).symm
      have heq_b : qBos * monomial (α, β) u = (monomial (α, 0) 1 * (qBos * g)) * ofGhost u := by
        rw [hmon_decomp, ← mul_assoc qBos, ← mul_assoc qBos, hcomm_h.eq,
          mul_assoc (monomial (α, 0) 1) qBos g, ← mul_assoc]
      rw [heq_b,
        wickExpectation_mul_ofGhost B P
          (isPureBosonic_mul hhm_bos (isPureBosonic_mul hqBos_bos hg_bos)) u,
        wickExpectation_monomial_h_mul_local, wickExpectation_ofGhost]
    have hqf_mon : wickExpectation B P (qFerm * monomial (α, β) u) =
        laurentMonomial α 1 * wickExpectation B P g *
          ofCoeff (∑ a : Fin m, ∑ b : Fin m,
            dt (P a b) * ghostWick P (ghostC a * ghostCBar b * u)) := by
      let qGhost : GhostAlgebra A m :=
        ∑ a : Fin m, ∑ b : Fin m, dt (P a b) • (ghostC a * ghostCBar b)
      have hqFerm_eq : qFerm = ofGhost qGhost := by
        dsimp only [qFerm, qGhost]
        have hsum1 : ∀ S : Finset (Fin m),
            (∑ a ∈ S, ∑ b : Fin m,
              (varC a * varCBar b * ofCoeff (dt (P a b)) : FormalBRSTSeries A n m)) =
            ofGhost (∑ a ∈ S, ∑ b : Fin m, dt (P a b) • (ghostC a * ghostCBar b)) := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp [ofGhost_def]
          | insert a S ha ihS =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ofGhost_def, monomial_add,
              ← ofGhost_def, ← ofGhost_def, ← ihS]
            congr 1
            have hsum2 : ∀ T : Finset (Fin m),
                (∑ b ∈ T,
                  (varC a * varCBar b * ofCoeff (dt (P a b)) : FormalBRSTSeries A n m)) =
                ofGhost (∑ b ∈ T, dt (P a b) • (ghostC a * ghostCBar b)) := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp [ofGhost_def]
              | insert b T hb ihT =>
                rw [Finset.sum_insert hb, Finset.sum_insert hb, ofGhost_def, monomial_add,
                  ← ofGhost_def, ← ofGhost_def, ← ihT]
                congr 1
                have hc : Commute (ofCoeff (dt (P a b)) : FormalBRSTSeries A n m)
                    (varC a * varCBar b) :=
                  commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
                rw [ofGhost_smul, ← ofGhost_mul, ← varC_def, ← varCBar_def,
                  Algebra.smul_def, algebraMap_eq_ofCoeff, hc.symm.eq]
            exact hsum2 Finset.univ
        exact hsum1 Finset.univ
      have hcomm_hg : Commute (monomial (α, 0) 1 * g) qFerm :=
        commute_of_mem_paritySubmodule_zero
          (isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_mul hhm_bos hg_bos)) qFerm
      have heq_f : qFerm * monomial (α, β) u =
          (monomial (α, 0) 1 * g) * ofGhost (qGhost * u) := by
        rw [hmon_decomp, ← mul_assoc qFerm, hcomm_hg.symm.eq, mul_assoc, hqFerm_eq, ofGhost_mul]
      rw [heq_f, wickExpectation_mul_ofGhost B P (isPureBosonic_mul hhm_bos hg_bos),
        wickExpectation_monomial_h_mul_local, wickExpectation_ofGhost]
      congr 2
      dsimp only [qGhost]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hlhs, seriesDeriv_wickExpectation_prod_varX dt hB hBdet P s,
      deriv_ghostWick dt hPdet u, map_add, map_add, hd_mon, hqb_mon, hqf_mon, hwick_mon]
    dsimp only [g, qBos, trB, trP]
    simp only [← algebraMap_eq_ofCoeff, map_add, map_sub, map_mul]
    ring

/-- **Proposition 4.17** (`deformation of expectation`, specialized to
$A = C^\infty(I, \mathbb{C})$): On an open subset $I \subseteq \mathbb{R}$, for smooth symmetric
invertible $B$, smooth invertible $P$, and $\theta \in R$,
$\frac{\partial}{\partial t}\langle \theta \rangle_{B, P}$ satisfies Proposition 4.17. -/
theorem smoothDeriv_wickExpectation {I : Set ℝ} (hI : IsOpen I)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) (SmoothComplexOn I)} (hB : B.IsSymm)
    (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) (SmoothComplexOn I)} (hPdet : IsUnit P.det)
    (θ : FormalBRSTSeries (SmoothComplexOn I) n m) :
    seriesDeriv (smoothDeriv hI) (wickExpectation B P θ) =
      wickExpectation B P
        (seriesDeriv (smoothDeriv hI) θ
          - halfSeries * invIH *
              (∑ i : Fin (n + m), ∑ j : Fin (n + m),
                ofCoeff (smoothDeriv hI (B i j)) * varX i * varX j) * θ
          + (∑ a : Fin m, ∑ b : Fin m,
              varC a * varCBar b * ofCoeff (smoothDeriv hI (P a b))) * θ) +
      ofCoeff
        (halfCoeff (SmoothComplexOn I) *
          (∑ i : Fin (n + m), ∑ j : Fin (n + m), smoothDeriv hI (B i j) * (B⁻¹) i j) -
          ∑ a : Fin m, ∑ b : Fin m, (P⁻¹) b a * smoothDeriv hI (P a b)) *
        wickExpectation B P θ :=
  seriesDeriv_wickExpectation (smoothDeriv hI) hB hBdet hPdet θ

/-- **Remark 4.18**: Covariance form of Proposition 4.17 in terms of the free exponent
$\mathcal{E}_{\mathrm{free}}$:
$$\frac{\partial}{\partial t}\langle \theta \rangle_{B, P} =
  \left\langle \frac{\partial \theta}{\partial t}
    + \frac{\partial \mathcal{E}_{\mathrm{free}}}{\partial t}\theta \right\rangle_{B, P}
  - \left\langle \frac{\partial \mathcal{E}_{\mathrm{free}}}{\partial t} \right\rangle_{B, P}
      \langle \theta \rangle_{B, P}.$$ -/
theorem seriesDeriv_wickExpectation_covariance (dt : Derivation ℂ A A)
    {B : Matrix (Fin (n + m)) (Fin (n + m)) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin m) (Fin m) A} (hPdet : IsUnit P.det)
    (θ : FormalBRSTSeries A n m) :
    seriesDeriv dt (wickExpectation B P θ) =
      wickExpectation B P (seriesDeriv dt θ + seriesDeriv dt (freeExponent B P) * θ) -
        wickExpectation B P (seriesDeriv dt (freeExponent B P)) * wickExpectation B P θ := by
  rw [seriesDeriv_wickExpectation dt hB hBdet hPdet θ,
    wickExpectation_seriesDeriv_freeExponent dt hB P, neg_mul, sub_neg_eq_add]
  congr 1
  congr 1
  rw [seriesDeriv_freeExponent dt B P, add_mul]
  have hferm_comm :
      (∑ a : Fin m, ∑ b : Fin m, ofCoeff (dt (P a b)) * varC a * varCBar b :
        FormalBRSTSeries A n m) =
      ∑ a : Fin m, ∑ b : Fin m, varC a * varCBar b * ofCoeff (dt (P a b)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hc : Commute (ofCoeff (dt (P a b)) : FormalBRSTSeries A n m) (varC a * varCBar b) :=
      commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero _) _
    rw [mul_assoc, hc.eq]
  rw [hferm_comm]
  simp only [neg_mul]
  abel

end VariationalFormula

end Papers.arxiv_2609_05872
