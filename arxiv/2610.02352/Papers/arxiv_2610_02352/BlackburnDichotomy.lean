module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Niedbala Giraudin, "The proportion of
   polynomials over F_2 with positive orthogonal multiplicity", arXiv:2610.02352,
   https://arxiv.org/abs/2610.02352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_02352.Basic
public import Papers.arxiv_2610_02352.OrthoFunctionals

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Blackburn's Dichotomy, Positive Multiplicity Proportion, and Table 1

This module establishes Blackburn's dichotomy $m(f) \in \{0, 2^{\omega_0(f)}\}$
(Equation (2), `eq:bl`, Blackburn 1998 Proposition 2) via the Frobenius-type kernel
$\{v \in \mathbb{F}_2[T]/(f) : (T^2 + T) v^2 + v = 0\}$ and linear-algebraic annihilators, proves
Theorem 1 (`thm:A`, word-sum formula for the proportion $p(d)$), and verifies exact initial
Table 1 values $N(d) = 2^d p(d)$ for $1 \le d \le 4$.

## Main declarations

- `Papers.«arxiv-2610.02352».orthoMultiplicity_mem_zero_or_two_pow_omega0`: Equation (2)
  (`eq:bl`), $m(f) = 0 \lor m(f) = 2^{\omega_0(f)}$.
- `Papers.«arxiv-2610.02352».posOrthoPolys`, `Papers.«arxiv-2610.02352».posOrthoCount`,
  `Papers.«arxiv-2610.02352».posOrthoProp`: the set of monic degree-`d` polynomials with positive
  orthogonal multiplicity, its cardinality $N(d)$, and the proportion $p(d) = 2^{-d} N(d)$.
- `Papers.«arxiv-2610.02352».posOrthoProp_eq_sum_unitDegWords`: Theorem 1 (`thm:A`),
  $p(d) = 2^{-d} \sum_{w \in \{T, T+1\}^d} 2^{-\omega_0(K(w))}$.
- `Papers.«arxiv-2610.02352».posOrthoCount_one` ..
  `Papers.«arxiv-2610.02352».posOrthoCount_four`: exact Table 1 counts for $d = 1, 2, 3, 4$.

## Source correspondence

`main.tex` Equation (2) (`eq:bl`, L80–83), Theorem `thm:A`
(L95–107), and Table `tab` (L271–293).
-/

public section

namespace Papers.arxiv_2610_02352

open Polynomial

private lemma mk_mul_left_eq_zero (g a : F2Poly) :
    Ideal.Quotient.mk (Ideal.span {g}) (a * g) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, (mul_comm g a).symm⟩)

private lemma mk_mul_right_eq_zero' (g a : F2Poly) :
    Ideal.Quotient.mk (Ideal.span {g}) (g * a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)

private def FrobKernel (f : F2Poly) : Type :=
  {v : QuotF2 f // (Ideal.Quotient.mk (Ideal.span {f}) (X ^ 2 + X)) * v ^ 2 + v = 0}

private lemma card_frobKernel_of_isUnit {u : F2Poly} (hu : IsUnit u) :
    Nat.card (FrobKernel u) = 1 := by
  have : Subsingleton (QuotF2 u) :=
    Submodule.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
  have : Subsingleton (FrobKernel u) := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have : Nonempty (FrobKernel u) := ⟨⟨0, by simp⟩⟩
  exact Nat.card_unique

private lemma card_frobKernel_prime_pow {P : F2Poly} (hPm : P.Monic) (hPi : Irreducible P)
    {k : ℕ} (hk : 1 ≤ k) : Nat.card (FrobKernel (P ^ k)) = 2 ^ omega0 (P ^ k) := by
  classical
  let π : F2Poly →+* QuotF2 (P ^ k) := Ideal.Quotient.mk (Ideal.span {P ^ k})
  set c : QuotF2 (P ^ k) := π (X ^ 2 + X)
  have hR_two : ∀ z : QuotF2 (P ^ k), z + z = 0 := fun z ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change π (p + p) = 0
    rw [CharTwo.add_self_eq_zero, map_zero]
  have hunit_or_zero : ∀ v : QuotF2 (P ^ k), c * v ^ 2 + v = 0 → v = 0 ∨ c * v + 1 = 0 := by
    intro v hv; have hfac : v * (c * v + 1) = 0 := by linear_combination hv
    by_cases hv_unit : IsUnit v
    · right; exact hv_unit.mul_right_eq_zero.mp hfac
    · left
      have hunit2 : IsUnit (c * v + 1) := by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
        have hnot_cop : ¬IsCoprime (P ^ k) u := by
          intro ⟨a, b, hab⟩
          exact hv_unit (isUnit_iff_exists_inv.mpr ⟨π b, by
            change π u * π b = 1
            rw [← map_mul, mul_comm, ← zero_add (π (b * u)), ← mk_mul_left_eq_zero (P ^ k) a,
              ← map_add, hab, map_one]⟩)
        have hdvdP : P ∣ u := by
          by_contra hndvd; apply hnot_cop
          rw [IsCoprime.pow_left_iff (by omega), ← isRelPrime_iff_isCoprime]
          intro d hdP hdu; obtain ⟨q, rfl⟩ := hdP
          rcases hPi.isUnit_or_isUnit rfl with hu1 | hu2
          · exact hu1
          · obtain ⟨u0, hu0⟩ := hu2
            exact absurd
              (dvd_trans ⟨↑u0⁻¹, by rw [← hu0, mul_assoc, Units.mul_inv, mul_one]⟩ hdu) hndvd
        obtain ⟨u', rfl⟩ := hdvdP
        let g : F2Poly := ∑ j ∈ Finset.range k, ((X ^ 2 + X) * u' * P) ^ j
        refine isUnit_iff_exists_inv.mpr ⟨π g, ?_⟩
        have hpoly : ((X ^ 2 + X) * (P * u') + 1) * g = 1 + P ^ k * ((X ^ 2 + X) * u') ^ k := by
          dsimp only [g]
          have hstep : ∀ m : ℕ, ((X ^ 2 + X) * (P * u') + 1) *
              ∑ j ∈ Finset.range m, ((X ^ 2 + X) * u' * P) ^ j =
                1 + ((X ^ 2 + X) * u' * P) ^ m := by
            intro m; induction m with
            | zero => simp [CharTwo.add_self_eq_zero]
            | succ m ihm =>
              rw [Finset.sum_range_succ, mul_add, ihm]
              calc 1 + ((X ^ 2 + X) * u' * P) ^ m +
                    ((X ^ 2 + X) * (P * u') + 1) * ((X ^ 2 + X) * u' * P) ^ m
                  = 1 + (((X ^ 2 + X) * u' * P) ^ m + ((X ^ 2 + X) * u' * P) ^ m) +
                      ((X ^ 2 + X) * u' * P) ^ (m + 1) := by rw [pow_succ']; ring
                _ = 1 + ((X ^ 2 + X) * u' * P) ^ (m + 1) := by
                  rw [CharTwo.add_self_eq_zero, add_zero]
          have hcomm : (X ^ 2 + X) * u' * P = P * ((X ^ 2 + X) * u') := by ring
          rw [hstep k, hcomm, mul_pow]
        change (π (X ^ 2 + X) * π (P * u') + 1) * π g = 1
        rw [← map_mul, ← map_one π, ← map_add, ← map_mul, hpoly, map_add, map_one,
          mk_mul_right_eq_zero', add_zero]
      exact hunit2.mul_left_eq_zero.mp hfac
  rw [omega0_prime_pow hPm hPi hk]
  by_cases hdeg : 2 ≤ P.natDegree
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h), pow_one]
    have hc_cop : IsCoprime (P ^ k) (X ^ 2 + X) := by
      rw [IsCoprime.pow_left_iff (by omega), ← isRelPrime_iff_isCoprime]
      intro d hdP hdX; by_contra hnu
      have hd_eq : Associated d P := ((hPi.dvd_iff.mp hdP).resolve_left hnu).symm
      have hP_dvd : P ∣ X * (X + 1) := by
        rw [← (by ring : (X ^ 2 + X : F2Poly) = X * (X + 1))]
        exact hd_eq.dvd_iff_dvd_left.mp hdX
      exact not_dvd_X_mul_X_add_one hPi hdeg hP_dvd
    obtain ⟨a, b, hab⟩ := hc_cop
    set cinv : QuotF2 (P ^ k) := π b
    have hcinv : c * cinv = 1 := by
      change π (X ^ 2 + X) * π b = 1
      rw [← map_mul, mul_comm, ← zero_add (π (b * (X ^ 2 + X))),
        ← mk_mul_left_eq_zero (P ^ k) a, ← map_add, hab, map_one]
    have hcinv_ne : cinv ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hcinv
      have h1mem : (1 : F2Poly) ∈ Ideal.span {P ^ k} :=
        Ideal.Quotient.eq_zero_iff_mem.mp hcinv.symm
      have hu : IsUnit (P ^ k) :=
        Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
      exact hPi.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self P (by omega)) hu)
    have hbij : FrobKernel (P ^ k) ≃ Bool :=
      { toFun := fun v ↦ decide (v.1 ≠ 0)
        invFun := fun b ↦ if b then ⟨cinv, by
            calc c * cinv ^ 2 + cinv = (c * cinv) * cinv + cinv := by ring
              _ = cinv + cinv := by rw [hcinv, one_mul]
              _ = 0 := hR_two cinv⟩ else ⟨0, by simp⟩
        left_inv := fun ⟨v, hv⟩ ↦ by
          rcases hunit_or_zero v hv with hv0 | h1
          · exact Subtype.ext (by simp [hv0])
          · have hcv : c * v = 1 := by
              calc c * v = c * v + (1 + 1) := by rw [hR_two 1, add_zero]
                _ = (c * v + 1) + 1 := (add_assoc _ _ _).symm
                _ = 0 + 1 := by rw [h1]
                _ = 1 := zero_add 1
            have hv_eq : v = cinv := by
              calc v = 1 * v := (one_mul v).symm
                _ = (cinv * c) * v := by rw [← hcinv, mul_comm c cinv]
                _ = cinv * (c * v) := mul_assoc _ _ _
                _ = cinv := by rw [hcv, mul_one]
            subst hv_eq; exact Subtype.ext (by simp [hcinv_ne])
        right_inv := fun b ↦ by cases b <;> simp [hcinv_ne] }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_bool]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdeg), pow_zero]
    have hP_lin : P = X ∨ P = X + 1 :=
      (monic_and_natDegree_one_iff P).mp ⟨hPm, by have := hPi.natDegree_pos; omega⟩
    have hc_nilp : c ^ k = 0 := by
      have hdvd : P ^ k ∣ (X ^ 2 + X) ^ k := pow_dvd_pow_of_dvd (by
        rcases hP_lin with rfl | rfl
        · exact ⟨X + 1, by ring⟩
        · exact ⟨X, by ring⟩) k
      change (π (X ^ 2 + X)) ^ k = 0
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton.mpr hdvd
    have hsub : Subsingleton (FrobKernel (P ^ k)) := by
      refine ⟨fun ⟨v1, hv1⟩ ⟨v2, hv2⟩ ↦ Subtype.ext ?_⟩
      have hzero : ∀ v : QuotF2 (P ^ k), c * v ^ 2 + v = 0 → v = 0 := by
        intro v hv; rcases hunit_or_zero v hv with rfl | h1
        · rfl
        · have hv_eq : v = c * v ^ 2 := by
            calc v = 0 + v := (zero_add v).symm
              _ = (c * v ^ 2 + v) + v := by rw [hv]
              _ = c * v ^ 2 + (v + v) := add_assoc _ _ _
              _ = c * v ^ 2 := by rw [hR_two, add_zero]
          have hiter : ∀ m : ℕ, v = c ^ (2 ^ m - 1) * v ^ (2 ^ m) := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
              have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              calc v = c * v ^ 2 := hv_eq
                _ = c * (c ^ (2 ^ m - 1) * v ^ (2 ^ m)) ^ 2 := by rw [← ihm]
                _ = c ^ (1 + 2 * (2 ^ m - 1)) * v ^ (2 ^ m * 2) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ']
                  congr 1; congr 1; omega
                _ = c ^ (2 ^ (m + 1) - 1) * v ^ (2 ^ (m + 1)) := by
                  rw [(by rw [pow_succ']; omega : 1 + 2 * (2 ^ m - 1) = 2 ^ (m + 1) - 1),
                    (by rw [pow_succ] : 2 ^ m * 2 = 2 ^ (m + 1))]
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le
            (by have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self; omega : k ≤ 2 ^ k - 1)
          rw [hiter k, hq, pow_add, hc_nilp, zero_mul, zero_mul]
      dsimp only; rw [hzero v1 hv1, hzero v2 hv2]
    have := hsub; have : Nonempty (FrobKernel (P ^ k)) := ⟨⟨0, by simp⟩⟩
    exact Nat.card_unique

private lemma card_frobKernel_eq_two_pow_omega0 {f : F2Poly} (hf : f.Monic) :
    Nat.card (FrobKernel f) = 2 ^ omega0 f := by
  classical
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun g ↦ g.Monic → Nat.card (FrobKernel g) = 2 ^ omega0 g) f
    (fun h0 ↦ absurd h0.ne_zero (by simp)) ?_ ?_ ?_ hf
  · intro u hu _; rw [omega0_of_isUnit hu, pow_zero]; exact card_frobKernel_of_isUnit hu
  · intro P k hPp hPkm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, omega0_one, pow_zero]; exact card_frobKernel_of_isUnit isUnit_one
    · have hPm : P.Monic := by
        rw [Monic] at hPkm ⊢; rw [leadingCoeff_pow] at hPkm
        rcases zmod2_eq_zero_or_one P.leadingCoeff with h0 | h1
        · simp [h0, hk.ne'] at hPkm
        · exact h1
      exact card_frobKernel_prime_pow hPm hPp.irreducible hk
  · intro a b hrel ha hb habm
    have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
    have ham : a.Monic := by
      rcases zmod2_eq_zero_or_one a.leadingCoeff with h0 | h1
      · exact absurd h0 (leadingCoeff_ne_zero.mpr (left_ne_zero_of_mul habm.ne_zero))
      · exact h1
    have hbm : b.Monic := by
      rcases zmod2_eq_zero_or_one b.leadingCoeff with h0 | h1
      · exact absurd h0 (leadingCoeff_ne_zero.mpr (right_ne_zero_of_mul habm.ne_zero))
      · exact h1
    obtain ⟨u, v, huv⟩ : ∃ u v, u * a + v * b = 1 := hcop
    have hcop_id : IsCoprime (Ideal.span {a}) (Ideal.span {b}) :=
      Ideal.isCoprime_iff_exists.mpr ⟨u * a, Ideal.mem_span_singleton.mpr ⟨u, mul_comm _ _⟩,
        v * b, Ideal.mem_span_singleton.mpr ⟨v, mul_comm _ _⟩, huv⟩
    obtain ⟨e0, he0_mk⟩ : ∃ e0 : QuotF2 (a * b) ≃+* QuotF2 a × QuotF2 b,
        ∀ p : F2Poly, e0 (Ideal.Quotient.mk (Ideal.span {a * b}) p) =
          (Ideal.Quotient.mk (Ideal.span {a}) p, Ideal.Quotient.mk (Ideal.span {b}) p) :=
      ⟨(Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton a b).symm).trans
        (Ideal.quotientMulEquivQuotientProd (Ideal.span {a}) (Ideal.span {b}) hcop_id),
        fun _ ↦ by ext <;> rfl⟩
    have hbij : FrobKernel (a * b) ≃ FrobKernel a × FrobKernel b :=
      { toFun := fun ⟨x, hx⟩ ↦
          (⟨(e0 x).1, by
              have hx' := congrArg e0 hx
              rw [map_add e0, map_mul e0, map_pow e0, map_zero e0, he0_mk] at hx'
              exact congrArg Prod.fst hx'⟩,
            ⟨(e0 x).2, by
              have hx' := congrArg e0 hx
              rw [map_add e0, map_mul e0, map_pow e0, map_zero e0, he0_mk] at hx'
              exact congrArg Prod.snd hx'⟩)
        invFun := fun ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ↦
          ⟨e0.symm (x1, x2), by
            apply e0.injective
            rw [map_add e0, map_mul e0, map_pow e0, map_zero e0, e0.apply_symm_apply, he0_mk]
            exact Prod.ext hx1 hx2⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e0.symm_apply_apply x)
        right_inv := fun ⟨⟨x1, _⟩, ⟨x2, _⟩⟩ ↦ by
          have h := e0.apply_symm_apply (x1, x2)
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)) }
    rw [Nat.card_congr hbij, Nat.card_prod, ha ham, hb hbm, ← pow_add,
      omega0_mul_of_isCoprime (isRelPrime_iff_isCoprime.mp hrel)]

/-- The $\mathbb{F}_2$-linear Artin-Schreier-type operator $v \mapsto (X^2 + X) v^2 + v$ on
`QuotF2 f`. -/
noncomputable def frobLinMap (f : F2Poly) : QuotF2 f →ₗ[ZMod 2] QuotF2 f where
  toFun v := Ideal.Quotient.mk (Ideal.span {f}) (X ^ 2 + X) * v ^ 2 + v
  map_add' u v := by
    have htwo : ∀ z : QuotF2 f, z + z = 0 := fun z ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_add, CharTwo.add_self_eq_zero, map_zero]
    have hsq : (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      calc (u + v) ^ 2 = u ^ 2 + (u * v + u * v) + v ^ 2 := by ring
        _ = u ^ 2 + v ^ 2 := by rw [htwo, add_zero]
    rw [hsq]; ring
  map_smul' c v := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Evaluation formula for `frobLinMap`. -/
@[simp, grind =]
theorem frobLinMap_apply (f : F2Poly) (v : QuotF2 f) :
    frobLinMap f v = Ideal.Quotient.mk (Ideal.span {f}) (X ^ 2 + X) * v ^ 2 + v := by
  unfold frobLinMap; rfl

/-- The $\mathbb{F}_2$-linear quotient map `F2Poly →ₗ[ZMod 2] QuotF2 f`. -/
noncomputable def quotLinMap (f : F2Poly) : F2Poly →ₗ[ZMod 2] QuotF2 f where
  toFun := Ideal.Quotient.mk (Ideal.span {f})
  map_add' := map_add _
  map_smul' c u := by rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- Evaluation formula for `quotLinMap`. -/
@[simp, grind =]
theorem quotLinMap_apply (f p : F2Poly) :
    quotLinMap f p = Ideal.Quotient.mk (Ideal.span {f}) p := by
  unfold quotLinMap; rfl

/-- The hyperplane $H = \{\pi(u) : \deg u < \deg f - 1\} \subseteq \mathrm{QuotF2}(f)$. -/
noncomputable def lowDegSubmodule (f : F2Poly) : Submodule (ZMod 2) (QuotF2 f) :=
  (Polynomial.degreeLT (ZMod 2) (f.natDegree - 1)).map (quotLinMap f)

/-- Membership in `lowDegSubmodule f`. -/
@[simp, grind =]
theorem mem_lowDegSubmodule_iff {f : F2Poly} {v : QuotF2 f} :
    v ∈ lowDegSubmodule f ↔
      ∃ u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1),
        Ideal.Quotient.mk (Ideal.span {f}) u = v := by
  unfold lowDegSubmodule; simp

/-- For monic `f : F2Poly`, the kernel of `frobLinMap f` has $\mathbb{F}_2$-dimension `omega0 f`. -/
theorem finrank_ker_frobLinMap {f : F2Poly} (hf : f.Monic) :
    Module.finrank (ZMod 2) (LinearMap.ker (frobLinMap f)) = omega0 f := by
  have hker_equiv : LinearMap.ker (frobLinMap f) ≃ FrobKernel f :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, hv⟩, invFun := fun ⟨v, hv⟩ ↦ ⟨v, hv⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hker_card : Nat.card (LinearMap.ker (frobLinMap f)) = 2 ^ omega0 f := by
    rw [Nat.card_congr hker_equiv]; exact card_frobKernel_eq_two_pow_omega0 hf
  have hV_fin : Finite (QuotF2 f) := by
    have hcard := Polynomial.natCard_quotient_span_eq_polyNorm hf.ne_zero
    rw [hf.polyNorm, Nat.card_zmod] at hcard
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : FiniteDimensional (ZMod 2) (QuotF2 f) := Module.Finite.of_finite
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (frobLinMap f))
  rw [Nat.card_zmod, hker_card] at h1
  exact Nat.pow_right_injective (by decide : 1 < 2) h1.symm

/-- Blackburn's dichotomy: for every monic `f ∈ F2Poly` of degree `d ≥ 1`, either
`orthoMultiplicity f = 0` or `orthoMultiplicity f = 2 ^ omega0 f`. -/
theorem orthoMultiplicity_mem_zero_or_two_pow_omega0 {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    orthoMultiplicity f = 0 ∨ orthoMultiplicity f = 2 ^ omega0 f := by
  classical
  rw [orthoMultiplicity_eq_natCard_isOrthoFunctional hf hd]
  by_cases hempty : IsEmpty {L : DualF2 f // IsOrthoFunctional f L}
  · left; exact Nat.card_eq_zero.mpr (Or.inl hempty)
  right
  rw [not_isEmpty_iff] at hempty
  obtain ⟨⟨L₀, hL₀⟩⟩ := hempty
  obtain ⟨hL₀1, hL₀2⟩ := (isOrthoFunctional_def f L₀).mp hL₀
  let π : F2Poly →+* QuotF2 f := Ideal.Quotient.mk (Ideal.span {f})
  let πL : F2Poly →ₗ[ZMod 2] QuotF2 f := quotLinMap f
  have hV_two : ∀ z : QuotF2 f, z + z = 0 := fun z ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change π (p + p) = 0
    rw [CharTwo.add_self_eq_zero, map_zero]
  have hV_nontriv : Nontrivial (QuotF2 f) := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have h1mem : (1 : F2Poly) ∈ Ideal.span {f} := Ideal.Quotient.eq_zero_iff_mem.mp h01.symm
    have hunit : IsUnit f :=
      Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)
    have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega
  let frobMap : QuotF2 f →ₗ[ZMod 2] QuotF2 f := frobLinMap f
  have hV_fin : Finite (QuotF2 f) := by
    have hcard := Polynomial.natCard_quotient_span_eq_polyNorm hf.ne_zero
    rw [hf.polyNorm, Nat.card_zmod] at hcard
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have := hV_fin
  have : FiniteDimensional (ZMod 2) (QuotF2 f) := Module.Finite.of_finite
  have hV_finrank : Module.finrank (ZMod 2) (QuotF2 f) = f.natDegree := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := QuotF2 f)
    have h2 := Polynomial.natCard_quotient_span_eq_polyNorm hf.ne_zero
    rw [hf.polyNorm, Nat.card_zmod] at h2; rw [Nat.card_zmod] at h1
    exact Nat.pow_right_injective (by decide : 1 < 2) (h1.symm.trans h2)
  have hker_finrank : Module.finrank (ZMod 2) (LinearMap.ker frobMap) = omega0 f :=
    finrank_ker_frobLinMap hf
  let H : Submodule (ZMod 2) (QuotF2 f) := lowDegSubmodule f
  let M : Submodule (ZMod 2) (QuotF2 f) :=
    Submodule.span (ZMod 2) ({(1 : QuotF2 f)} ∪ (frobMap '' (H : Set (QuotF2 f))))
  have hH_mem_iff : ∀ v : QuotF2 f,
      v ∈ H ↔ ∃ u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1), π u = v := fun _ ↦
    Submodule.mem_map
  have hL₀_degLT : ∀ u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1),
      L₀ (π ((X ^ 2 + X) * u ^ 2 + u)) = 0 := by
    intro u hu; by_cases hu0 : u = 0
    · simp [hu0]
    · have hlt := Polynomial.mem_degreeLT.mp hu
      rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt] at hlt
      exact hL₀2 u (by omega)
  have hH_finrank : Module.finrank (ZMod 2) H = f.natDegree - 1 := by
    let ιH := πL.domRestrict (Polynomial.degreeLT (ZMod 2) (f.natDegree - 1))
    have hιH_inj : Function.Injective ιH := by
      intro u1 u2 heq; apply Subtype.ext
      have hsub_mem : u1.1 - u2.1 ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub]; exact sub_eq_zero.mpr heq)
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub_mem
      by_contra hne; have hsub0 : u1.1 - u2.1 ≠ 0 := sub_ne_zero.mpr hne
      have hq0 : q ≠ 0 := by rintro rfl; simp [hsub0] at hq
      have hlt : (u1.1 - u2.1).degree < (f.natDegree - 1 : ℕ) :=
        Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ u1.2 u2.2)
      rw [Polynomial.degree_eq_natDegree hsub0, Nat.cast_lt] at hlt
      have hge : f.natDegree ≤ (u1.1 - u2.1).natDegree := by
        rw [hq, Polynomial.natDegree_mul hf.ne_zero hq0]; omega
      omega
    have hrange_eq : LinearMap.range ιH = H := by
      ext v; simp [ιH, H, Submodule.mem_map, πL]
    rw [← hrange_eq, ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective ιH hιH_inj),
      LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv (ZMod 2) (f.natDegree - 1)),
      Module.finrank_pi, Fintype.card_fin]
  let fH : H →ₗ[ZMod 2] QuotF2 f := frobMap.comp H.subtype
  have hL₀_fH : ∀ y ∈ LinearMap.range fH, L₀ y = 0 := by
    rintro _ ⟨⟨v, hvH⟩, rfl⟩; obtain ⟨u, hu, rfl⟩ := (hH_mem_iff v).mp hvH
    change L₀ (π (X ^ 2 + X) * (π u) ^ 2 + π u) = 0
    rw [← map_pow, ← map_mul, ← map_add]; exact hL₀_degLT u hu
  set vTop : QuotF2 f := π (orthoPolySeq L₀ (f.natDegree - 1))
  have hvTop_val : L₀ (frobMap vTop) = 1 := by
    have hQd := orthoPolySeq_degree_eq_self hf hd hL₀
    rcases eq_or_ne f.natDegree 1 with hd1 | hd2
    · have hsub0 : f.natDegree - 1 = 0 := by omega
      have hQ1 : orthoPolySeq L₀ 1 = f := hd1 ▸ hQd
      set α : ZMod 2 := L₀ (π X)
      have hf_eq : f = X + C α := by
        have h1 := hQ1.symm; rwa [orthoPolySeq_one] at h1
      have hchar : (X + C α) ^ 2 + (X + C α) = X ^ 2 + X := by
        rcases zmod2_eq_zero_or_one α with h0 | h1
        · simp [h0]
        · simp [h1, X_add_one_sq_add]
      have hpoly : X ^ 2 + X + 1 = f * (f + 1) + 1 := by
        calc X ^ 2 + X + 1 = (X + C α) ^ 2 + (X + C α) + 1 := by rw [hchar]
          _ = f ^ 2 + f + 1 := by rw [← hf_eq]
          _ = f * (f + 1) + 1 := by ring
      have hv0 : vTop = 1 := by simp [vTop, hsub0]
      change L₀ (π (X ^ 2 + X) * vTop ^ 2 + vTop) = 1
      rw [hv0, one_pow, mul_one, ← map_one π, ← map_add, hpoly, map_add,
        mk_mul_right_eq_zero', zero_add, map_one, hL₀1]
    · set m := f.natDegree - 2
      have hd_eq : f.natDegree = m + 2 := by omega
      have hsub_eq : f.natDegree - 1 = m + 1 := by omega
      set Q1 := orthoPolySeq L₀ (m + 1)
      set Q0 := orthoPolySeq L₀ m
      set α := L₀ (π (X * Q1 * Q1))
      have hQ2 : (X + C α) * Q1 + Q0 = f := by
        rw [← orthoPolySeq_succ_succ L₀ m, ← hd_eq]; exact hQd
      have hlin_Q1 : (X + C α) * Q1 = f + Q0 := by
        calc (X + C α) * Q1 = ((X + C α) * Q1 + Q0) + Q0 := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = f + Q0 := by rw [hQ2]
      have hchar : (X + C α) ^ 2 + (X + C α) = X ^ 2 + X := by
        rcases zmod2_eq_zero_or_one α with h0 | h1
        · simp [h0]
        · simp [h1, X_add_one_sq_add]
      have hpoly : (X ^ 2 + X) * Q1 ^ 2 + Q1 =
          f * (f + Q1) + (Q0 * Q0 + Q0 * Q1 + orthoPolySeq L₀ 0 * Q1) := by
        have hsq : (X + C α) ^ 2 * Q1 ^ 2 = f ^ 2 + Q0 ^ 2 := by
          rw [← mul_pow, hlin_Q1, f2Poly_add_sq]
        have hmul : (X + C α) * Q1 * Q1 = f * Q1 + Q0 * Q1 := by rw [hlin_Q1]; ring
        calc (X ^ 2 + X) * Q1 ^ 2 + Q1
            = ((X + C α) ^ 2 + (X + C α)) * Q1 ^ 2 + Q1 := by rw [hchar]
          _ = (X + C α) ^ 2 * Q1 ^ 2 + (X + C α) * Q1 * Q1 + Q1 := by ring
          _ = (f ^ 2 + Q0 ^ 2) + (f * Q1 + Q0 * Q1) + Q1 := by rw [hsq, hmul]
          _ = _ := by rw [orthoPolySeq_zero]; ring
      have hv1 : vTop = π Q1 := by simp [vTop, hsub_eq, Q1]
      change L₀ (π (X ^ 2 + X) * vTop ^ 2 + vTop) = 1
      rw [hv1, ← map_pow, ← map_mul, ← map_add, hpoly, map_add, mk_mul_right_eq_zero', zero_add]
      have h00 : L₀ (π (Q0 * Q0)) = 1 := by
        have h := orthoPolySeq_orthonormal hL₀ (le_refl f.natDegree) (le_refl m) (by omega)
          (by omega)
        simpa only [↓reduceIte] using h
      have h01 : L₀ (π (Q0 * Q1)) = 0 := by
        have h := orthoPolySeq_orthonormal hL₀ (le_refl f.natDegree) (by omega : m ≤ m + 1)
          (by omega) (by omega)
        rwa [ite_eq_right_iff.mpr (by omega)] at h
      have h1_01 : L₀ (π (orthoPolySeq L₀ 0 * Q1)) = 0 := by
        have h := orthoPolySeq_orthonormal hL₀ (le_refl f.natDegree) (Nat.zero_le (m + 1))
          (by omega) (by omega)
        rwa [ite_eq_right_iff.mpr (by omega)] at h
      simp only [map_add, h00, h01, h1_01, add_zero]
  have hvTop_not_H : vTop ∉ H := fun hvH ↦ by
    have h0 := hL₀_fH (frobMap vTop) ⟨⟨vTop, hvH⟩, rfl⟩
    rw [hvTop_val] at h0; exact one_ne_zero h0
  have hM_finrank : Module.finrank (ZMod 2) M = f.natDegree - omega0 f := by
    have hfH_range :
        (LinearMap.range fH : Set (QuotF2 f)) = frobMap '' (H : Set (QuotF2 f)) := by
      ext v; simp [fH]
    have hM_eq : M = Submodule.span (ZMod 2) {(1 : QuotF2 f)} ⊔ LinearMap.range fH := by
      dsimp only [M]; rw [Submodule.span_union, ← hfH_range, Submodule.span_eq]
    have hker_fH_map : (LinearMap.ker fH).map H.subtype = LinearMap.ker frobMap ⊓ H := by
      rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
    have hker_fH_fin : Module.finrank (ZMod 2) (LinearMap.ker fH) =
        Module.finrank (ZMod 2) ↥(LinearMap.ker frobMap ⊓ H) := by
      rw [← hker_fH_map]
      exact (Submodule.equivMapOfInjective H.subtype Subtype.val_injective _).finrank_eq
    have hker_sub : LinearMap.ker frobMap ≤ H := by
      intro z hz; by_contra hzH
      have hvTop_z : vTop + z ∈ H := by
        have hv1_quot : Submodule.Quotient.mk (p := H) vTop ≠ 0 :=
          fun h0 ↦ hvTop_not_H ((Submodule.Quotient.mk_eq_zero H).mp h0)
        have hz_quot : Submodule.Quotient.mk (p := H) z ≠ 0 :=
          fun h0 ↦ hzH ((Submodule.Quotient.mk_eq_zero H).mp h0)
        have hquot1 : Module.finrank (ZMod 2) (QuotF2 f ⧸ H) = 1 := by
          have := Submodule.finrank_quotient_add_finrank H; omega
        have hcard2 : Nat.card (QuotF2 f ⧸ H) = 2 := by
          have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := QuotF2 f ⧸ H)
          rw [Nat.card_zmod, hquot1, pow_one] at h1; exact h1
        have : Finite (QuotF2 f ⧸ H) := Nat.finite_of_card_ne_zero (by rw [hcard2]; decide)
        have hsub_quot :
            Submodule.Quotient.mk (p := H) vTop = Submodule.Quotient.mk (p := H) z := by
          have : Fintype (QuotF2 f ⧸ H) := Fintype.ofFinite _
          have hcard_ft : Fintype.card (QuotF2 f ⧸ H) = 2 := by
            rwa [← Nat.card_eq_fintype_card]
          have : ∀ a b c : QuotF2 f ⧸ H, a ≠ b → a ≠ c → b = c := by
            intro a b c hab hac; by_contra hbc
            have h3 : ({a, b, c} : Finset (QuotF2 f ⧸ H)).card = 3 := by simp [hab, hac, hbc]
            have hle := Finset.card_le_univ ({a, b, c} : Finset (QuotF2 f ⧸ H)); omega
          exact this 0 _ _ hv1_quot.symm hz_quot.symm
        have hdiffH : vTop - z ∈ H := (Submodule.Quotient.eq H).mp hsub_quot
        rw [(by ring : vTop + z = vTop - z + (z + z)), hV_two z, add_zero]; exact hdiffH
      have h0 := hL₀_fH (frobMap (vTop + z)) ⟨⟨vTop + z, hvTop_z⟩, rfl⟩
      rw [map_add, map_add L₀, hvTop_val, LinearMap.mem_ker.mp hz, map_zero, add_zero] at h0
      exact one_ne_zero h0
    have hker_fH_eq : Module.finrank (ZMod 2) (LinearMap.ker fH) = omega0 f := by
      rw [hker_fH_fin, inf_of_le_left hker_sub, hker_finrank]
    have hrk_fH := LinearMap.finrank_range_add_finrank_ker fH
    rw [hH_finrank, hker_fH_eq] at hrk_fH
    have h1_not_mem : (1 : QuotF2 f) ∉ LinearMap.range fH := fun h1 ↦ by
      have h0 := hL₀_fH 1 h1; rw [hL₀1] at h0; exact one_ne_zero h0
    have hdisj : Disjoint (Submodule.span (ZMod 2) {(1 : QuotF2 f)}) (LinearMap.range fH) :=
      (Submodule.disjoint_span_singleton_of_notMem h1_not_mem).symm
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ZMod 2) {(1 : QuotF2 f)}) (LinearMap.range fH)
    rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton one_ne_zero] at hsup
    rw [hM_eq]; omega
  have hω_le : omega0 f ≤ f.natDegree :=
    hker_finrank ▸ (Submodule.finrank_le _).trans_eq hV_finrank
  have hAnn_card : Nat.card M.dualAnnihilator = 2 ^ omega0 f := by
    have hfin_q : Module.finrank (ZMod 2) (QuotF2 f ⧸ M) = omega0 f := by
      have := Submodule.finrank_quotient_add_finrank M; omega
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := QuotF2 f ⧸ M)
    rw [Nat.card_zmod, hfin_q] at h1
    rw [← Nat.card_congr (Subspace.quotEquivAnnihilator M).toEquiv, h1]
  have hSol_iff : ∀ L : DualF2 f, IsOrthoFunctional f L ↔ L - L₀ ∈ M.dualAnnihilator := by
    intro L; rw [Submodule.mem_dualAnnihilator, isOrthoFunctional_def]
    constructor
    · rintro ⟨hL1, hLu⟩ x hx; induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with rfl | ⟨v, hvH, rfl⟩
        · simp [hL1, hL₀1]
        · obtain ⟨u, hu, rfl⟩ := (hH_mem_iff v).mp hvH
          have hfrob_eq : frobMap (π u) = π ((X ^ 2 + X) * u ^ 2 + u) := by
            change π (X ^ 2 + X) * (π u) ^ 2 + π u = _; rw [← map_pow, ← map_mul, ← map_add]
          rw [hfrob_eq, LinearMap.sub_apply]
          by_cases hu0 : u = 0
          · simp [hu0]
          · have hlt := Polynomial.mem_degreeLT.mp hu
            rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt] at hlt
            change L (π ((X ^ 2 + X) * u ^ 2 + u)) - L₀ (π ((X ^ 2 + X) * u ^ 2 + u)) = 0
            rw [hLu u (by omega), hL₀2 u (by omega), sub_self]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
    · intro hann; refine ⟨?_, ?_⟩
      · have h1 := hann 1 (Submodule.subset_span (Or.inl rfl))
        simp only [LinearMap.sub_apply, hL₀1, sub_eq_zero] at h1; exact h1
      · intro u hudeg
        have hu_mem : u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1) :=
          Polynomial.mem_degreeLT.mpr (by
            by_cases hu0 : u = 0
            · simp [hu0]
            · rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]; omega)
        have h2 := hann _ (Submodule.subset_span
          (Or.inr ⟨π u, (hH_mem_iff (π u)).mpr ⟨u, hu_mem, rfl⟩, rfl⟩))
        have hfrob_eq : frobMap (π u) = π ((X ^ 2 + X) * u ^ 2 + u) := by
          change π (X ^ 2 + X) * (π u) ^ 2 + π u = _; rw [← map_pow, ← map_mul, ← map_add]
        rw [hfrob_eq, LinearMap.sub_apply] at h2
        change L (π ((X ^ 2 + X) * u ^ 2 + u)) = 0
        have hL0u : L₀ (π ((X ^ 2 + X) * u ^ 2 + u)) = 0 := hL₀2 u hudeg
        rw [hL0u, sub_zero] at h2; exact h2
  have hbij_sol : {L : DualF2 f // IsOrthoFunctional f L} ≃ M.dualAnnihilator :=
    { toFun := fun ⟨L, hL⟩ ↦ ⟨L - L₀, (hSol_iff L).mp hL⟩
      invFun := fun ⟨Δ, hΔ⟩ ↦ ⟨L₀ + Δ, (hSol_iff (L₀ + Δ)).mpr (by simpa using hΔ)⟩
      left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨Δ, _⟩ ↦ Subtype.ext (by simp) }
  rw [Nat.card_congr hbij_sol, hAnn_card]

/-- Linear-algebraic criterion for positive orthogonal multiplicity: for monic `f : F2Poly` of
degree `d ≥ 1`, `0 < orthoMultiplicity f` holds if and only if `(1 : QuotF2 f)` does not lie in
`(lowDegSubmodule f).map (frobLinMap f)`. -/
theorem orthoMultiplicity_pos_iff_one_notMem_map_frobLinMap {f : F2Poly}
    (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    0 < orthoMultiplicity f ↔
      (1 : QuotF2 f) ∉ (lowDegSubmodule f).map (frobLinMap f) := by
  classical
  have hV_fin : Finite (QuotF2 f) := by
    have hcard := Polynomial.natCard_quotient_span_eq_polyNorm hf.ne_zero
    rw [hf.polyNorm, Nat.card_zmod] at hcard
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hDual_fin : Finite (DualF2 f) :=
    Finite.of_injective (fun φ : DualF2 f ↦ (φ : QuotF2 f → ZMod 2)) DFunLike.coe_injective
  rw [orthoMultiplicity_eq_natCard_isOrthoFunctional hf hd, Nat.card_pos_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨⟨L, hL⟩⟩, _⟩ hmem
    obtain ⟨hL1, hLu⟩ := (isOrthoFunctional_def f L).mp hL
    obtain ⟨v, hvH, hv1⟩ := Submodule.mem_map.mp hmem
    obtain ⟨u, hu_deg, rfl⟩ := mem_lowDegSubmodule_iff.mp hvH
    have hfrob_eq : frobLinMap f (Ideal.Quotient.mk (Ideal.span {f}) u) =
        Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u) := by
      rw [frobLinMap_apply, ← map_pow, ← map_mul, ← map_add]
    have hL0 : L (Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u)) = 0 := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hlt := Polynomial.mem_degreeLT.mp hu_deg
        rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt] at hlt
        exact hLu u (by omega)
    rw [← hv1, hfrob_eq, hL0] at hL1
    exact zero_ne_one hL1
  · intro hnotMem
    set W := (lowDegSubmodule f).map (frobLinMap f)
    have hne0 : Submodule.mkQ W (1 : QuotF2 f) ≠ 0 := fun h0 ↦
      hnotMem ((Submodule.Quotient.mk_eq_zero W).mp h0)
    set fSpan := LinearMap.toSpanSingleton (ZMod 2) (QuotF2 f ⧸ W) (Submodule.mkQ W 1)
    have hinj : Function.Injective fSpan := by
      intro c₁ c₂ hc
      rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
      · rfl
      · exfalso
        simp only [fSpan, LinearMap.toSpanSingleton_apply, zero_smul, one_smul] at hc
        exact hne0 hc.symm
      · exfalso
        simp only [fSpan, LinearMap.toSpanSingleton_apply, zero_smul, one_smul] at hc
        exact hne0 hc
      · rfl
    obtain ⟨g, hg⟩ :=
      LinearMap.exists_leftInverse_of_injective fSpan (LinearMap.ker_eq_bot.mpr hinj)
    let L : DualF2 f := g.comp (Submodule.mkQ W)
    have hL1 : L 1 = 1 := by
      have h1 := LinearMap.congr_fun hg 1
      simpa [L, fSpan, LinearMap.toSpanSingleton_apply] using h1
    refine ⟨⟨⟨L, (isOrthoFunctional_def f L).mpr ⟨hL1, ?_⟩⟩⟩, inferInstance⟩
    intro u hudeg
    have hu_mem : u ∈ Polynomial.degreeLT (ZMod 2) (f.natDegree - 1) :=
      Polynomial.mem_degreeLT.mpr (by
        by_cases hu0 : u = 0
        · simp [hu0]
        · rw [Polynomial.degree_eq_natDegree hu0, Nat.cast_lt]; omega)
    have hW_mem : Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u) ∈ W := by
      refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk (Ideal.span {f}) u,
        mem_lowDegSubmodule_iff.mpr ⟨u, hu_mem, rfl⟩, ?_⟩
      rw [frobLinMap_apply, ← map_pow, ← map_mul, ← map_add]
    have hmk0 : Submodule.mkQ W
        (Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u)) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr hW_mem
    change g (Submodule.mkQ W
      (Ideal.Quotient.mk (Ideal.span {f}) ((X ^ 2 + X) * u ^ 2 + u))) = 0
    rw [hmk0, map_zero]

/-- The finite set of monic polynomials `f ∈ F2Poly` of degree `d` with positive orthogonal
multiplicity `0 < orthoMultiplicity f`. -/
noncomputable def posOrthoPolys (d : ℕ) : Finset F2Poly := by
  classical
  exact (Polynomial.monicPolysOfNatDegree (ZMod 2) d).filter
    (fun f ↦ 0 < orthoMultiplicity f)

/-- Membership in `posOrthoPolys d`. -/
@[simp, grind =]
theorem mem_posOrthoPolys_iff {d : ℕ} {f : F2Poly} :
    f ∈ posOrthoPolys d ↔ f.Monic ∧ f.natDegree = d ∧ 0 < orthoMultiplicity f := by
  classical
  simp only [posOrthoPolys, Finset.mem_filter, Polynomial.mem_monicPolysOfNatDegree, and_assoc]

/-- `posOrthoCount d` (`N(d)`): the number of monic polynomials `f ∈ F2Poly` of degree `d`
with positive orthogonal multiplicity `0 < orthoMultiplicity f`. -/
noncomputable def posOrthoCount (d : ℕ) : ℕ := (posOrthoPolys d).card

/-- Definitional unfolding of `posOrthoCount`. -/
theorem posOrthoCount_def (d : ℕ) : posOrthoCount d = (posOrthoPolys d).card := by
  unfold posOrthoCount; rfl

/-- `posOrthoProp d` (`p(d) = 2^{-d} N(d)`): the proportion of monic polynomials of degree `d`
over $\mathbb{F}_2$ with positive orthogonal multiplicity. -/
noncomputable def posOrthoProp (d : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ d * (posOrthoCount d : ℝ)

/-- Definitional unfolding of `posOrthoProp`. -/
theorem posOrthoProp_def (d : ℕ) :
    posOrthoProp d = (2 : ℝ)⁻¹ ^ d * (posOrthoCount d : ℝ) := by simp [posOrthoProp]

/-- Word-sum reformulation of the positive-multiplicity proportion: for every `d ≥ 1`,
`posOrthoProp d = 2^{-d} ∑_{w ∈ {X, X+1}^d} 2^{-ω₀(K(w))}`. -/
theorem posOrthoProp_eq_sum_unitDegWords {d : ℕ} (hd : 1 ≤ d) :
    posOrthoProp d =
      (2 : ℝ)⁻¹ ^ d * ∑ w ∈ unitDegWords d, (2 : ℝ)⁻¹ ^ omega0 (GenContFract.continuant w) := by
  classical
  rw [posOrthoProp_def]; congr 1
  have hmaps : ∀ w ∈ unitDegWords d,
      GenContFract.continuant w ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d := by
    intro w hw; obtain ⟨hw_unit, hw_len⟩ := mem_unitDegWords_iff.mp hw
    rw [Polynomial.mem_monicPolysOfNatDegree]
    exact ⟨monic_continuant_of_isUnitDegWord hw_unit,
      (natDegree_continuant_of_isUnitDegWord hw_unit).trans hw_len⟩
  have hfiber : ∑ w ∈ unitDegWords d, (2 : ℝ)⁻¹ ^ omega0 (GenContFract.continuant w) =
      ∑ f ∈ Polynomial.monicPolysOfNatDegree (ZMod 2) d,
        (orthoMultiplicity f : ℝ) * (2 : ℝ)⁻¹ ^ omega0 f := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hfm, hfd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hf
    have hconst : ∑ w ∈ (unitDegWords d).filter (fun w ↦ GenContFract.continuant w = f),
        (2 : ℝ)⁻¹ ^ omega0 (GenContFract.continuant w) =
        ∑ _w ∈ (unitDegWords d).filter (fun w ↦ GenContFract.continuant w = f),
          (2 : ℝ)⁻¹ ^ omega0 f :=
      Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, ← hfd,
      ← orthoMultiplicity_eq_card_unitDegWords hfm (hfd ▸ hd)]
  have hpos_card : (posOrthoCount d : ℝ) =
      (((Polynomial.monicPolysOfNatDegree (ZMod 2) d).filter
        (fun f ↦ 0 < orthoMultiplicity f)).card : ℝ) := by
    rw [posOrthoCount_def]; rfl
  rw [hfiber, hpos_card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  obtain ⟨hfm, hfd⟩ := (Polynomial.mem_monicPolysOfNatDegree d).mp hf
  rcases orthoMultiplicity_mem_zero_or_two_pow_omega0 hfm (hfd ▸ hd) with hm0 | hmpow
  · simp [hm0]
  · have hpos : 0 < orthoMultiplicity f := by rw [hmpow]; positivity
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), hmpow]
    push_cast
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℝ) ≠ 0))]

/-- For `d ≥ 1`, `posOrthoCount d` equals the cardinality of the image of `unitDegWords d`
under `GenContFract.continuant`. -/
theorem posOrthoCount_eq_card_image_continuant {d : ℕ} (hd : 1 ≤ d) :
    posOrthoCount d = ((unitDegWords d).image GenContFract.continuant).card := by
  classical
  rw [posOrthoCount_def]; congr 1; ext f
  simp only [mem_posOrthoPolys_iff, Finset.mem_image, mem_unitDegWords_iff]
  constructor
  · rintro ⟨hfm, hfd, hpos⟩
    rw [orthoMultiplicity_eq_card_unitDegWords hfm (hfd ▸ hd), Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos; simp only [Finset.mem_filter, mem_unitDegWords_iff] at hw
    exact ⟨w, ⟨hw.1.1, hw.1.2.trans hfd⟩, hw.2⟩
  · rintro ⟨w, ⟨hw_unit, hw_len⟩, rfl⟩
    have hfm := monic_continuant_of_isUnitDegWord hw_unit
    have hfd := (natDegree_continuant_of_isUnitDegWord hw_unit).trans hw_len
    refine ⟨hfm, hfd, ?_⟩
    rw [orthoMultiplicity_eq_card_unitDegWords hfm (hfd ▸ hd), Finset.card_pos]
    exact ⟨w, Finset.mem_filter.mpr
      ⟨mem_unitDegWords_iff.mpr ⟨hw_unit, (natDegree_continuant_of_isUnitDegWord hw_unit).symm⟩,
        rfl⟩⟩

section Table1

private def boolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (boolWords d).map (false :: ·) ++ (boolWords d).map (true :: ·)

private noncomputable def boolWordToWord : List Bool → List F2Poly
  | [] => []
  | b :: bs => (if b then X + 1 else X) :: boolWordToWord bs

private lemma unitDegWords_eq_map_boolWords (d : ℕ) :
    unitDegWords d = ((boolWords d).map boolWordToWord).toFinset := by
  induction d with
  | zero =>
    ext w
    simp only [mem_unitDegWords_iff, isUnitDegWord_def, boolWords, List.map_singleton,
      boolWordToWord, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton,
      List.length_eq_zero_iff]
    exact ⟨fun h ↦ h.2, fun hw ↦ by subst hw; exact ⟨fun _ ha ↦ absurd ha List.not_mem_nil, rfl⟩⟩
  | succ d ih =>
    ext w
    simp only [mem_unitDegWords_iff, isUnitDegWord_def, boolWords, List.mem_toFinset,
      List.mem_append, List.mem_map]
    constructor
    · rintro ⟨hw_unit, hlen⟩
      cases w with
      | nil => simp at hlen
      | cons a w' =>
        have hw' : w' ∈ unitDegWords d :=
          mem_unitDegWords_iff.mpr
            ⟨(isUnitDegWord_def _).mpr fun b hb ↦ hw_unit b (List.mem_cons_of_mem a hb),
              by simpa using hlen⟩
        rw [ih, List.mem_toFinset, List.mem_map] at hw'
        obtain ⟨bs, hbs, rfl⟩ := hw'
        rcases hw_unit a List.mem_cons_self with rfl | rfl
        · exact ⟨false :: bs, Or.inl ⟨bs, hbs, rfl⟩, rfl⟩
        · exact ⟨true :: bs, Or.inr ⟨bs, hbs, rfl⟩, rfl⟩
    · rintro ⟨bs, (⟨bs', hbs', rfl⟩ | ⟨bs', hbs', rfl⟩), rfl⟩
      · have hw' : boolWordToWord bs' ∈ unitDegWords d := by
          rw [ih, List.mem_toFinset, List.mem_map]; exact ⟨bs', hbs', rfl⟩
        obtain ⟨hwu, hlen⟩ := mem_unitDegWords_iff.mp hw'
        refine ⟨fun b hb ↦ ?_, by simp [boolWordToWord, hlen]⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact (isUnitDegWord_def _).mp hwu b hb'
      · have hw' : boolWordToWord bs' ∈ unitDegWords d := by
          rw [ih, List.mem_toFinset, List.mem_map]; exact ⟨bs', hbs', rfl⟩
        obtain ⟨hwu, hlen⟩ := mem_unitDegWords_iff.mp hw'
        refine ⟨fun b hb ↦ ?_, by simp [boolWordToWord, hlen]⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inr rfl
        · exact (isUnitDegWord_def _).mp hwu b hb'

private def boolPolyAdd : List (ZMod 2) → List (ZMod 2) → List (ZMod 2)
  | [], q => q
  | p, [] => p
  | a :: p', b :: q' => (a + b) :: boolPolyAdd p' q'

private def boolLetterMul (b : Bool) (p : List (ZMod 2)) : List (ZMod 2) :=
  if b then boolPolyAdd (0 :: p) p else 0 :: p

private def boolContinuant : List Bool → List (ZMod 2)
  | [] => [1]
  | [b] => if b then [1, 1] else [0, 1]
  | a :: b :: rest =>
    boolPolyAdd (boolLetterMul a (boolContinuant (b :: rest))) (boolContinuant rest)

private noncomputable def listToF2Poly : List (ZMod 2) → F2Poly
  | [] => 0
  | c :: cs => C c + X * listToF2Poly cs

private lemma listToF2Poly_boolPolyAdd :
    ∀ p q : List (ZMod 2), listToF2Poly (boolPolyAdd p q) = listToF2Poly p + listToF2Poly q
  | [], q => by simp [boolPolyAdd, listToF2Poly]
  | a :: p', [] => by simp [boolPolyAdd, listToF2Poly]
  | a :: p', b :: q' => by
    simp only [boolPolyAdd, listToF2Poly, map_add, listToF2Poly_boolPolyAdd p' q']; ring

private lemma listToF2Poly_boolLetterMul (b : Bool) (p : List (ZMod 2)) :
    listToF2Poly (boolLetterMul b p) = (if b then X + 1 else X) * listToF2Poly p := by
  cases b
  · simp [boolLetterMul, listToF2Poly]
  · simp only [boolLetterMul, ↓reduceIte, listToF2Poly_boolPolyAdd, listToF2Poly, map_zero,
      zero_add]; ring

private lemma listToF2Poly_boolContinuant :
    ∀ bs : List Bool,
      listToF2Poly (boolContinuant bs) = GenContFract.continuant (boolWordToWord bs)
  | [] => by simp [boolContinuant, listToF2Poly, boolWordToWord]
  | [b] => by cases b <;> simp [boolContinuant, listToF2Poly, boolWordToWord, add_comm]
  | a :: b :: rest => by
    simp only [boolContinuant, boolWordToWord, GenContFract.continuant_cons_cons,
      listToF2Poly_boolPolyAdd, listToF2Poly_boolLetterMul,
      listToF2Poly_boolContinuant (b :: rest), listToF2Poly_boolContinuant rest]

private lemma length_boolContinuant :
    ∀ bs : List Bool, (boolContinuant bs).length = bs.length + 1
  | [] => rfl
  | [b] => by cases b <;> rfl
  | a :: b :: rest => by
    have hlen_add : ∀ p q : List (ZMod 2), (boolPolyAdd p q).length = max p.length q.length := by
      intro p; induction p with
      | nil => intro q; simp [boolPolyAdd]
      | cons x xs ih =>
        intro q; cases q with
        | nil => simp [boolPolyAdd]
        | cons y ys => simp [boolPolyAdd, ih ys]
    have hlen_mul : ∀ (c : Bool) (p : List (ZMod 2)),
        (boolLetterMul c p).length = p.length + 1 := by
      intro c p; cases c <;> simp [boolLetterMul, hlen_add]
    simp only [boolContinuant, hlen_add, hlen_mul,
      length_boolContinuant (b :: rest), length_boolContinuant rest, List.length_cons]
    omega

private lemma listToF2Poly_injOn_fixed_length {n : ℕ} :
    Set.InjOn listToF2Poly {p : List (ZMod 2) | p.length = n} := by
  induction n with
  | zero =>
    intro p hp q hq _
    simp only [Set.mem_ofPred_eq, List.length_eq_zero_iff] at hp hq; rw [hp, hq]
  | succ n ih =>
    intro p hp q hq heq; cases p with
    | nil => simp at hp
    | cons a p' =>
      cases q with
      | nil => simp at hq
      | cons b q' =>
        simp only [listToF2Poly] at heq
        have hc0 : a = b := by
          have := congrArg (fun f : F2Poly ↦ f.coeff 0) heq; simpa using this
        subst hc0
        rw [ih (by simpa using hp) (by simpa using hq)
          (mul_left_cancel₀ X_ne_zero (add_left_cancel heq))]

private lemma length_mem_boolWords :
    ∀ (d : ℕ) (bs : List Bool), bs ∈ boolWords d → bs.length = d
  | 0, bs, hbs => by simp [boolWords] at hbs; simp [hbs]
  | d + 1, bs, hbs => by
    simp only [boolWords, List.mem_append, List.mem_map] at hbs
    rcases hbs with ⟨bs', hbs', rfl⟩ | ⟨bs', hbs', rfl⟩ <;> simp [length_mem_boolWords d bs' hbs']

private lemma posOrthoCount_eq_nodup_boolContinuant {d : ℕ} (hd : 1 ≤ d) :
    posOrthoCount d = ((boolWords d).map boolContinuant).dedup.length := by
  classical
  rw [posOrthoCount_eq_card_image_continuant hd, unitDegWords_eq_map_boolWords]
  have himg : ((boolWords d).map boolWordToWord).toFinset.image GenContFract.continuant =
      (((boolWords d).map boolContinuant).dedup.map listToF2Poly).toFinset := by
    ext f; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_dedup]
    exact ⟨by
        rintro ⟨_, ⟨bs, hbs, rfl⟩, rfl⟩
        exact ⟨boolContinuant bs, ⟨bs, hbs, rfl⟩, listToF2Poly_boolContinuant bs⟩,
      by
        rintro ⟨_, ⟨bs, hbs, rfl⟩, rfl⟩
        exact ⟨boolWordToWord bs, ⟨bs, hbs, rfl⟩, (listToF2Poly_boolContinuant bs).symm⟩⟩
  rw [himg, List.toFinset_card_of_nodup]
  · simp
  · refine (List.nodup_dedup _).map_on fun p hp q hq heq ↦ ?_
    rw [List.mem_dedup, List.mem_map] at hp hq
    obtain ⟨bs1, hbs1, rfl⟩ := hp; obtain ⟨bs2, hbs2, rfl⟩ := hq
    exact listToF2Poly_injOn_fixed_length (n := d + 1)
      (by simp [length_boolContinuant, length_mem_boolWords d bs1 hbs1])
      (by simp [length_boolContinuant, length_mem_boolWords d bs2 hbs2]) heq

/-- Exact count of monic polynomials of degree `1` over $\mathbb{F}_2$ with positive orthogonal
multiplicity: `posOrthoCount 1 = 2`. -/
theorem posOrthoCount_one : posOrthoCount 1 = 2 := by
  rw [posOrthoCount_eq_nodup_boolContinuant le_rfl]; decide

/-- Exact count of monic polynomials of degree `2` over $\mathbb{F}_2$ with positive orthogonal
multiplicity: `posOrthoCount 2 = 3`. -/
theorem posOrthoCount_two : posOrthoCount 2 = 3 := by
  rw [posOrthoCount_eq_nodup_boolContinuant (by decide)]; decide

/-- Exact count of monic polynomials of degree `3` over $\mathbb{F}_2$ with positive orthogonal
multiplicity: `posOrthoCount 3 = 6`. -/
theorem posOrthoCount_three : posOrthoCount 3 = 6 := by
  rw [posOrthoCount_eq_nodup_boolContinuant (by decide)]; decide

/-- Exact count of monic polynomials of degree `4` over $\mathbb{F}_2$ with positive orthogonal
multiplicity: `posOrthoCount 4 = 9`. -/
theorem posOrthoCount_four : posOrthoCount 4 = 9 := by
  rw [posOrthoCount_eq_nodup_boolContinuant (by decide)]; decide

end Table1

end Papers.arxiv_2610_02352
