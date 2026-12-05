module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.AlgebraHelpers
public import Papers.arxiv_2609_09222.CyclicAndProducts
public import Papers.arxiv_2609_09222.CartesianProducts
public import Papers.arxiv_2609_09222.ElementaryAbelian
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finiteness
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Algebras of Abelian Cayley Graphs: Worked Examples (Part 2)

This module formalizes Section 23 (non-standard connection sets), the Galois-orbit degree-bucket
summary of Figure 2 (`fig:dim-bars`), and the worked data tables in Appendices A and B
(`tab:extended`, `tab:data`) of `arXiv:2609.09222`:

1. **Section 23**: Paley graphs $P(p)$ for primes $p \equiv 1 \pmod 4$
   (`example_paley_graph`) and the multi-generator circulant
   $\mathrm{Cay}(\mathbb{Z}/9\mathbb{Z}, \{1, -1, 3, -3\})$ (`example_ZMod9_circulant`).
2. **Galois-orbit dimension sums (`rationalOrbitDimSum`, `quadraticOrbitDimSum`,
   `higherOrbitDimSum`, `orbitDimSums_of_algEquiv`)**: sums of degrees of linear, quadratic, and
   higher-degree Galois orbits, transferred across Wedderburn decompositions into field products.
3. **Figure 2 and Appendices A–B entries**: cyclic cycles $C_3, C_4, C_5, C_6, C_7, C_8, C_{10},
   C_{11}, C_{12}, C_{15}$ (`fig_dim_bars_cyclic`, `appendix_table_cyclic_small`), the elementary
   abelian grid $(\mathbb{Z}/5\mathbb{Z})^2$ (`fig_dim_bars_elem_Z5Z5`), and Cartesian-product
   examples (`zmod3_eigenvalues`, `zmod2_eigenvalues`, `K33_ZMod6_eigenvalues`,
   `example_Z4_prod_Z4`, `example_Z3_prod_Z3`, `example_Z2_prod_Z6_S4`, `example_C6_box_C6`).

## Main declarations

- `Papers.arxiv_2609_09222.example_paley_graph`,
  `Papers.arxiv_2609_09222.example_ZMod9_circulant`.
- `Papers.arxiv_2609_09222.rationalOrbitDimSum`,
  `Papers.arxiv_2609_09222.quadraticOrbitDimSum`,
  `Papers.arxiv_2609_09222.higherOrbitDimSum`,
  `Papers.arxiv_2609_09222.orbitDimSums_of_algEquiv`.
- `Papers.arxiv_2609_09222.fig_dim_bars_cyclic`,
  `Papers.arxiv_2609_09222.appendix_table_cyclic_small`,
  `Papers.arxiv_2609_09222.fig_dim_bars_elem_Z5Z5`.
- `Papers.arxiv_2609_09222.zmod3_eigenvalues`, `Papers.arxiv_2609_09222.zmod2_eigenvalues`,
- `Papers.arxiv_2609_09222.K33_ZMod6_eigenvalues`,
- `Papers.arxiv_2609_09222.example_Z4_prod_Z4`, `Papers.arxiv_2609_09222.example_Z3_prod_Z3`,
- `Papers.arxiv_2609_09222.example_Z2_prod_Z6_S4`,
  `Papers.arxiv_2609_09222.example_C6_box_C6`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`):
Figure 2, Section 23, Appendix A, and Appendix B.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Private Helpers for Complex Character Sums and Minimal Polynomials -/

section Helpers

private lemma exists_ne_zero_addChar_complex {G : Type*} [AddCommGroup G] [Fintype G]
    (hcard : 1 < Fintype.card G) :
    (Finset.univ.filter (fun χ : AddChar G ℂ ↦ χ ≠ 0)).Nonempty := by
  classical
  have hfin_eq : Fintype.card (AddChar G ℂ) = Fintype.card G := by
    have h1 := Module.finrank_eq_card_basis (AddChar.complexBasis G)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    exact h1.symm
  have hnontriv : Nontrivial (AddChar G ℂ) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hfin_eq ▸ hcard)
  obtain ⟨χ, hχ⟩ := exists_ne (0 : AddChar G ℂ)
  exact ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩⟩

private lemma aeval_charSum_minpoly_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (ψ : AddChar G ℂ) :
    Polynomial.aeval (charSum S ψ)
      (minpoly ℚ ((addCayley (S : Set G)).adjMatrix ℚ)) = 0 := by
  let p := minpoly ℚ ((addCayley (S : Set G)).adjMatrix ℚ)
  let AC := (addCayley (S : Set G)).adjMatrix ℂ
  have hAC : AC = ((addCayley (S : Set G)).adjMatrix ℚ).map (algebraMap ℚ ℂ) := by
    ext u v; simp [AC, adjMatrix_apply]
  have haev_AC : Polynomial.aeval AC (p.map (algebraMap ℚ ℂ)) = 0 := by
    rw [hAC, aeval_matrix_map_alg (algebraMap ℚ ℂ) _ p, minpoly.aeval ℚ _]
    ext; simp
  have hmulVec : ∀ g : ℂ[X],
      (Polynomial.aeval AC g) *ᵥ (ψ : G → ℂ) = g.eval (charSum S ψ) • (ψ : G → ℂ) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b iha ihb => simp [Matrix.add_mulVec, iha, ihb, add_smul]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_monomial, mul_smul]
      have hpow : (AC ^ n) *ᵥ (ψ : G → ℂ) = (charSum S ψ ^ n) • (ψ : G → ℂ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, adjMatrix_mulVec_addChar_complex S hS ψ,
            Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
      rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow]
  have h0 := congrFun (hmulVec (p.map (algebraMap ℚ ℂ))) (0 : G)
  rw [haev_AC, Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply,
    AddChar.map_zero_eq_one, smul_eq_mul, mul_one, Polynomial.eval_map,
    ← Polynomial.aeval_def] at h0
  exact h0.symm

private lemma exists_isPrimitiveRoot_of_isAlgClosed (K : Type*) [Field K] [CharZero K]
    [IsAlgClosed K] (n : ℕ) (hn : 0 < n) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  have hdeg : (Polynomial.cyclotomic n K).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.cyclotomic_ne_zero n _),
      Polynomial.natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hn).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n K) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hn).mp hζ⟩

private lemma pairwise_coprime_monic_irred {ι : Type*} {f : ι → ℚ[X]}
    (hmon : ∀ i, (f i).Monic) (hirr : ∀ i, Irreducible (f i))
    (hInj : Function.Injective f) : Pairwise (Function.onFun IsCoprime f) := fun i j hij ↦
  (hirr i).coprime_iff_not_dvd.mpr fun hdvd ↦ hij <| hInj <| by
    rcases (hirr j).dvd_iff.mp hdvd with hu | ha
    · exact ((hirr i).not_isUnit hu).elim
    · exact Polynomial.eq_of_monic_of_associated (hmon i) (hmon j) ha.symm

private lemma finrank_quotient_span_eq {p : ℚ[X]} (hp : p.Monic) :
    Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {p}) = p.natDegree := by
  let eAdj : AdjoinRoot p ≃ₗ[ℚ] (ℚ[X] ⧸ Ideal.span {p}) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [← eAdj.finrank_eq, (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

private def piSumAlgEquivProd (R : Type*) [CommSemiring R] {α β : Type*}
    (F : α ⊕ β → Type*) [∀ x, Semiring (F x)] [∀ x, Algebra R (F x)] :
    (∀ x : α ⊕ β, F x) ≃ₐ[R] (∀ a : α, F (.inl a)) × (∀ b : β, F (.inr b)) where
  toFun f := (fun a ↦ f (.inl a), fun b ↦ f (.inr b))
  invFun p x := match x with
    | .inl a => p.1 a
    | .inr b => p.2 b
  left_inv f := funext fun x ↦ by cases x <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma cube_sub_one_mul_pow_three {K : Type*} [CommRing K] {z w : K} (hw : z * w = 1) :
    z ^ 3 * ((z + w - 1) ^ 3 + 3 * (z + w - 1) ^ 2 - 1) = z ^ 6 + z ^ 3 + 1 := by
  calc z ^ 3 * ((z + w - 1) ^ 3 + 3 * (z + w - 1) ^ 2 - 1)
      = z ^ 6 + z ^ 3 + (z * w) ^ 3 + 3 * z ^ 2 * (z ^ 2 + z * w) * (z * w - 1) := by ring
    _ = z ^ 6 + z ^ 3 + 1 := by rw [hw, sub_self, mul_zero, add_zero, one_pow]

end Helpers

/-! ### Section 23: Non-standard Connection Sets and Character Sums -/

section Section23Examples

/-- Paley graph eigenvalues and rational spectral algebra: for a
prime $p \equiv 1 \pmod 4$, $P(p) = \mathrm{Cay}(\mathbb{Z}/p\mathbb{Z}, (\mathbb{F}_p^*)^2)$ is
symmetric of degree $(p - 1)/2$, every non-principal character sum $\lambda_\chi$ satisfies
$\lambda_\chi^2 + \lambda_\chi - (p - 1)/4 = 0$, and
$\mathcal{A}_{\mathbb{Q}}(P(p)) \simeq_a[\mathbb{Q}] \mathbb{Q} \times
\mathbb{Q}[X]/(X^2 + X - (p - 1)/4)$ of dimension $3$ with $4$ idempotents. -/
theorem example_paley_graph (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    let S : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0 ∧ IsSquare x)
    IsSymmetricConnectionSet (S : Set (ZMod p)) ∧
    S.card = (p - 1) / 2 ∧
    (∀ χ : AddChar (ZMod p) ℂ, χ ≠ 0 →
      (charSum S χ) ^ 2 + charSum S χ - (((p - 1) / 4 : ℕ) : ℂ) = 0) ∧
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod p))) ≃ₐ[ℚ]
      ℚ × (ℚ[X] ⧸ Ideal.span {X ^ 2 + X - C (((p - 1) / 4 : ℕ) : ℚ)})) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod p)))) = 3 ∧
    ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod p))) //
        IsIdempotentElem e}],
      @Fintype.card _ instF = 4 := by
  classical
  intro S
  have hp_prime : p.Prime := Fact.out
  have hp_ge5 : 5 ≤ p := by have := hp_prime.two_le; omega
  have hneg1_sq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hS_sym : IsSymmetricConnectionSet (S : Set (ZMod p)) := by
    refine isSymmetricConnectionSet_of_finset S (by simp [S]) fun x hx ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨r, hr⟩ := hneg1_sq
    obtain ⟨y, hy⟩ := hx.2
    exact ⟨neg_ne_zero.mpr hx.1,
      ⟨r * y, by linear_combination y ^ 2 * hr + (-1 : ZMod p) * hy⟩⟩
  have hchar_ne2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hq_val : ∀ x : ZMod p,
      (if x ∈ S then (2 : ℤ) else 0) =
        (if x = 0 then 0 else 1) + quadraticChar (ZMod p) x := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [S]
    · by_cases hsq : IsSquare x
      · have hm : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, hsq⟩
        simp [hm, hx0, (quadraticChar_one_iff_isSquare hx0).mpr hsq]
      · have hm : x ∉ S := fun h ↦ hsq (Finset.mem_filter.mp h).2.2
        simp [hm, hx0, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  have hScard : S.card = (p - 1) / 2 := by
    have hsum : ∑ x : ZMod p, (if x ∈ S then (2 : ℤ) else 0) =
        ∑ x : ZMod p, ((if x = 0 then (0 : ℤ) else 1) + quadraticChar (ZMod p) x) :=
      Finset.sum_congr rfl fun x _ ↦ hq_val x
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card,
      MulChar.sum_eq_zero_of_ne_one (quadraticChar_ne_one hchar_ne2), add_zero] at hsum
    omega
  have hquad_eq : ∀ χ : AddChar (ZMod p) ℂ, χ ≠ 0 →
      (charSum S χ) ^ 2 + charSum S χ - (((p - 1) / 4 : ℕ) : ℂ) = 0 := by
    intro χ hχ
    let ψ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    have hsum_gauss : 2 * charSum S χ + 1 = gaussSum ψ χ := by
      have h1 : ∑ x : ZMod p, ((if x ∈ S then (2 : ℂ) else 0) * χ x) =
          ∑ x : ZMod p, (((if x = 0 then (0 : ℂ) else 1) + ψ x) * χ x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          have hq := congrArg (Int.castRingHom ℂ) (hq_val x)
          simp only [apply_ite (Int.castRingHom ℂ), map_add, map_zero, map_one, map_ofNat] at hq
          change (if x ∈ S then (2 : ℂ) else 0) * χ x =
            ((if x = 0 then (0 : ℂ) else 1) +
              (Int.castRingHom ℂ) (quadraticChar (ZMod p) x)) * χ x
          rw [hq]
      have hlhs : ∑ x : ZMod p, ((if x ∈ S then (2 : ℂ) else 0) * χ x) = 2 * charSum S χ := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, charSum_def,
          Finset.mul_sum]
      have hrhs : ∑ x : ZMod p, (((if x = 0 then (0 : ℂ) else 1) + ψ x) * χ x) =
          gaussSum ψ χ - 1 := by
        simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, Finset.sum_ite,
          Finset.sum_const_zero, zero_add, Finset.filter_ne']
        have htot0 : ∑ x : ZMod p, χ x = 0 := by
          rw [@AddChar.sum_eq_ite _ _ _ _ _ _ χ (Classical.decEq _ χ 0),
            ite_eq_right_iff.mpr fun h ↦ (hχ h).elim]
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ χ x) (Finset.mem_univ (0 : ZMod p)),
          AddChar.map_zero_eq_one] at htot0
        rw [eq_neg_of_add_eq_zero_right htot0]
        change -1 + gaussSum ψ χ = gaussSum ψ χ - 1; ring
      rw [hlhs, hrhs] at h1; linear_combination h1
    have hψ_ne1 : ψ ≠ 1 :=
      (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hchar_ne2)
    have hψ_quad : ψ.IsQuadratic := fun x ↦ by
      rcases quadraticChar_isQuadratic (ZMod p) x with h | h | h <;> simp [ψ, h]
    have hgsq := gaussSum_sq hψ_ne1 hψ_quad (AddChar.IsPrimitive.of_ne_one hχ)
    have hψ_neg1 : ψ (-1) = 1 := by
      simp [ψ, (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr hneg1_sq]
    rw [← hsum_gauss, hψ_neg1, one_mul, ZMod.card] at hgsq
    have hp_cast : (p : ℂ) = 4 * (((p - 1) / 4 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (show p = 4 * ((p - 1) / 4) + 1 by omega)
    rw [hp_cast] at hgsq
    linear_combination (1 / 4 : ℂ) * hgsq
  let d₀ : ℚ := ((p - 1) / 2 : ℕ)
  let c₀ : ℚ := ((p - 1) / 4 : ℕ)
  let q_poly : ℚ[X] := X ^ 2 + X - C c₀
  have hdeg_q : q_poly.natDegree = 2 := by
    have hlt : (X - C c₀ : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      rw [natDegree_X_pow]
      exact (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨by simp, by simp⟩)
    rw [show q_poly = X ^ 2 + (X - C c₀) by dsimp [q_poly]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hmon_q : q_poly.Monic := by
    rw [show q_poly = X ^ 2 + (X - C c₀) by dsimp [q_poly]; ring]
    exact Polynomial.monic_X_pow_add ((Polynomial.degree_sub_le _ _).trans_lt
      (max_lt_iff.mpr ⟨Polynomial.degree_X_le.trans_lt (by decide),
        Polynomial.degree_C_le.trans_lt (by decide)⟩))
  have hirr_q : Irreducible q_poly := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg_q]; decide) fun r hr ↦ ?_
    simp only [q_poly, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
    have hp_q : (p : ℚ) = 4 * c₀ + 1 := by
      dsimp [c₀]; exact_mod_cast (show p = 4 * ((p - 1) / 4) + 1 by omega)
    have hsq : (2 * r + 1) ^ 2 = (p : ℚ) := by linarith
    have hnum : (2 * r.num + (r.den : ℤ)) ^ 2 = (p : ℤ) * (r.den : ℤ) ^ 2 := by
      have h1 : ((2 * r + 1) * (r.den : ℚ)) ^ 2 = (p : ℚ) * (r.den : ℚ) ^ 2 := by
        rw [mul_pow, hsq]
      rw [add_mul, mul_assoc, Rat.mul_den_eq_num, one_mul] at h1; exact_mod_cast h1
    obtain ⟨k, hk⟩ := Int.Prime.dvd_pow' hp_prime ⟨(r.den : ℤ) ^ 2, hnum⟩
    have hp_ne0_z : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp_prime.ne_zero
    have hden_eq : (r.den : ℤ) ^ 2 = (p : ℤ) * k ^ 2 := mul_left_cancel₀ hp_ne0_z (by
      calc (p : ℤ) * (r.den : ℤ) ^ 2 = (2 * r.num + (r.den : ℤ)) ^ 2 := hnum.symm
        _ = (p : ℤ) * ((p : ℤ) * k ^ 2) := by rw [hk]; ring)
    obtain ⟨m, hm⟩ := Int.Prime.dvd_pow' hp_prime ⟨k ^ 2, hden_eq⟩
    have hp_dvd_2num : (p : ℤ) ∣ 2 * r.num := ⟨k - m, by linarith⟩
    have hp_dvd_num' : (p : ℤ) ∣ r.num := by
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)).dvd_mul.mp
          hp_dvd_2num with h2p | h
      · have := Int.le_of_dvd (by norm_num) h2p; omega
      · exact h
    exact hp_prime.not_dvd_one (r.reduced ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp (by simpa using hp_dvd_num')) (Int.natCast_dvd_natCast.mp ⟨m, hm⟩))
  let f : Fin 2 → ℚ[X] := ![X - C d₀, q_poly]
  have hprod : (∏ i : Fin 2, f i) = (X - C d₀) * q_poly := by simp [Fin.prod_univ_two, f]
  have hmon : ∀ i : Fin 2, (f i).Monic := fun i ↦ by
    fin_cases i; exacts [monic_X_sub_C d₀, hmon_q]
  have hirr : ∀ i : Fin 2, Irreducible (f i) := fun i ↦ by
    fin_cases i; exacts [Polynomial.irreducible_X_sub_C d₀, hirr_q]
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_monic_irred hmon hirr fun i j heq ↦ by
      have hdeg := congrArg Polynomial.natDegree heq
      fin_cases i <;> fin_cases j <;> simp [f, hdeg_q] at hdeg ⊢
  have haev_Q : Polynomial.aeval ((addCayley (S : Set (ZMod p))).adjMatrix ℚ)
      (∏ i : Fin 2, f i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_sym _ fun χ ↦ ?_
    rw [hprod]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      q_poly, Polynomial.map_add, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero]
    by_cases hχ0 : χ = 0
    · left; subst hχ0; rw [charSum_zero_eq_card, hScard, sub_eq_zero]; rfl
    · right; exact hquad_eq χ hχ0
  have hdvd₂ : (∏ i : Fin 2, f i) ∣
      minpoly ℚ ((addCayley (S : Set (ZMod p))).adjMatrix ℚ) := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ ?_
    fin_cases i
    · have h0 := aeval_charSum_minpoly_eq_zero hS_sym (0 : AddChar (ZMod p) ℂ)
      rw [charSum_zero_eq_card, hScard] at h0
      have hd₀_C : ((p - 1) / 2 : ℕ) = (algebraMap ℚ ℂ d₀ : ℂ) := by simp [d₀]
      rw [hd₀_C, Polynomial.aeval_algebraMap_apply] at h0
      exact Polynomial.dvd_iff_isRoot.mpr
        ((FaithfulSMul.algebraMap_injective ℚ ℂ) (by simpa using h0))
    · have : NeZero p := ⟨hp_prime.ne_zero⟩
      obtain ⟨χ₁, hχ₁⟩ := exists_ne_zero_addChar_complex (G := ZMod p) (by rw [ZMod.card]; omega)
      have hlam₁_root : Polynomial.aeval (charSum S χ₁) q_poly = 0 := by
        dsimp [q_poly]
        simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact hquad_eq χ₁ (Finset.mem_filter.mp hχ₁).2
      have hmin_lam₁ : minpoly ℚ (charSum S χ₁) = q_poly :=
        (minpoly.eq_of_irreducible_of_monic hirr_q hlam₁_root hmon_q).symm
      change q_poly ∣ _
      rw [← hmin_lam₁]
      exact minpoly.dvd ℚ _ (aeval_charSum_minpoly_eq_zero hS_sym χ₁)
  have hmin_eq : minpoly ℚ ((addCayley (S : Set (ZMod p))).adjMatrix ℚ) = ∏ i : Fin 2, f i :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmon i)
      (associated_of_dvd_dvd (minpoly.dvd ℚ _ haev_Q) hdvd₂)
  let F2 : Fin 2 → Type
    | ⟨0, _⟩ => ℚ
    | ⟨1, _⟩ => ℚ[X] ⧸ Ideal.span {q_poly}
  let _ : ∀ i : Fin 2, Ring (F2 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ => inferInstance
  let _ : ∀ i : Fin 2, Algebra ℚ (F2 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ => inferInstance
  let factorEq : ∀ i : Fin 2, (ℚ[X] ⧸ Ideal.span {f i}) ≃ₐ[ℚ] F2 i
    | ⟨0, _⟩ =>
      (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ d₀)
    | ⟨1, _⟩ => Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])
  let e : spectralAlgebra ℚ (addCayley (S : Set (ZMod p))) ≃ₐ[ℚ]
      ℚ × (ℚ[X] ⧸ Ideal.span {q_poly}) :=
    (spectralAlgebraEquivQuotientMinpoly ℚ (addCayley (S : Set (ZMod p)))).trans
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin_eq])).trans
        ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans
          ((AlgEquiv.piCongrRight factorEq).trans (twoFactorProdAlgEquiv ℚ (F := F2)))))
  have hfin : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod p)))) = 3 := by
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly, hmin_eq, hprod,
      Polynomial.natDegree_mul (X_sub_C_ne_zero d₀) hirr_q.ne_zero,
      Polynomial.natDegree_X_sub_C, hdeg_q]
  refine ⟨hS_sym, hScard, hquad_eq, ⟨e⟩, hfin, ?_⟩
  intro instF
  have horb : (orbitPartition ℚ (ZMod p) S).card = 2 := by
    simpa using card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS_sym (by simp; omega) f hirr hmin_eq
  rw [card_isIdempotentElem_spectralAlgebra (instF := instF) ℚ hS_sym (by simp; omega), horb]
  norm_num

/-- Multi-generator circulant on $\mathbb{Z}/9\mathbb{Z}$: for
$G = \mathbb{Z}/9\mathbb{Z}$ and $S = \{1, -1, 3, -3\}$,
$\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/9\mathbb{Z}, S)) \simeq_a[\mathbb{Q}]
\mathbb{Q} \times \mathbb{Q} \times \mathbb{Q}(\zeta_9)^+$, of dimension $5$ with $2^3 = 8$
idempotents. -/
theorem example_ZMod9_circulant :
    let S : Finset (ZMod 9) := {1, -1, 3, -3}
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 9))) ≃ₐ[ℚ]
      ℚ × ℚ × NumberField.maximalRealSubfield (CyclotomicField 9 ℚ)) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 9)))) = 5 ∧
    ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 9))) //
        IsIdempotentElem e}],
      @Fintype.card _ instF = 8 := by
  classical
  intro S
  have hS_sym : IsSymmetricConnectionSet (S : Set (ZMod 9)) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  let q_cubic : ℚ[X] := X ^ 3 + 3 * X ^ 2 - 1
  have hdeg_cubic : q_cubic.natDegree = 3 := by
    have hlt : (3 * X ^ 2 - 1 : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree := by
      rw [natDegree_X_pow]
      exact (natDegree_sub_le _ _).trans_lt (max_lt_iff.mpr
        ⟨(natDegree_C_mul_le (3 : ℚ) (X ^ 2)).trans_lt (by rw [natDegree_X_pow]; decide),
          by simp⟩)
    rw [show q_cubic = X ^ 3 + (3 * X ^ 2 - 1) by dsimp [q_cubic]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hmon_cubic : q_cubic.Monic := by
    rw [show q_cubic = X ^ 3 + (3 * X ^ 2 - 1) by dsimp [q_cubic]; ring]
    exact Polynomial.monic_X_pow_add ((Polynomial.degree_sub_le _ _).trans_lt (max_lt_iff.mpr
      ⟨(Polynomial.degree_C_mul_X_pow_le 2 3).trans_lt (by decide),
       Polynomial.degree_one_le.trans_lt (by decide)⟩))
  have hirr_cubic : Irreducible q_cubic := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg_cubic]; decide) fun r hr ↦ ?_
    simp only [q_cubic, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one] at hr
    have hint : r.num ^ 3 + 3 * r.num ^ 2 * (r.den : ℤ) - (r.den : ℤ) ^ 3 = 0 := by
      have hm : (r * (r.den : ℚ)) ^ 3 + 3 * (r * (r.den : ℚ)) ^ 2 * (r.den : ℚ) -
          (r.den : ℚ) ^ 3 = 0 := by
        linear_combination congrArg (fun x : ℚ ↦ x * (r.den : ℚ) ^ 3) hr
      rw [Rat.mul_den_eq_num] at hm; exact_mod_cast hm
    have hnum_dvd : r.num ∣ (r.den : ℤ) ^ 3 :=
      ⟨r.num ^ 2 + 3 * r.num * (r.den : ℤ), by linarith⟩
    have hden_dvd : (r.den : ℤ) ∣ r.num ^ 3 :=
      ⟨(r.den : ℤ) ^ 2 - 3 * r.num ^ 2, by linarith⟩
    have hnum_u : r.num.natAbs = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right 3 r.reduced) (dvd_refl _)
        (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hnum_dvd)
    have hden_u : r.den = 1 :=
      Nat.eq_one_of_dvd_coprimes (Nat.Coprime.pow_right 3 r.reduced.symm) (dvd_refl _)
        (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hden_dvd)
    have hden_one : (r.den : ℤ) = 1 := by exact_mod_cast hden_u
    rcases Int.natAbs_eq_iff.mp hnum_u with h | h <;>
      rw [h, hden_one] at hint <;> norm_num at hint
  have hcharSum_z9 : ∀ χ : AddChar (ZMod 9) ℂ,
      charSum S χ = (χ 1 + (χ 1)⁻¹) + (χ 1 ^ 3 + (χ 1 ^ 3)⁻¹) := fun χ ↦ by
    have hs1 : S = insert 1 (insert (-1) (insert 3 {-3})) := rfl
    rw [charSum_def, hs1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h3 : χ 3 = χ 1 ^ 3 := by
      rw [show (3 : ZMod 9) = 3 • (1 : ZMod 9) from rfl, AddChar.map_nsmul_eq_pow]
    rw [AddChar.map_neg_eq_inv, h3, AddChar.map_neg_eq_inv, h3]
    ring
  let f : Fin 3 → ℚ[X] := ![X - C 4, X - C 1, q_cubic]
  have hprod : (∏ i : Fin 3, f i) = (X - C 4) * (X - C 1) * q_cubic := by
    simp [Fin.prod_univ_three, f, mul_assoc]
  have haev : Polynomial.aeval ((addCayley (S : Set (ZMod 9))).adjMatrix ℚ)
      (∏ i : Fin 3, f i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_sym _ fun χ ↦ ?_
    rw [hprod]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      q_cubic, Polynomial.map_add, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.map_ofNat, Polynomial.eval_ofNat, Polynomial.map_one, Polynomial.eval_one,
      map_one, mul_eq_zero]
    let ζ := χ 1
    have hζ9 : ζ ^ 9 = 1 := by simpa [ZMod.card] using addChar_apply_pow_card_eq_one χ 1
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hζ9; exact zero_ne_one hζ9
    have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) * (ζ ^ 6 + ζ ^ 3 + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 2 + ζ + 1) * (ζ ^ 6 + ζ ^ 3 + 1) = ζ ^ 9 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hζ9
    rw [hcharSum_z9 χ]
    rcases mul_eq_zero.mp hfac with h12 | h6
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; left
        have hζ1 : ζ = 1 := sub_eq_zero.mp h1
        simp [ζ, hζ1]; norm_num
      · left; right
        have hζ3 : ζ ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (ζ - 1) * h2)
        have hinv : ζ⁻¹ = ζ ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hζ3])
        change (ζ + ζ⁻¹) + (ζ ^ 3 + (ζ ^ 3)⁻¹) - 1 = 0
        rw [hζ3, inv_one, hinv]; linear_combination h2
    · right
      let η := ζ ^ 3
      have hη2 : η ^ 2 + η + 1 = 0 := by simpa [η, ← pow_mul] using h6
      have hη3 : η ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (η - 1) * hη2)
      have hη_inv : η⁻¹ = η ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hη3])
      have hη_sum : ζ ^ 3 + (ζ ^ 3)⁻¹ = -1 := by
        change η + η⁻¹ = -1; rw [hη_inv]; linear_combination hη2
      have hmul := cube_sub_one_mul_pow_three (mul_inv_cancel₀ hζ_ne)
      have hcub0 : (ζ + ζ⁻¹ - 1) ^ 3 + 3 * (ζ + ζ⁻¹ - 1) ^ 2 - 1 = 0 :=
        mul_left_cancel₀ (pow_ne_zero 3 hζ_ne) (by rw [hmul, h6, mul_zero])
      change ((ζ + ζ⁻¹) + (ζ ^ 3 + (ζ ^ 3)⁻¹)) ^ 3 +
        3 * ((ζ + ζ⁻¹) + (ζ ^ 3 + (ζ ^ 3)⁻¹)) ^ 2 - 1 = 0
      rw [hη_sum]; simpa [sub_eq_add_neg] using hcub0
  have hirr : ∀ i : Fin 3, Irreducible (f i) := fun i ↦ by
    fin_cases i
    exacts [Polynomial.irreducible_X_sub_C 4, Polynomial.irreducible_X_sub_C 1, hirr_cubic]
  have hmon : ∀ i : Fin 3, (f i).Monic := fun i ↦ by
    fin_cases i; exacts [monic_X_sub_C 4, monic_X_sub_C 1, hmon_cubic]
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_monic_irred hmon hirr fun i j heq ↦ by
      have h1 := congrArg (Polynomial.eval (1 : ℚ)) heq
      fin_cases i <;> fin_cases j <;> simp [f, q_cubic] at h1 <;> try norm_num at h1
      all_goals rfl
  have hdvd₂ : (∏ i : Fin 3, f i) ∣
      minpoly ℚ ((addCayley (S : Set (ZMod 9))).adjMatrix ℚ) := by
    obtain ⟨ζc, hζc⟩ := exists_isPrimitiveRoot_of_isAlgClosed ℂ 9 (by decide)
    have hζc6 : ζc ^ 6 + ζc ^ 3 + 1 = 0 := by
      have hmul : (ζc ^ 3 - 1) * (ζc ^ 6 + ζc ^ 3 + 1) = 0 := by
        calc (ζc ^ 3 - 1) * (ζc ^ 6 + ζc ^ 3 + 1) = ζc ^ 9 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hζc.pow_eq_one
      exact (mul_eq_zero.mp hmul).resolve_left
        (sub_ne_zero.mpr (hζc.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
    have hinv3 : (ζc ^ 3)⁻¹ = ζc ^ 6 :=
      inv_eq_of_mul_eq_one_right (by calc ζc ^ 3 * ζc ^ 6 = ζc ^ 9 := by ring
        _ = 1 := hζc.pow_eq_one)
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ hcop hij) fun i _ ↦ ?_
    fin_cases i
    · have h0 := aeval_charSum_minpoly_eq_zero hS_sym (0 : AddChar (ZMod 9) ℂ)
      have hcs0 : charSum S (0 : AddChar (ZMod 9) ℂ) = (algebraMap ℚ ℂ 4 : ℂ) := by
        rw [charSum_zero_eq_card, show S.card = 4 by decide]; simp
      rw [hcs0, Polynomial.aeval_algebraMap_apply] at h0
      exact Polynomial.dvd_iff_isRoot.mpr
        ((FaithfulSMul.algebraMap_injective ℚ ℂ) (by simpa using h0))
    · let ψ₃ : AddChar (ZMod 9) ℂ := zmodAddChar ζc hζc 3
      have hcs3 : charSum S ψ₃ = (algebraMap ℚ ℂ 1 : ℂ) := by
        rw [hcharSum_z9 ψ₃]
        have hψ₃_1 : ψ₃ 1 = ζc ^ 3 := by
          simp [ψ₃, show (3 : ZMod 9).val = 3 from rfl, show (1 : ZMod 9).val = 1 from rfl]
        have hpow3 : (ζc ^ 3) ^ 3 = 1 := by rw [← pow_mul]; exact hζc.pow_eq_one
        rw [hψ₃_1, hpow3, inv_one, hinv3, map_one]; linear_combination hζc6
      have h0 := aeval_charSum_minpoly_eq_zero hS_sym ψ₃
      rw [hcs3, Polynomial.aeval_algebraMap_apply] at h0
      exact Polynomial.dvd_iff_isRoot.mpr
        ((FaithfulSMul.algebraMap_injective ℚ ℂ) (by simpa using h0))
    · let ψ₁ : AddChar (ZMod 9) ℂ := zmodAddChar ζc hζc 1
      have hψ₁_1 : ψ₁ 1 = ζc := by simp [ψ₁, show (1 : ZMod 9).val = 1 from rfl]
      have hcs1 : charSum S ψ₁ = ζc + ζc⁻¹ - 1 := by
        rw [hcharSum_z9 ψ₁, hψ₁_1, hinv3]; linear_combination hζc6
      have haev_cs1 : Polynomial.aeval (charSum S ψ₁) q_cubic = 0 := by
        rw [hcs1]; dsimp [q_cubic]
        simp only [map_sub, map_add, map_pow, map_mul, Polynomial.aeval_X, map_ofNat, map_one]
        have hne_c : ζc ≠ 0 := hζc.ne_zero (by decide)
        have hmul := cube_sub_one_mul_pow_three (mul_inv_cancel₀ hne_c)
        exact mul_left_cancel₀ (pow_ne_zero 3 hne_c) (by rw [hmul, hζc6, mul_zero])
      have hmin_cs1 : minpoly ℚ (charSum S ψ₁) = q_cubic :=
        (minpoly.eq_of_irreducible_of_monic hirr_cubic haev_cs1 hmon_cubic).symm
      change q_cubic ∣ _
      rw [← hmin_cs1]
      exact minpoly.dvd ℚ _ (aeval_charSum_minpoly_eq_zero hS_sym ψ₁)
  have hmin : minpoly ℚ ((addCayley (S : Set (ZMod 9))).adjMatrix ℚ) = ∏ i : Fin 3, f i :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmon i)
      (associated_of_dvd_dvd (minpoly.dvd ℚ _ haev) hdvd₂)
  let L := CyclotomicField 9 ℚ
  let Kplus := NumberField.maximalRealSubfield L
  have : IsCyclotomicExtension {9} ℚ L :=
    @CyclotomicField.isCyclotomicExtension 9 inferInstance ℚ _ _
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {9} ℚ L
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let ζ : L := IsCyclotomicExtension.zeta 9 ℚ L
  have hζ : IsPrimitiveRoot ζ 9 := IsCyclotomicExtension.zeta_spec 9 ℚ L
  have hα_mem : ζ + ζ⁻¹ - 1 ∈ Kplus := by
    let S₁ : Finset (ZMod 9) := {1, -1}
    have hS₁_sym : IsSymmetricConnectionSet (S₁ : Set (ZMod 9)) :=
      isSymmetricConnectionSet_of_finset S₁ (by decide) (by decide)
    have hcs : charSum S₁ (zmodAddChar ζ hζ 1) = ζ + ζ⁻¹ := by
      rw [charSum_def, Finset.sum_pair (by decide : (1 : ZMod 9) ≠ -1)]
      change ζ ^ ((1 : ZMod 9).val * (1 : ZMod 9).val) +
        ζ ^ ((1 : ZMod 9).val * (-1 : ZMod 9).val) = _
      rw [show (1 : ZMod 9).val = 1 from rfl, show (-1 : ZMod 9).val = 8 from rfl,
        one_mul, one_mul, pow_one]
      congr 1; apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, show 8 + 1 = 9 from rfl, hζ.pow_eq_one]
    exact sub_mem (hcs ▸ charSum_mem_maximalRealSubfield hS₁_sym (zmodAddChar ζ hζ 1))
      (one_mem Kplus)
  let α : Kplus := ⟨ζ + ζ⁻¹ - 1, hα_mem⟩
  have haev_α : Polynomial.aeval α q_cubic = 0 := by
    apply Subtype.ext; dsimp [q_cubic]
    simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, map_mul, map_ofNat, map_one]
    change (ζ + ζ⁻¹ - 1) ^ 3 + 3 * (ζ + ζ⁻¹ - 1) ^ 2 - 1 = 0
    have hcyc : Polynomial.eval ζ (Polynomial.cyclotomic 9 L) = 0 :=
      (Polynomial.isRoot_cyclotomic_iff.mpr hζ).eq_zero
    have hcyc9 : Polynomial.cyclotomic 9 L = X ^ 6 + X ^ 3 + 1 := by
      have h := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := L) Nat.prime_three (n := 1)
      rw [show (3 : ℕ) ^ (1 + 1) = 9 from rfl] at h
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hcyc9] at hcyc
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hcyc
    have hne_z : ζ ≠ 0 := hζ.ne_zero (by decide)
    have hmul := cube_sub_one_mul_pow_three (mul_inv_cancel₀ hne_z)
    exact mul_left_cancel₀ (pow_ne_zero 3 hne_z) (by rw [hmul, hcyc, mul_zero])
  have hmin_α : minpoly ℚ α = q_cubic :=
    (minpoly.eq_of_irreducible_of_monic hirr_cubic haev_α hmon_cubic).symm
  have : Fact (Irreducible q_cubic) := ⟨hirr_cubic⟩
  let _ : Field (ℚ[X] ⧸ Ideal.span {q_cubic}) := Ideal.Quotient.field (Ideal.span {q_cubic})
  let fHom : (ℚ[X] ⧸ Ideal.span {q_cubic}) →ₐ[ℚ] Kplus :=
    Ideal.Quotient.liftₐ _ (Polynomial.aeval α) fun p hp ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, ← hmin_α, minpoly.aeval, zero_mul]
  have hfin_Kplus : Module.finrank ℚ Kplus = 3 := by
    simpa [show Nat.totient 9 = 6 by decide] using finrank_maximalRealSubfield_cyclotomic_nat 9
      (by decide)
  have hfin_quot : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {q_cubic}) = 3 := by
    rw [finrank_quotient_span_eq hmon_cubic, hdeg_cubic]
  let eAdj : AdjoinRoot q_cubic ≃ₗ[ℚ] (ℚ[X] ⧸ Ideal.span {q_cubic}) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℚ (AdjoinRoot q_cubic) :=
    (AdjoinRoot.powerBasis hmon_cubic.ne_zero).finite
  have : FiniteDimensional ℚ (ℚ[X] ⧸ Ideal.span {q_cubic}) := Module.Finite.equiv eAdj
  have : FiniteDimensional ℚ Kplus :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom ℚ Kplus L).toLinearMap
      Subtype.val_injective
  let eqCubic : (ℚ[X] ⧸ Ideal.span {q_cubic}) ≃ₐ[ℚ] Kplus :=
    AlgEquiv.ofBijective fHom ⟨fHom.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := fHom.toLinearMap)
        (hfin_quot.trans hfin_Kplus.symm)).mp fHom.injective⟩
  let F3 : Fin 3 → Type
    | ⟨0, _⟩ => ℚ
    | ⟨1, _⟩ => ℚ
    | ⟨2, _⟩ => Kplus
  let _ : ∀ i : Fin 3, Ring (F3 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => inferInstance
  let _ : ∀ i : Fin 3, Algebra ℚ (F3 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => inferInstance
  let factorEq : ∀ i : Fin 3, (ℚ[X] ⧸ Ideal.span {f i}) ≃ₐ[ℚ] F3 i
    | ⟨0, _⟩ =>
      (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ 4)
    | ⟨1, _⟩ =>
      (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ 1)
    | ⟨2, _⟩ => (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans eqCubic
  let e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 9))) ≃ₐ[ℚ] ℚ × ℚ × Kplus :=
    (spectralAlgebraEquivQuotientMinpoly ℚ (addCayley (S : Set (ZMod 9)))).trans
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin])).trans
        ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans
          ((AlgEquiv.piCongrRight factorEq).trans (threeFactorProdAlgEquiv ℚ (F := F3)))))
  refine ⟨⟨e⟩, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, hfin_Kplus]
  · intro instF
    have horb : (orbitPartition ℚ (ZMod 9) S).card = 3 := by
      simpa using card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS_sym (by simp) f hirr hmin
    rw [card_isIdempotentElem_spectralAlgebra (instF := instF) ℚ hS_sym (by simp), horb]
    norm_num

end Section23Examples

/-! ### Orbit-Degree Dimension Sums API (Figure 2) -/

section OrbitDimSums

/-- Sum of `natDegree` over all degree-$1$ (rational) Galois orbits of character sums of
`Cay(G, S)` over `ℚ`. -/
noncomputable def rationalOrbitDimSum (G : Type*) [AddCommGroup G] [Fintype G]
    (S : Finset G) : ℕ :=
  ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ (orbitMinpoly ℚ G S 𝒪).natDegree = 1),
    (orbitMinpoly ℚ G S 𝒪).natDegree

/-- Definitional unfolding of `rationalOrbitDimSum`. -/
lemma rationalOrbitDimSum_def (G : Type*) [AddCommGroup G] [Fintype G] (S : Finset G) :
    rationalOrbitDimSum G S =
      ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ (orbitMinpoly ℚ G S 𝒪).natDegree = 1),
        (orbitMinpoly ℚ G S 𝒪).natDegree := by unfold rationalOrbitDimSum; rfl

/-- Sum of `natDegree` over all degree-$2$ (quadratic) Galois orbits of character sums of
`Cay(G, S)` over `ℚ`. -/
noncomputable def quadraticOrbitDimSum (G : Type*) [AddCommGroup G] [Fintype G]
    (S : Finset G) : ℕ :=
  ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ (orbitMinpoly ℚ G S 𝒪).natDegree = 2),
    (orbitMinpoly ℚ G S 𝒪).natDegree

/-- Definitional unfolding of `quadraticOrbitDimSum`. -/
lemma quadraticOrbitDimSum_def (G : Type*) [AddCommGroup G] [Fintype G] (S : Finset G) :
    quadraticOrbitDimSum G S =
      ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ (orbitMinpoly ℚ G S 𝒪).natDegree = 2),
        (orbitMinpoly ℚ G S 𝒪).natDegree := by unfold quadraticOrbitDimSum; rfl

/-- Sum of `natDegree` over all higher-degree ($\ge 3$) Galois orbits of character sums of
`Cay(G, S)` over `ℚ`. -/
noncomputable def higherOrbitDimSum (G : Type*) [AddCommGroup G] [Fintype G]
    (S : Finset G) : ℕ :=
  ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ 3 ≤ (orbitMinpoly ℚ G S 𝒪).natDegree),
    (orbitMinpoly ℚ G S 𝒪).natDegree

/-- Definitional unfolding of `higherOrbitDimSum`. -/
lemma higherOrbitDimSum_def (G : Type*) [AddCommGroup G] [Fintype G] (S : Finset G) :
    higherOrbitDimSum G S =
      ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ 3 ≤ (orbitMinpoly ℚ G S 𝒪).natDegree),
        (orbitMinpoly ℚ G S 𝒪).natDegree := by unfold higherOrbitDimSum; rfl

private lemma sum_orbitMinpoly_filter_eq {G ι : Type*} [AddCommGroup G] [Fintype G]
    [Fintype ι] (S : Finset G) {F : ι → Type*} [∀ i, AddCommGroup (F i)]
    [∀ i, Module ℚ (F i)] (σ : orbitPartition ℚ G S ≃ ι)
    (hdeg : ∀ 𝒪 : orbitPartition ℚ G S,
      (orbitMinpoly ℚ G S 𝒪.1).natDegree = Module.finrank ℚ (F (σ 𝒪)))
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ 𝒪 ∈ (orbitPartition ℚ G S).filter (fun 𝒪 ↦ P (orbitMinpoly ℚ G S 𝒪).natDegree),
        (orbitMinpoly ℚ G S 𝒪).natDegree =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ P (Module.finrank ℚ (F i))),
        Module.finrank ℚ (F i) := by
  classical
  rw [Finset.sum_filter, ← Finset.sum_coe_sort (orbitPartition ℚ G S),
    Fintype.sum_equiv σ _
      (fun i ↦ if P (Module.finrank ℚ (F i)) then Module.finrank ℚ (F i) else 0)
      (fun 𝒪 ↦ by simp [hdeg 𝒪]),
    ← Finset.sum_filter]

/-- Transferring orbit counts and linear/quadratic/higher orbit-degree sums across any explicit
Wedderburn isomorphism `spectralAlgebra ℚ (addCayley S) ≃ₐ[ℚ] ∀ i : ι, F i` into a finite
product of field extensions `F i / ℚ`. -/
theorem orbitDimSums_of_algEquiv {G ι : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype ι] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra ℚ (F i)]
    (e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (∀ i : ι, F i)) :
    (orbitPartition ℚ G S).card = Fintype.card ι ∧
      rationalOrbitDimSum G S =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ Module.finrank ℚ (F i) = 1),
          Module.finrank ℚ (F i) ∧
      quadraticOrbitDimSum G S =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ Module.finrank ℚ (F i) = 2),
          Module.finrank ℚ (F i) ∧
      higherOrbitDimSum G S =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ 3 ≤ Module.finrank ℚ (F i)),
          Module.finrank ℚ (F i) := by
  have hchar : ¬ (ringChar ℚ ∣ Fintype.card G) := by
    rw [ringChar.eq_zero]
    exact fun h ↦ Fintype.card_ne_zero (zero_dvd_iff.mp h)
  let Φ : (∀ 𝒪 : orbitPartition ℚ G S, ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
      (∀ i : ι, F i) :=
    (spectralAlgebraEquivPiOrbitQuotient ℚ hS hchar).symm.trans e
  obtain ⟨σ, hσ⟩ := piFieldEquivFactors Φ
  have hdeg : ∀ 𝒪 : orbitPartition ℚ G S,
      (orbitMinpoly ℚ G S 𝒪.1).natDegree = Module.finrank ℚ (F (σ 𝒪)) := fun 𝒪 ↦ by
    rw [← (hσ 𝒪).toLinearEquiv.finrank_eq, finrank_quotient_span_eq (monic_orbitMinpoly 𝒪.2)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Fintype.card_coe (orbitPartition ℚ G S), Fintype.card_congr σ]
  · rw [rationalOrbitDimSum_def]; exact sum_orbitMinpoly_filter_eq S σ hdeg (fun d ↦ d = 1)
  · rw [quadraticOrbitDimSum_def]; exact sum_orbitMinpoly_filter_eq S σ hdeg (fun d ↦ d = 2)
  · rw [higherOrbitDimSum_def]; exact sum_orbitMinpoly_filter_eq S σ hdeg (fun d ↦ 3 ≤ d)

end OrbitDimSums

/-! ### Figure 2 and Appendices A–B: Cyclic and Elementary Abelian Entries -/

section CyclicAndElemTables

private lemma cyclic_orbitDimSums (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    (orbitPartition ℚ (ZMod n) (cyclicConnectionSet n)).card = n.divisors.card ∧
      rationalOrbitDimSum (ZMod n) (cyclicConnectionSet n) =
        ∑ d ∈ n.divisors.filter (fun d ↦ max 1 (d.totient / 2) = 1), max 1 (d.totient / 2) ∧
      quadraticOrbitDimSum (ZMod n) (cyclicConnectionSet n) =
        ∑ d ∈ n.divisors.filter (fun d ↦ max 1 (d.totient / 2) = 2), max 1 (d.totient / 2) ∧
      higherOrbitDimSum (ZMod n) (cyclicConnectionSet n) =
        ∑ d ∈ n.divisors.filter (fun d ↦ 3 ≤ max 1 (d.totient / 2)), max 1 (d.totient / 2) := by
  have hS := isSymmetricConnectionSet_cyclicConnectionSet hn
  obtain ⟨hcard, hrat, hquad, hhigh⟩ :=
    orbitDimSums_of_algEquiv hS (spectralAlgebra_cyclic_equiv_prod n hn)
  have hfin : ∀ d : n.divisors,
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)) =
        max 1 (d.1.totient / 2) := fun d ↦ by
    have : NeZero d.1 := ⟨(Nat.pos_of_mem_divisors d.2).ne'⟩
    exact finrank_maximalRealSubfield_cyclotomic_nat d.1 (Nat.pos_of_mem_divisors d.2)
  have hsum : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ d ∈ Finset.univ.filter (fun d : n.divisors ↦ P (Module.finrank ℚ
        (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ)))),
        Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))) =
      ∑ d ∈ n.divisors.filter (fun d ↦ P (max 1 (d.totient / 2))), max 1 (d.totient / 2) := by
    intro P _; simp_rw [hfin]
    rw [Finset.sum_filter, Finset.sum_coe_sort n.divisors
      (fun d ↦ if P (max 1 (d.totient / 2)) then max 1 (d.totient / 2) else 0),
      ← Finset.sum_filter]
  exact ⟨by simpa using hcard,
    hrat.trans (hsum (· = 1)), hquad.trans (hsum (· = 2)), hhigh.trans (hsum (3 ≤ ·))⟩

private lemma cyclic_fig_row (n a b c d e f : ℕ) [NeZero n] (hn : 2 ≤ n)
    (ha : ∑ x ∈ n.divisors.filter (fun x ↦ max 1 (x.totient / 2) = 1),
      max 1 (x.totient / 2) = a)
    (hb : ∑ x ∈ n.divisors.filter (fun x ↦ max 1 (x.totient / 2) = 2),
      max 1 (x.totient / 2) = b)
    (hc : ∑ x ∈ n.divisors.filter (fun x ↦ 3 ≤ max 1 (x.totient / 2)),
      max 1 (x.totient / 2) = c)
    (hd : n / 2 + 1 = d)
    (he : n.divisors.card = e) (hf : 2 ^ n.divisors.card = f) :
    let S := cyclicConnectionSet n
    rationalOrbitDimSum (ZMod n) S = a ∧ quadraticOrbitDimSum (ZMod n) S = b ∧
      higherOrbitDimSum (ZMod n) S = c ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod n)))) = d ∧
      (orbitPartition ℚ (ZMod n) S).card = e ∧
      ∀ [instF : Fintype {e' : spectralAlgebra ℚ (addCayley (S : Set (ZMod n))) //
          IsIdempotentElem e'}], @Fintype.card _ instF = f := by
  obtain ⟨horb, hrat, hquad, hhigh⟩ := cyclic_orbitDimSums n hn
  refine ⟨hrat.trans ha, hquad.trans hb, hhigh.trans hc,
    (finrank_spectralAlgebra_cyclic n hn).trans hd, horb.trans he,
    @fun instF ↦ (@card_isIdempotentElem_spectralAlgebra_cyclic n _ hn instF).trans hf⟩

private lemma cyclic_app_row (n d e f : ℕ) [NeZero n] (hn : 2 ≤ n)
    (hd : n / 2 + 1 = d)
    (he : n.divisors.card = e) (hf : 2 ^ n.divisors.card = f) :
    let S := cyclicConnectionSet n
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod n)))) = d ∧
      (orbitPartition ℚ (ZMod n) S).card = e ∧
      ∀ [instF : Fintype {e' : spectralAlgebra ℚ (addCayley (S : Set (ZMod n))) //
          IsIdempotentElem e'}], @Fintype.card _ instF = f := by
  obtain ⟨horb, _, _, _⟩ := cyclic_orbitDimSums n hn
  refine ⟨(finrank_spectralAlgebra_cyclic n hn).trans hd, horb.trans he,
    @fun instF ↦ (@card_isIdempotentElem_spectralAlgebra_cyclic n _ hn instF).trans hf⟩

private noncomputable def maximalRealSubfield_one_equiv_rat :
    NumberField.maximalRealSubfield (CyclotomicField 1 ℚ) ≃ₐ[ℚ] ℚ := by
  let K₁ := NumberField.maximalRealSubfield (CyclotomicField 1 ℚ)
  have : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 1 inferInstance ℚ _ _
  have : FiniteDimensional ℚ (CyclotomicField 1 ℚ) :=
    IsCyclotomicExtension.finiteDimensional {1} ℚ (CyclotomicField 1 ℚ)
  have : FiniteDimensional ℚ K₁ :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom ℚ K₁ (CyclotomicField 1 ℚ)).toLinearMap
      Subtype.val_injective
  have hfin : Module.finrank ℚ K₁ = 1 := by
    simpa using finrank_maximalRealSubfield_cyclotomic_nat 1 (by decide)
  let φ : ℚ →ₐ[ℚ] K₁ := Algebra.ofId ℚ K₁
  have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      ((Module.finrank_self ℚ).trans hfin.symm)).mp hinj
  exact (AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm

/-- Figure 2, Appendix A, and Appendix B: Galois-orbit dimension decomposition `(rational,
quadratic, higher)`,
total dimension, orbit count, and idempotent count for $C_5$, $C_7$, $C_{11}$, $C_{12}$, and
$C_{15}$, together with $\mathcal{A}_\mathbb{Q}(C_7) \simeq_a[\mathbb{Q}] \mathbb{Q} \times
\mathbb{Q}(\zeta_7)^+$. -/
theorem fig_dim_bars_cyclic :
    (let S₅ := cyclicConnectionSet 5
     rationalOrbitDimSum (ZMod 5) S₅ = 1 ∧ quadraticOrbitDimSum (ZMod 5) S₅ = 2 ∧
       higherOrbitDimSum (ZMod 5) S₅ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₅ : Set (ZMod 5)))) = 3 ∧
       (orbitPartition ℚ (ZMod 5) S₅).card = 2 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₅ : Set (ZMod 5))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 4) ∧
    (let S₇ := cyclicConnectionSet 7
     rationalOrbitDimSum (ZMod 7) S₇ = 1 ∧ quadraticOrbitDimSum (ZMod 7) S₇ = 0 ∧
       higherOrbitDimSum (ZMod 7) S₇ = 3 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₇ : Set (ZMod 7)))) = 4 ∧
       (orbitPartition ℚ (ZMod 7) S₇).card = 2 ∧
       (∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₇ : Set (ZMod 7))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 4) ∧
       Nonempty (spectralAlgebra ℚ (addCayley (S₇ : Set (ZMod 7))) ≃ₐ[ℚ]
         (ℚ × NumberField.maximalRealSubfield (CyclotomicField 7 ℚ)))) ∧
    (let S₁₁ := cyclicConnectionSet 11
     rationalOrbitDimSum (ZMod 11) S₁₁ = 1 ∧ quadraticOrbitDimSum (ZMod 11) S₁₁ = 0 ∧
       higherOrbitDimSum (ZMod 11) S₁₁ = 5 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁₁ : Set (ZMod 11)))) = 6 ∧
       (orbitPartition ℚ (ZMod 11) S₁₁).card = 2 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₁₁ : Set (ZMod 11))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 4) ∧
    (let S₁₂ := cyclicConnectionSet 12
     rationalOrbitDimSum (ZMod 12) S₁₂ = 5 ∧ quadraticOrbitDimSum (ZMod 12) S₁₂ = 2 ∧
       higherOrbitDimSum (ZMod 12) S₁₂ = 0 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁₂ : Set (ZMod 12)))) = 7 ∧
       (orbitPartition ℚ (ZMod 12) S₁₂).card = 6 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₁₂ : Set (ZMod 12))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 64) ∧
    (let S₁₅ := cyclicConnectionSet 15
     rationalOrbitDimSum (ZMod 15) S₁₅ = 2 ∧ quadraticOrbitDimSum (ZMod 15) S₁₅ = 2 ∧
       higherOrbitDimSum (ZMod 15) S₁₅ = 4 ∧
       Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁₅ : Set (ZMod 15)))) = 8 ∧
       (orbitPartition ℚ (ZMod 15) S₁₅).card = 4 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₁₅ : Set (ZMod 15))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 16) := by
  have h5 := cyclic_fig_row 5 1 2 0 3 2 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := cyclic_fig_row 7 1 0 3 4 2 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11 := cyclic_fig_row 11 1 0 5 6 2 4 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := cyclic_fig_row 12 5 2 0 7 6 64 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := cyclic_fig_row 15 2 2 4 8 4 16 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h5, ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1, h7.2.2.2.2.1, h7.2.2.2.2.2, ?_⟩,
    h11, h12, h15⟩
  have hdiv7 : (7 : ℕ).divisors = {1, 7} := by decide
  let eIdx : Fin 2 ≃ (7 : ℕ).divisors :=
    { toFun := fun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨7, by decide⟩
      invFun := fun d ↦ if d.1 = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨d, hd⟩ ↦ by
        have : d = 1 ∨ d = 7 := by simpa [hdiv7] using hd
        rcases this with rfl | rfl <;> rfl }
  let F2 : Fin 2 → Type
    | ⟨0, _⟩ => ℚ
    | ⟨1, _⟩ => NumberField.maximalRealSubfield (CyclotomicField 7 ℚ)
  let _ : ∀ i : Fin 2, Ring (F2 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ => inferInstance
  let _ : ∀ i : Fin 2, Algebra ℚ (F2 i) := fun | ⟨0, _⟩ | ⟨1, _⟩ => inferInstance
  let eq2 : ∀ i : Fin 2,
      NumberField.maximalRealSubfield (CyclotomicField (eIdx i).1 ℚ) ≃ₐ[ℚ] F2 i
    | ⟨0, _⟩ => maximalRealSubfield_one_equiv_rat
    | ⟨1, _⟩ => AlgEquiv.refl
  exact ⟨(spectralAlgebra_cyclic_equiv_prod 7 (by decide)).trans
    ((AlgEquiv.piCongrLeft ℚ
      (fun d : (7 : ℕ).divisors ↦ NumberField.maximalRealSubfield (CyclotomicField d.1 ℚ))
      eIdx).symm.trans
      ((AlgEquiv.piCongrRight eq2).trans (twoFactorProdAlgEquiv ℚ (F := F2))))⟩

/-- Appendix A and Appendix B: total dimension,
Galois orbit count, and idempotent count for $C_3$, $C_4$, $C_6$, $C_8$, and $C_{10}$. -/
theorem appendix_table_cyclic_small :
    (let S₃ := cyclicConnectionSet 3
     Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₃ : Set (ZMod 3)))) = 2 ∧
       (orbitPartition ℚ (ZMod 3) S₃).card = 2 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₃ : Set (ZMod 3))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 4) ∧
    (let S₄ := cyclicConnectionSet 4
     Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₄ : Set (ZMod 4)))) = 3 ∧
       (orbitPartition ℚ (ZMod 4) S₄).card = 3 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₄ : Set (ZMod 4))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 8) ∧
    (let S₆ := cyclicConnectionSet 6
     Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₆ : Set (ZMod 6)))) = 4 ∧
       (orbitPartition ℚ (ZMod 6) S₆).card = 4 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₆ : Set (ZMod 6))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 16) ∧
    (let S₈ := cyclicConnectionSet 8
     Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₈ : Set (ZMod 8)))) = 5 ∧
       (orbitPartition ℚ (ZMod 8) S₈).card = 4 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₈ : Set (ZMod 8))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 16) ∧
    (let S₁₀ := cyclicConnectionSet 10
     Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S₁₀ : Set (ZMod 10)))) = 6 ∧
       (orbitPartition ℚ (ZMod 10) S₁₀).card = 4 ∧
       ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S₁₀ : Set (ZMod 10))) //
           IsIdempotentElem e}], @Fintype.card _ instF = 16) :=
  ⟨cyclic_app_row 3 2 2 4 (by decide) (by decide) (by decide) (by decide),
   cyclic_app_row 4 3 3 8 (by decide) (by decide) (by decide) (by decide),
   cyclic_app_row 6 4 4 16 (by decide) (by decide) (by decide) (by decide),
   cyclic_app_row 8 5 4 16 (by decide) (by decide) (by decide) (by decide),
   cyclic_app_row 10 6 4 16 (by decide) (by decide) (by decide) (by decide)⟩

/-- Figure 2 entry for $(\mathbb{Z}/5\mathbb{Z})^2$: rational orbit sum
$2$, quadratic orbit sum $4$, higher-degree sum $0$, total dimension $6$, orbit count $4$, and
$16$ idempotents. -/
theorem fig_dim_bars_elem_Z5Z5 :
    let S := elemStandardConnectionSet 5 2
    rationalOrbitDimSum (Fin 2 → ZMod 5) S = 2 ∧
      quadraticOrbitDimSum (Fin 2 → ZMod 5) S = 4 ∧
      higherOrbitDimSum (Fin 2 → ZMod 5) S = 0 ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (Fin 2 → ZMod 5)))) = 6 ∧
      (orbitPartition ℚ (Fin 2 → ZMod 5) S).card = 4 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (Fin 2 → ZMod 5))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 16 := by
  classical
  intro S
  have hS : IsSymmetricConnectionSet (S : Set (Fin 2 → ZMod 5)) :=
    isSymmetricConnectionSet_elemStandardConnectionSet (by decide)
  obtain ⟨⟨e⟩, hfin, hidem⟩ := example_elem_p5_k2
  let P₅ : ℚ[X] := X ^ 2 - 5
  have hdeg_P5 : P₅.natDegree = 2 := by
    have hlt : (-5 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by rw [natDegree_X_pow]; simp
    rw [show P₅ = X ^ 2 + (-5 : ℚ[X]) by dsimp [P₅]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hmon_P5 : P₅.Monic := by
    rw [show P₅ = X ^ 2 + (-5 : ℚ[X]) by dsimp [P₅]; ring]
    exact Polynomial.monic_X_pow_add
      ((Polynomial.degree_neg _).trans_lt (Polynomial.degree_C_le.trans_lt (by decide)))
  have hirr_P5 : Irreducible P₅ := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg_P5]; decide) fun r hr ↦ ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, sub_eq_zero] at hr
    have hq : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by rw [← Rat.mul_den_eq_num, mul_pow, hr]
    have hnat : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
      simpa [Int.natAbs_pow, Int.natAbs_mul] using
        congrArg Int.natAbs (by exact_mod_cast hq : (r.num : ℤ) ^ 2 = 5 * (r.den : ℤ) ^ 2)
    have hp5 : Nat.Prime 5 := by decide
    obtain ⟨c, hc⟩ := hp5.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩
    have h5_den : 5 * c ^ 2 = r.den ^ 2 := mul_left_cancel₀ (by decide : 5 ≠ 0)
      (by calc 5 * (5 * c ^ 2) = (5 * c) ^ 2 := by ring
        _ = r.num.natAbs ^ 2 := by rw [hc]
        _ = 5 * r.den ^ 2 := hnat)
    have h5_gcd := Nat.dvd_gcd ⟨c, hc⟩ (hp5.dvd_of_dvd_pow ⟨c ^ 2, h5_den.symm⟩)
    rw [r.reduced] at h5_gcd; omega
  let K₅ := ℚ[X] ⧸ Ideal.span {P₅}
  let _ : Fact (Irreducible P₅) := ⟨hirr_P5⟩
  let _ : Field K₅ := Ideal.Quotient.field (Ideal.span {P₅})
  have hfin_K5 : Module.finrank ℚ K₅ = 2 := by rw [finrank_quotient_span_eq hmon_P5, hdeg_P5]
  let F : Fin 2 ⊕ Fin 2 → Type
    | .inl _ => ℚ
    | .inr _ => K₅
  let _ : ∀ i, Field (F i) | .inl _ | .inr _ => inferInstance
  let _ : ∀ i, Algebra ℚ (F i) | .inl _ | .inr _ => inferInstance
  obtain ⟨hcard, hrat, hquad, hhigh⟩ :=
    orbitDimSums_of_algEquiv hS (e.trans (piSumAlgEquivProd ℚ F).symm)
  have hfin_F : ∀ i : Fin 2 ⊕ Fin 2, Module.finrank ℚ (F i) = match i with
      | .inl _ => 1 | .inr _ => 2
    | .inl _ => Module.finrank_self ℚ
    | .inr _ => hfin_K5
  refine ⟨by rw [hrat]; simp only [hfin_F]; decide, by rw [hquad]; simp only [hfin_F]; decide,
    by rw [hhigh]; simp only [hfin_F]; decide, hfin, by rw [hcard]; decide,
    @fun instF ↦ @hidem instF⟩

end CyclicAndElemTables

/-! ### Eigenvalue Classification and Cartesian / Grid Table Entries -/

section CartesianAndGridTables

/-- Explicit eigenvalues `{2, -1}` of $C_3 = \mathrm{Cay}(\mathbb{Z}/3\mathbb{Z}, \{1, -1\})$. -/
theorem zmod3_eigenvalues (x : AlgebraicClosure ℚ) :
    x ∈ cayleyEigenvalues ℚ (ZMod 3) {(1 : ZMod 3), -1} ↔ x = 2 ∨ x = -1 := by
  have h1ne : (1 : ZMod 3) ≠ -1 := by decide
  rw [mem_cayleyEigenvalues_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    rw [charSum_def, Finset.sum_pair h1ne, AddChar.map_neg_eq_inv]
    have hpow3 : (χ 1) ^ 3 = 1 := addChar_apply_pow_card_eq_one χ 1
    have hfac : (χ 1 - 1) * ((χ 1) ^ 2 + χ 1 + 1) = 0 := by
      calc (χ 1 - 1) * ((χ 1) ^ 2 + χ 1 + 1) = (χ 1) ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hpow3
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; rw [sub_eq_zero.mp h1]; norm_num
    · right
      have hinv : (χ 1)⁻¹ = (χ 1) ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hpow3])
      rw [hinv]; linear_combination h2
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [charSum_def, Finset.sum_pair h1ne]; norm_num⟩
    · obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_of_isAlgClosed (AlgebraicClosure ℚ) 3 (by decide)
      have hη_quad : η ^ 2 + η + 1 = 0 := by
        have hmul : (η - 1) * (η ^ 2 + η + 1) = 0 := by
          calc (η - 1) * (η ^ 2 + η + 1) = η ^ 3 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hη.pow_eq_one
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hη.ne_one (by decide)))
      let χ : AddChar (ZMod 3) (AlgebraicClosure ℚ) := zmodAddChar η hη 1
      refine ⟨χ, ?_⟩
      rw [charSum_def, Finset.sum_pair h1ne, AddChar.map_neg_eq_inv]
      have hχ1 : χ 1 = η := by simp [χ, show (1 : ZMod 3).val = 1 from rfl]
      have hinv : η⁻¹ = η ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hη.pow_eq_one])
      rw [hχ1, hinv]; linear_combination hη_quad

/-- Explicit eigenvalues `{1, -1}` of $K_2 = \mathrm{Cay}(\mathbb{Z}/2\mathbb{Z}, \{1\})$. -/
theorem zmod2_eigenvalues (x : AlgebraicClosure ℚ) :
    x ∈ cayleyEigenvalues ℚ (ZMod 2) {(1 : ZMod 2)} ↔ x = 1 ∨ x = -1 := by
  rw [mem_cayleyEigenvalues_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    rw [charSum_def, Finset.sum_singleton]
    have hfac : (χ 1 - 1) * (χ 1 + 1) = 0 := by
      calc (χ 1 - 1) * (χ 1 + 1) = (χ 1) ^ 2 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr (addChar_apply_pow_card_eq_one χ 1)
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [charSum_def]⟩
    · let χ : AddChar (ZMod 2) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ (-1 : AlgebraicClosure ℚ) ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            have h2 : (-1 : AlgebraicClosure ℚ) ^ 2 = 1 := by norm_num
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 2) h2, pow_add] }
      exact ⟨χ, by simp [charSum_def, χ, show (1 : ZMod 2).val = 1 from rfl]⟩

/-- Explicit eigenvalues `{3, 0, -3}` of
$K_{3,3} = \mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{1, -1, 3\})$. -/
theorem K33_ZMod6_eigenvalues (x : AlgebraicClosure ℚ) :
    x ∈ cayleyEigenvalues ℚ (ZMod 6) {(1 : ZMod 6), -1, 3} ↔ x = 3 ∨ x = 0 ∨ x = -3 := by
  have hs : ({(1 : ZMod 6), -1, 3} : Finset (ZMod 6)) = insert 1 (insert (-1) {3}) := rfl
  rw [mem_cayleyEigenvalues_iff]
  constructor
  · rintro ⟨χ, rfl⟩
    rw [charSum_def, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, AddChar.map_neg_eq_inv]
    have h3 : χ 3 = (χ 1) ^ 3 := by
      rw [show (3 : ZMod 6) = 3 • (1 : ZMod 6) from rfl, AddChar.map_nsmul_eq_pow]
    have hfac : (χ 1 - 1) * (χ 1 + 1) * ((χ 1) ^ 2 - χ 1 + 1) * ((χ 1) ^ 2 + χ 1 + 1) = 0 := by
      calc _ = (χ 1) ^ 6 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr (addChar_apply_pow_card_eq_one χ 1)
    rw [h3]
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3'
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; rw [sub_eq_zero.mp h1]; norm_num
        · right; right; rw [add_eq_zero_iff_eq_neg.mp h2]; norm_num
      · right; left
        have hinv : (χ 1)⁻¹ = 1 - χ 1 := inv_eq_of_mul_eq_one_right (by linear_combination -h3')
        have hcub : (χ 1) ^ 3 = -1 :=
          add_eq_zero_iff_eq_neg.mp (by linear_combination (χ 1 + 1) * h3')
        rw [hinv, hcub]; ring
    · right; left
      have hinv : (χ 1)⁻¹ = -(1 + χ 1) := inv_eq_of_mul_eq_one_right (by linear_combination -h4)
      have hcub : (χ 1) ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (χ 1 - 1) * h4)
      rw [hinv, hcub]; ring
  · rintro (rfl | rfl | rfl)
    · refine ⟨0, ?_⟩
      rw [charSum_def, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      norm_num
    · obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_of_isAlgClosed (AlgebraicClosure ℚ) 6 (by decide)
      have hη3 : η ^ 3 = -1 := by
        have hmul : (η ^ 3 - 1) * (η ^ 3 + 1) = 0 := by
          calc (η ^ 3 - 1) * (η ^ 3 + 1) = η ^ 6 - 1 := by ring
            _ = 0 := sub_eq_zero.mpr hη.pow_eq_one
        exact (mul_eq_zero.mp hmul).resolve_left
          (sub_ne_zero.mpr (hη.pow_ne_one_of_pos_of_lt (by decide) (by decide)))
          |> add_eq_zero_iff_eq_neg.mp
      have hη2 : η ^ 2 ≠ 1 := hη.pow_ne_one_of_pos_of_lt (by decide) (by decide)
      have hη_ne_neg1 : η + 1 ≠ 0 := fun h0 ↦
        hη2 (by rw [add_eq_zero_iff_eq_neg.mp h0]; norm_num)
      have hη_quad : η ^ 2 - η + 1 = 0 :=
        (mul_eq_zero.mp (by calc (η + 1) * (η ^ 2 - η + 1) = η ^ 3 + 1 := by ring
          _ = 0 := by rw [hη3, neg_add_cancel])).resolve_left hη_ne_neg1
      let χ : AddChar (ZMod 6) (AlgebraicClosure ℚ) := zmodAddChar η hη 1
      refine ⟨χ, ?_⟩
      rw [charSum_def, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, AddChar.map_neg_eq_inv]
      have hχ1 : χ 1 = η := by simp [χ, show (1 : ZMod 6).val = 1 from rfl]
      have hχ3 : χ 3 = η ^ 3 := by
        rw [show (3 : ZMod 6) = 3 • (1 : ZMod 6) from rfl, AddChar.map_nsmul_eq_pow, hχ1]
      have hinv : η⁻¹ = 1 - η := inv_eq_of_mul_eq_one_right (by linear_combination -hη_quad)
      rw [hχ1, hχ3, hinv, hη3]; ring
    · let χ : AddChar (ZMod 6) (AlgebraicClosure ℚ) :=
        { toFun := fun k ↦ (-1 : AlgebraicClosure ℚ) ^ k.val
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun a b ↦ by
            have h6 : (-1 : AlgebraicClosure ℚ) ^ 6 = 1 := by norm_num
            rw [ZMod.val_add, pow_eq_pow_of_modEq (Nat.mod_modEq _ 6) h6, pow_add] }
      refine ⟨χ, ?_⟩
      rw [charSum_def, hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      have hχ1 : χ 1 = -1 := by simp [χ, show (1 : ZMod 6).val = 1 from rfl]
      have hχn1 : χ (-1) = -1 := by simp [χ, show (-1 : ZMod 6).val = 5 from rfl]; norm_num
      have hχ3 : χ 3 = -1 := by simp [χ, show (3 : ZMod 6).val = 3 from rfl]; norm_num
      rw [hχ1, hχn1, hχ3]; norm_num

private lemma orbitDimSums_of_equiv_fin_rat {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] {m : ℕ}
    (hrat : ∀ x ∈ cayleyEigenvalues ℚ G S, ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x)
    (hcard : (cayleyEigenvalues ℚ G S).card = m) :
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin m → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = m ∧
      (orbitPartition ℚ G S).card = m ∧
      rationalOrbitDimSum G S = m ∧
      quadraticOrbitDimSum G S = 0 ∧
      higherOrbitDimSum G S = 0 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
        @Fintype.card _ instF = 2 ^ m := by
  obtain ⟨⟨e⟩, hfin, hidem⟩ := spectralAlgebraEquivFinOfEigenvaluesInRat hS hrat hcard
  obtain ⟨horb, hrat_s, hquad_s, hhigh_s⟩ := orbitDimSums_of_algEquiv hS e
  refine ⟨⟨e⟩, hfin, by simpa using horb, by rw [hrat_s]; simp [Module.finrank_self],
    by rw [hquad_s]; simp [Module.finrank_self], by rw [hhigh_s]; simp [Module.finrank_self],
    @fun instF ↦ @hidem instF⟩

private lemma orbitDimSums_cartesian_int {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq G₁] [DecidableEq G₂]
    {S₁ : Finset G₁} {S₂ : Finset G₂}
    (hS₁ : IsSymmetricConnectionSet (S₁ : Set G₁))
    (hS₂ : IsSymmetricConnectionSet (S₂ : Set G₂))
    [DecidableRel (addCayley (cartesianConnectionSet S₁ S₂ : Set (G₁ × G₂))).Adj]
    {vals₁ vals₂ vals : Finset ℤ}
    (h1 : ∀ x : AlgebraicClosure ℚ,
      x ∈ cayleyEigenvalues ℚ G₁ S₁ ↔
        ∃ k ∈ vals₁, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x)
    (h2 : ∀ x : AlgebraicClosure ℚ,
      x ∈ cayleyEigenvalues ℚ G₂ S₂ ↔
        ∃ k ∈ vals₂, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x)
    (hsum : vals = Finset.image₂ (· + ·) vals₁ vals₂)
    {m : ℕ} (hm : vals.card = m) :
    let S := cartesianConnectionSet S₁ S₂
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (G₁ × G₂))) ≃ₐ[ℚ] (Fin m → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (G₁ × G₂)))) = m ∧
      (orbitPartition ℚ (G₁ × G₂) S).card = m ∧
      rationalOrbitDimSum (G₁ × G₂) S = m ∧
      quadraticOrbitDimSum (G₁ × G₂) S = 0 ∧
      higherOrbitDimSum (G₁ × G₂) S = 0 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (G₁ × G₂))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 2 ^ m := by
  classical
  intro S
  have hS : IsSymmetricConnectionSet (S : Set (G₁ × G₂)) :=
    isSymmetricConnectionSet_cartesianConnectionSet hS₁ hS₂
  let i : ℚ → AlgebraicClosure ℚ := algebraMap ℚ (AlgebraicClosure ℚ)
  have heigS : cayleyEigenvalues ℚ (G₁ × G₂) S = vals.image (fun k : ℤ ↦ i (k : ℚ)) := by
    ext y
    simp only [mem_cayleyEigenvalues_iff, Finset.mem_image]
    constructor
    · rintro ⟨χ, rfl⟩
      let p := addCharProdEquiv.symm χ
      have hp : prodAddChar p.1 p.2 = χ :=
        (addCharProdEquiv_apply p).symm.trans (addCharProdEquiv.apply_symm_apply χ)
      rw [← hp, charSum_cartesianConnectionSet hS₁ p.1 p.2]
      obtain ⟨k₁, hk₁, heq₁⟩ := (h1 (charSum S₁ p.1)).mp
        ((mem_cayleyEigenvalues_iff ℚ G₁ S₁ _).mpr ⟨p.1, rfl⟩)
      obtain ⟨k₂, hk₂, heq₂⟩ := (h2 (charSum S₂ p.2)).mp
        ((mem_cayleyEigenvalues_iff ℚ G₂ S₂ _).mpr ⟨p.2, rfl⟩)
      refine ⟨k₁ + k₂, hsum ▸ Finset.mem_image₂_of_mem hk₁ hk₂, ?_⟩
      rw [← heq₁, ← heq₂]; simp [i]
    · rintro ⟨k, hk, rfl⟩
      rw [hsum] at hk
      obtain ⟨k₁, hk₁, k₂, hk₂, hadd⟩ := Finset.mem_image₂.mp hk
      obtain ⟨χ₁, hχ₁⟩ := (mem_cayleyEigenvalues_iff ℚ G₁ S₁ _).mp ((h1 _).mpr ⟨k₁, hk₁, rfl⟩)
      obtain ⟨χ₂, hχ₂⟩ := (mem_cayleyEigenvalues_iff ℚ G₂ S₂ _).mp ((h2 _).mpr ⟨k₂, hk₂, rfl⟩)
      refine ⟨prodAddChar χ₁ χ₂, (charSum_cartesianConnectionSet hS₁ χ₁ χ₂).trans ?_⟩
      rw [hχ₁, hχ₂, ← hadd]; simp [i]
  have hrat : ∀ x ∈ cayleyEigenvalues ℚ (G₁ × G₂) S,
      ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x := fun x hx ↦ by
    rw [heigS, Finset.mem_image] at hx; obtain ⟨k, _, rfl⟩ := hx; exact ⟨(k : ℚ), rfl⟩
  have hcardS : (cayleyEigenvalues ℚ (G₁ × G₂) S).card = m := by
    rw [heigS, Finset.card_image_of_injective _ fun a b h ↦
      Int.cast_injective ((RingHom.injective (algebraMap ℚ (AlgebraicClosure ℚ))) h)]
    exact hm
  exact orbitDimSums_of_equiv_fin_rat hS hrat hcardS

/-- Figure 2, Appendix A, and Appendix B entry for $\mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/4\mathbb{Z}$ with
standard connection set $S_4$ ($C_4 \,\square\, C_4$):
$\mathcal{A}_\mathbb{Q} \simeq_a[\mathbb{Q}] \mathbb{Q}^5$, dimension $5$, $5$ rational orbits,
and $32$ idempotents. -/
theorem example_Z4_prod_Z4 :
    let S₄ : Finset (ZMod 4) := {(1 : ZMod 4), -1}
    let S := cartesianConnectionSet S₄ S₄
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 4))) ≃ₐ[ℚ] (Fin 5 → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 4)))) = 5 ∧
      (orbitPartition ℚ (ZMod 4 × ZMod 4) S).card = 5 ∧
      rationalOrbitDimSum (ZMod 4 × ZMod 4) S = 5 ∧
      quadraticOrbitDimSum (ZMod 4 × ZMod 4) S = 0 ∧
      higherOrbitDimSum (ZMod 4 × ZMod 4) S = 0 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 4 × ZMod 4))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 32 := by
  classical
  intro S₄ S
  have hS₄ : IsSymmetricConnectionSet (S₄ : Set (ZMod 4)) :=
    isSymmetricConnectionSet_of_finset S₄ (by decide) (by decide)
  let vals₄ : Finset ℤ := {-2, 0, 2}
  let vals : Finset ℤ := {-4, -2, 0, 2, 4}
  have h4 : ∀ x : AlgebraicClosure ℚ, x ∈ cayleyEigenvalues ℚ (ZMod 4) S₄ ↔
      ∃ k ∈ vals₄, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x := fun x ↦ by
    rw [zmod4_eigenvalues]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl)
      exacts [⟨2, by decide, by simp⟩, ⟨0, by decide, by simp⟩, ⟨-2, by decide, by simp⟩]
    · simp only [vals₄, Finset.mem_insert, Finset.mem_singleton] at hk
      subst hkx; rcases hk with rfl | rfl | rfl <;> simp
  obtain ⟨hne, hfin, horb, hrat, hquad, hhigh, hidem⟩ :=
    orbitDimSums_cartesian_int hS₄ hS₄ h4 h4 (vals := vals) (by decide) (m := 5) (by decide)
  refine ⟨hne, hfin, horb, hrat, hquad, hhigh, @fun instF ↦ (@hidem instF).trans (by norm_num)⟩

/-- Figure 2, Appendix A, and Appendix B entry for $\mathbb{Z}/3\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z}$ with
standard connection set $S_4$ ($C_3 \,\square\, C_3 \simeq_g
\mathrm{Cay}((\mathbb{Z}/3\mathbb{Z})^2, S_{\mathrm{std}})$):
$\mathcal{A}_\mathbb{Q} \simeq_a[\mathbb{Q}] \mathbb{Q}^3$, dimension $3$, $3$ rational orbits,
and $8$ idempotents. -/
theorem example_Z3_prod_Z3 :
    let S₃ : Finset (ZMod 3) := {(1 : ZMod 3), -1}
    let S := cartesianConnectionSet S₃ S₃
    Nonempty (SimpleGraph.Iso (addCayley (S : Set (ZMod 3 × ZMod 3)))
        (addCayley (elemStandardConnectionSet 3 2 : Set (Fin 2 → ZMod 3)))) ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 3 × ZMod 3))) ≃ₐ[ℚ] (Fin 3 → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 3 × ZMod 3)))) = 3 ∧
      (orbitPartition ℚ (ZMod 3 × ZMod 3) S).card = 3 ∧
      rationalOrbitDimSum (ZMod 3 × ZMod 3) S = 3 ∧
      quadraticOrbitDimSum (ZMod 3 × ZMod 3) S = 0 ∧
      higherOrbitDimSum (ZMod 3 × ZMod 3) S = 0 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 3 × ZMod 3))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 8 := by
  classical
  intro S₃ S
  have hS₃ : IsSymmetricConnectionSet (S₃ : Set (ZMod 3)) :=
    isSymmetricConnectionSet_of_finset S₃ (by decide) (by decide)
  have hS : IsSymmetricConnectionSet (S : Set (ZMod 3 × ZMod 3)) :=
    isSymmetricConnectionSet_cartesianConnectionSet hS₃ hS₃
  have hS_elem := isSymmetricConnectionSet_elemStandardConnectionSet (p := 3) (k := 2) (by decide)
  let eG : (ZMod 3 × ZMod 3) ≃ (Fin 2 → ZMod 3) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl }
  have hiso : SimpleGraph.Iso (addCayley (S : Set (ZMod 3 × ZMod 3)))
      (addCayley (elemStandardConnectionSet 3 2 : Set (Fin 2 → ZMod 3))) :=
    { toEquiv := eG
      map_rel_iff' := fun {x y} ↦ by
        rw [addCayley_adj_iff_sub_mem hS_elem, addCayley_adj_iff_sub_mem hS,
          Finset.mem_coe, Finset.mem_coe, mem_elemStandardConnectionSet_iff,
          mem_cartesianConnectionSet_iff]
        change (∃ i : Fin 2, eG y - eG x = Pi.single i (1 : ZMod 3) ∨
            eG y - eG x = -Pi.single i (1 : ZMod 3)) ↔ _
        simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Prod.fst_sub, Prod.snd_sub]
        have hsub0 : (eG y - eG x) 0 = y.1 - x.1 := rfl
        have hsub1 : (eG y - eG x) 1 = y.2 - x.2 := rfl
        constructor
        · rintro ⟨i, hi | hi⟩ <;> fin_cases i
          · exact Or.inl ⟨Or.inl (by simpa [hsub0] using congrFun hi 0),
              by simpa [hsub1] using congrFun hi 1⟩
          · exact Or.inr ⟨by simpa [hsub0] using congrFun hi 0,
              Or.inl (by simpa [hsub1] using congrFun hi 1)⟩
          · exact Or.inl ⟨Or.inr (by simpa [hsub0] using congrFun hi 0),
              by simpa [hsub1] using congrFun hi 1⟩
          · exact Or.inr ⟨by simpa [hsub0] using congrFun hi 0,
              Or.inr (by simpa [hsub1] using congrFun hi 1)⟩
        · rintro (⟨hx | hx, hy⟩ | ⟨hx, hy | hy⟩) <;>
            [refine ⟨0, Or.inl ?_⟩; refine ⟨0, Or.inr ?_⟩;
             refine ⟨1, Or.inl ?_⟩; refine ⟨1, Or.inr ?_⟩] <;>
            (ext i; fin_cases i <;> simp [hsub0, hsub1, hx, hy]) }
  let vals₃ : Finset ℤ := {-1, 2}
  let vals : Finset ℤ := {-2, 1, 4}
  have h3 : ∀ x : AlgebraicClosure ℚ, x ∈ cayleyEigenvalues ℚ (ZMod 3) S₃ ↔
      ∃ k ∈ vals₃, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x := fun x ↦ by
    rw [zmod3_eigenvalues]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · rintro (rfl | rfl); exacts [⟨2, by decide, by simp⟩, ⟨-1, by decide, by simp⟩]
    · simp only [vals₃, Finset.mem_insert, Finset.mem_singleton] at hk
      subst hkx; rcases hk with rfl | rfl <;> simp
  obtain ⟨hne, hfin, horb, hrat, hquad, hhigh, hidem⟩ :=
    orbitDimSums_cartesian_int hS₃ hS₃ h3 h3 (vals := vals) (by decide) (m := 3) (by decide)
  refine ⟨⟨hiso⟩, hne, hfin, horb, hrat, hquad, hhigh,
    @fun instF ↦ (@hidem instF).trans (by norm_num)⟩

/-- Appendix A entry for $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/6\mathbb{Z}$ with connection set $S_4 = \{1\}_2 \oplus \{1, -1, 3\}_6$
($K_2 \,\square\, K_{3,3}$, degree $4$): $\mathcal{A}_\mathbb{Q} \simeq_a[\mathbb{Q}]
\mathbb{Q}^6$, dimension $6$, $6$ orbits, and $64$ idempotents. -/
theorem example_Z2_prod_Z6_S4 :
    let S₂ : Finset (ZMod 2) := {(1 : ZMod 2)}
    let S₆ : Finset (ZMod 6) := {(1 : ZMod 6), -1, 3}
    let S := cartesianConnectionSet S₂ S₆
    S.card = 4 ∧
      Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 2 × ZMod 6))) ≃ₐ[ℚ] (Fin 6 → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 2 × ZMod 6)))) = 6 ∧
      (orbitPartition ℚ (ZMod 2 × ZMod 6) S).card = 6 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 2 × ZMod 6))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 64 := by
  classical
  intro S₂ S₆ S
  have hS₂ : IsSymmetricConnectionSet (S₂ : Set (ZMod 2)) :=
    isSymmetricConnectionSet_of_finset S₂ (by decide) (by decide)
  have hS₆ : IsSymmetricConnectionSet (S₆ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₆ (by decide) (by decide)
  have hScard : S.card = 4 := by dsimp [S]; rw [cartesianConnectionSet_def]; decide
  let vals₂ : Finset ℤ := {-1, 1}
  let vals₆ : Finset ℤ := {-3, 0, 3}
  let vals : Finset ℤ := {-4, -2, -1, 1, 2, 4}
  have h2 : ∀ x : AlgebraicClosure ℚ, x ∈ cayleyEigenvalues ℚ (ZMod 2) S₂ ↔
      ∃ k ∈ vals₂, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x := fun x ↦ by
    rw [zmod2_eigenvalues]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · rintro (rfl | rfl); exacts [⟨1, by decide, by simp⟩, ⟨-1, by decide, by simp⟩]
    · simp only [vals₂, Finset.mem_insert, Finset.mem_singleton] at hk
      subst hkx; rcases hk with rfl | rfl <;> simp
  have h6 : ∀ x : AlgebraicClosure ℚ, x ∈ cayleyEigenvalues ℚ (ZMod 6) S₆ ↔
      ∃ k ∈ vals₆, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x := fun x ↦ by
    rw [K33_ZMod6_eigenvalues]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl)
      exacts [⟨3, by decide, by simp⟩, ⟨0, by decide, by simp⟩, ⟨-3, by decide, by simp⟩]
    · simp only [vals₆, Finset.mem_insert, Finset.mem_singleton] at hk
      subst hkx; rcases hk with rfl | rfl | rfl <;> simp
  obtain ⟨hne, hfin, horb, _, _, _, hidem⟩ :=
    orbitDimSums_cartesian_int hS₂ hS₆ h2 h6 (vals := vals) (by decide) (m := 6) (by decide)
  refine ⟨hScard, hne, hfin, horb, @fun instF ↦ (@hidem instF).trans (by norm_num)⟩

/-- Appendix A entry for $C_6 \,\square\, C_6$:
$\mathcal{A}_\mathbb{Q}(C_6 \,\square\, C_6) \simeq_a[\mathbb{Q}] \mathbb{Q}^9$, dimension $9$,
$9$ orbits, and $512$ idempotents. -/
theorem example_C6_box_C6 :
    let S₆ : Finset (ZMod 6) := {(1 : ZMod 6), -1}
    let S := cartesianConnectionSet S₆ S₆
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set (ZMod 6 × ZMod 6))) ≃ₐ[ℚ] (Fin 9 → ℚ)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set (ZMod 6 × ZMod 6)))) = 9 ∧
      (orbitPartition ℚ (ZMod 6 × ZMod 6) S).card = 9 ∧
      ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set (ZMod 6 × ZMod 6))) //
          IsIdempotentElem e}], @Fintype.card _ instF = 512 := by
  classical
  intro S₆ S
  have hS₆ : IsSymmetricConnectionSet (S₆ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₆ (by decide) (by decide)
  let vals₆ : Finset ℤ := {-2, -1, 1, 2}
  let vals : Finset ℤ := {-4, -3, -2, -1, 0, 1, 2, 3, 4}
  have h6 : ∀ x : AlgebraicClosure ℚ, x ∈ cayleyEigenvalues ℚ (ZMod 6) S₆ ↔
      ∃ k ∈ vals₆, algebraMap ℚ (AlgebraicClosure ℚ) (k : ℚ) = x := fun x ↦ by
    rw [zmod6_eigenvalues]
    refine ⟨?_, fun ⟨k, hk, hkx⟩ ↦ ?_⟩
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨2, by decide, by simp⟩, ⟨1, by decide, by simp⟩,
        ⟨-1, by decide, by simp⟩, ⟨-2, by decide, by simp⟩]
    · simp only [vals₆, Finset.mem_insert, Finset.mem_singleton] at hk
      subst hkx; rcases hk with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨hne, hfin, horb, _, _, _, hidem⟩ :=
    orbitDimSums_cartesian_int hS₆ hS₆ h6 h6 (vals := vals) (by decide) (m := 9) (by decide)
  refine ⟨hne, hfin, horb, @fun instF ↦ (@hidem instF).trans (by norm_num)⟩

end CartesianAndGridTables

end Papers.arxiv_2609_09222
