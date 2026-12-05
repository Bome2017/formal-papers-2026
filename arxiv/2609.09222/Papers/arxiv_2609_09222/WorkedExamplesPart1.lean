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
public import Papers.arxiv_2609_09222.MainDecomposition

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Spectral-Algebra Examples (Sections 13–15)

This module formalizes Sections 13.2–13.4, Figure 4, Example 14.1, and Example 15.2 of
`arXiv:2609.09222`:

1. **Section 13.2 (Example 13.2)**: constructs the explicit character family
   `z6z2AddChar`, proves the Wedderburn decomposition
   $\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
   \{(1, 0), (-1, 0), (0, 1)\})) \simeq_a[\mathbb{Q}] \mathbb{Q}^7$ (`example_Z6Z2`), and
   verifies the full $12$-character eigenvalue table together with algebraic multiplicity $4$ of
   the eigenvalue $0$ (`example_Z6Z2_table_and_zero_mult`).
2. **Section 13.3 (Example 13.3, Figure 4)**: proves the Wedderburn
   decomposition
   $\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
   \{(1, 0), (-1, 0), (0, 1)\})) \simeq_a[\mathbb{Q}] \mathbb{Q}^2 \times
   \mathbb{Q}[X]/(X^2 - X - 1) \times \mathbb{Q}[X]/(X^2 + 3X + 1)$ (`example_Z5Z2`) and
   formalizes the Galois orbit grid of Figure 4 inside $\mathbb{Q}(\zeta_5)^+$ with the
   automorphism $\sigma$ swapping $\alpha \leftrightarrow \beta$ (`fig_orbit_grid_Z5Z2`).
3. **Section 13.4 (`example_C5_box_C5`)**: proves the Wedderburn decomposition of the $5 \times 5$
   grid $C_5 \,\square\, C_5$ into $\mathbb{Q}^2 \times \mathbb{Q}[X]/(X^2 - X - 1) \times
   \mathbb{Q}[X]/(X^2 + 3X + 1)$ of dimension $6$ with $16$ idempotents.
4. **Examples 14.1 & 15.2 (`example_C7_over_F2`)**: computes the minimal polynomial
   $X(X^3 + X^2 + 1)$ of $C_7$ over $\mathbb{F}_2$, proves the factorization
   $X^7 - 1 = (X + 1)(X^3 + X^2 + 1)(X^3 + X + 1)$ into irreducibles over $\mathbb{F}_2$, and
   establishes $\mathcal{A}_{\mathbb{F}_2}(C_7) \simeq_a[\mathbb{F}_2]
   \mathbb{F}_2 \times \mathbb{F}_2[X]/(X^3 + X^2 + 1)$.

## Main declarations

- `Papers.arxiv_2609_09222.z6z2AddChar`,
  `Papers.arxiv_2609_09222.z6z2AddChar_apply`,
  `Papers.arxiv_2609_09222.z6z2AddChar_injective`,
  `Papers.arxiv_2609_09222.z6z2AddChar_surjective`,
  `Papers.arxiv_2609_09222.example_Z6Z2`,
  `Papers.arxiv_2609_09222.example_Z6Z2_table_and_zero_mult`.
- `Papers.arxiv_2609_09222.z5z2AddChar`,
  `Papers.arxiv_2609_09222.z5z2AddChar_apply`,
  `Papers.arxiv_2609_09222.example_Z5Z2`,
  `Papers.arxiv_2609_09222.fig_orbit_grid_Z5Z2`.
- `Papers.arxiv_2609_09222.example_C5_box_C5`.
- `Papers.arxiv_2609_09222.example_C7_over_F2`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections
13.2–13.4, Figure 4, Example 14.1, and Example 15.2).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Shared Private Helpers -/

section PrivateHelpers

private lemma adjMatrix_addCayley_mulVec_apply {K G : Type*} [CommRing K] [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (v : G → K) (x : G) :
    ((addCayley (S : Set G)).adjMatrix K *ᵥ v) x = ∑ s ∈ S, v (x + s) := by
  classical
  rw [adjMatrix_addCayley_eq_sum_translationMatrix K S hS, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, translationMatrix_apply, ite_mul,
    one_mul, zero_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (x + s)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma aeval_X_sub_C_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (c : ℚ) (v : V → ℚ) :
    (Polynomial.aeval A (X - C c)) *ᵥ v = 0 ↔ ∀ x, (A *ᵥ v) x = c * v x := by
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, funext_iff,
    Pi.smul_apply, smul_eq_mul, sub_eq_zero]

private lemma aeval_quad_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (b c : ℚ) (v : V → ℚ) :
    (Polynomial.aeval A (X ^ 2 + C b * X + C c)) *ᵥ v = 0 ↔
      ∀ x, (A *ᵥ (A *ᵥ v)) x + b * (A *ᵥ v) x + c * v x = 0 := by
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.add_mulVec, pow_two, ← Matrix.mulVec_mulVec,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Matrix.one_mulVec, funext_iff,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]

private lemma rat_isRoot_quad_int {b c : ℤ} {r : ℚ}
    (hr : Polynomial.IsRoot (X ^ 2 + C (b : ℚ) * X + C (c : ℚ)) r) :
    r.num ^ 2 + b * r.num * (r.den : ℤ) + c * (r.den : ℤ) ^ 2 = 0 := by
  rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hr
  have hnum : (r.num : ℚ) ^ 2 + (b : ℚ) * (r.num : ℚ) * (r.den : ℚ) +
      (c : ℚ) * (r.den : ℚ) ^ 2 = 0 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (r.den : ℚ) ^ 2) hr
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [← Rat.num_div_den r] at h1
    field_simp at h1
    linarith
  exact_mod_cast hnum

private lemma irreducible_quad_int_odd {b c : ℤ} (hb : b % 2 ≠ 0) (hc : c % 2 ≠ 0) :
    Irreducible (X ^ 2 + C (b : ℚ) * X + C (c : ℚ) : ℚ[X]) := by
  have hdeg : (X ^ 2 + C (b : ℚ) * X + C (c : ℚ) : ℚ[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun r hr ↦ ?_
  have hint := rat_isRoot_quad_int hr
  have hmod : (r.num ^ 2 + b * r.num * (r.den : ℤ) + c * (r.den : ℤ) ^ 2) % 2 = 0 := by
    rw [hint]; simp
  have hcop := r.reduced
  have h2 : ¬ (2 ∣ r.num.natAbs ∧ 2 ∣ r.den) := fun ⟨h1, h2⟩ ↦
    absurd (Nat.dvd_gcd h1 h2) (by rw [hcop]; decide)
  have hbmod : b % 2 = 1 := by omega
  have hcmod : c % 2 = 1 := by omega
  have hnum_div : (2 : ℤ) ∣ r.num ↔ 2 ∣ r.num.natAbs := by
    rw [← Int.natCast_dvd]; simp
  have hden_div : (2 : ℤ) ∣ (r.den : ℤ) ↔ 2 ∣ r.den := Int.natCast_dvd_natCast
  rcases Int.emod_two_eq_zero_or_one r.num with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one (r.den : ℤ) with h2' | h2'
  · exact h2 ⟨hnum_div.mp (Int.dvd_of_emod_eq_zero h1),
      hden_div.mp (Int.dvd_of_emod_eq_zero h2')⟩
  all_goals
    have hcalc : (r.num ^ 2 + b * r.num * (r.den : ℤ) + c * (r.den : ℤ) ^ 2) % 2 = 1 := by
      simp [sq, Int.add_emod, Int.mul_emod, h1, h2', hbmod, hcmod]
    omega

private lemma irreducible_X2_add_2X_sub_4 : Irreducible (X ^ 2 + 2 * X - 4 : ℚ[X]) := by
  have hdeg : (X ^ 2 + 2 * X - 4 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hdeg]; decide) fun r hr ↦ ?_
  have hr' : Polynomial.IsRoot (X ^ 2 + C ((2 : ℤ) : ℚ) * X + C ((-4 : ℤ) : ℚ)) r := by
    simpa [Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat, sub_eq_add_neg] using hr
  have hint := rat_isRoot_quad_int hr'
  have hsq : (2 : ℤ) ∣ r.num * r.num :=
    ⟨2 * (r.den : ℤ) ^ 2 - r.num * (r.den : ℤ), by linear_combination hint⟩
  have h2_num : (2 : ℤ) ∣ r.num := (Int.prime_two.dvd_mul.mp hsq).elim id id
  obtain ⟨k, hk⟩ := h2_num
  have h4 : 4 * (r.den : ℤ) ^ 2 = 4 * (k ^ 2 + k * (r.den : ℤ)) := by
    rw [hk] at hint
    linear_combination -hint
  have hden_sq : (r.den : ℤ) ^ 2 = k ^ 2 + k * (r.den : ℤ) :=
    Int.eq_of_mul_eq_mul_left (by decide) h4
  have h2_den : (2 : ℤ) ∣ (r.den : ℤ) := by
    rcases Int.emod_two_eq_zero_or_one (r.den : ℤ) with hmod | hmod
    · exact Int.dvd_of_emod_eq_zero hmod
    · have hmod_sq := congrArg (· % 2) hden_sq
      rcases Int.emod_two_eq_zero_or_one k with hk' | hk' <;>
        simp [sq, Int.add_emod, Int.mul_emod, hmod, hk'] at hmod_sq
  have hcop := r.reduced
  have h2_nat_num : 2 ∣ r.num.natAbs := Int.natCast_dvd.mp (by rw [hk]; exact dvd_mul_right _ _)
  have h2_nat_den : 2 ∣ r.den := Int.natCast_dvd_natCast.mp h2_den
  exact absurd (Nat.dvd_gcd h2_nat_num h2_nat_den) (by rw [hcop]; decide)

private def adjoinRootLinearEquiv (p : ℚ[X]) :
    AdjoinRoot p ≃ₗ[ℚ] (ℚ[X] ⧸ Ideal.span {p}) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_quotient_span_eq {p : ℚ[X]} (hp : p.Monic) :
    Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {p}) = p.natDegree := by
  rw [← (adjoinRootLinearEquiv p).finrank_eq,
    (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

private lemma finite_quotient_span {p : ℚ[X]} (hp : p.Monic) :
    Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {p}) := by
  have : Module.Finite ℚ (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  exact Module.Finite.equiv (adjoinRootLinearEquiv p)

private lemma pairwise_coprime_of_monic_irred {K : Type*} [Field K] {n : ℕ}
    (f : Fin n → K[X]) (hmon : ∀ i, (f i).Monic) (hirr : ∀ i, Irreducible (f i))
    (hne : ∀ i j, i ≠ j → f i ≠ f j) :
    Pairwise (Function.onFun IsCoprime f) := fun i j hij ↦
  (hirr i).coprime_iff_not_dvd.mpr fun hdvd ↦ by
    rcases (hirr j).dvd_iff.mp hdvd with hunit | hassoc
    · exact (hirr i).not_isUnit hunit
    · exact hne i j hij (Polynomial.eq_of_monic_of_associated (hmon i) (hmon j) hassoc.symm)

private lemma irreducible_deg3_zmod2 (p : (ZMod 2)[X]) (hp : p.natDegree = 3)
    (h0 : ¬ p.IsRoot 0) (h1 : ¬ p.IsRoot 1) : Irreducible p := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [hp]; decide) fun r hr ↦ ?_
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) r with rfl | rfl
  · exact h0 hr
  · exact h1 hr

private lemma quotient_algHom_eq_id_of_X {K : Type*} [Field K] (p : K[X])
    (F : (K[X] ⧸ Ideal.span {p}) →ₐ[K] (K[X] ⧸ Ideal.span {p}))
    (hX : F (Ideal.Quotient.mk (Ideal.span {p}) X) = Ideal.Quotient.mk (Ideal.span {p}) X) :
    F = AlgHom.id K _ := by
  ext x
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    change F (Ideal.Quotient.mk (Ideal.span {p}) q) = Ideal.Quotient.mk (Ideal.span {p}) q
    induction q using Polynomial.induction_on' with
    | add a b iha ihb => rw [map_add, map_add, iha, ihb]
    | monomial n c =>
      have hc : Ideal.Quotient.mk (Ideal.span {p}) (algebraMap K K[X] c) =
          algebraMap K (K[X] ⧸ Ideal.span {p}) c := by
        rw [← Ideal.Quotient.algebraMap_eq (Ideal.span {p}),
          ← IsScalarTower.algebraMap_apply K K[X] (K[X] ⧸ Ideal.span {p})]
      rw [← C_mul_X_pow_eq_monomial, ← Polynomial.algebraMap_eq,
        map_mul (Ideal.Quotient.mk (Ideal.span {p})),
        map_pow (Ideal.Quotient.mk (Ideal.span {p})), hc, map_mul F, map_pow F,
        AlgHom.commutes, hX, ← hc]

private noncomputable def quotientSubstAlgEquiv {K : Type*} [Field K] (p q g h : K[X])
    (hp : q ∣ Polynomial.aeval g p) (hq : p ∣ Polynomial.aeval h q)
    (hg : p ∣ Polynomial.aeval h g - X) (hh : q ∣ Polynomial.aeval g h - X) :
    (K[X] ⧸ Ideal.span {p}) ≃ₐ[K] (K[X] ⧸ Ideal.span {q}) :=
  let mkp := Ideal.Quotient.mkₐ K (Ideal.span {p})
  let mkq := Ideal.Quotient.mkₐ K (Ideal.span {q})
  let Φ : (K[X] ⧸ Ideal.span {p}) →ₐ[K] (K[X] ⧸ Ideal.span {q}) :=
    Ideal.Quotient.liftₐ _ (mkq.comp (Polynomial.aeval g)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, AlgHom.coe_comp, Function.comp_apply]
      have h0 : mkq (Polynomial.aeval g p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hp)
      rw [h0, zero_mul]
  let Ψ : (K[X] ⧸ Ideal.span {q}) →ₐ[K] (K[X] ⧸ Ideal.span {p}) :=
    Ideal.Quotient.liftₐ _ (mkp.comp (Polynomial.aeval h)) fun a ha ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, AlgHom.coe_comp, Function.comp_apply]
      have h0 : mkp (Polynomial.aeval h q) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hq)
      rw [h0, zero_mul]
  AlgEquiv.ofAlgHom Φ Ψ
    (quotient_algHom_eq_id_of_X q (Φ.comp Ψ) (by
      change Φ (Ψ (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X
      change Φ (mkp (Polynomial.aeval h X)) = _
      rw [Polynomial.aeval_X]
      change mkq (Polynomial.aeval g h) = mkq X
      exact sub_eq_zero.mp (by
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hh))))
    (quotient_algHom_eq_id_of_X p (Ψ.comp Φ) (by
      change Ψ (Φ (Ideal.Quotient.mk _ X)) = Ideal.Quotient.mk _ X
      change Ψ (mkq (Polynomial.aeval g X)) = _
      rw [Polynomial.aeval_X]
      change mkp (Polynomial.aeval h g) = mkp X
      exact sub_eq_zero.mp (by
        rw [← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hg))))

private lemma fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private lemma fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
private lemma fin7_cases :
    ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
private lemma zmod2_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
private lemma zmod5_cases : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
private lemma zmod6_cases :
    ∀ a : ZMod 6, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by decide

private lemma zmod6_primitive_root_identities {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) :
    ζ ^ 2 = ζ - 1 ∧ ζ ^ 3 = -1 ∧ ζ ^ 4 = -ζ ∧ ζ ^ 5 = 1 - ζ ∧ ζ ^ 6 = 1 := by
  have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
  have hsq3 : (ζ ^ 3) ^ 2 = 1 := by rw [← pow_mul, h6]
  have h3 : ζ ^ 3 = -1 :=
    (sq_eq_one_iff.mp hsq3).resolve_left (hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have hζ_ne_neg1 : ζ + 1 ≠ 0 := fun h ↦ by
    have h2 : ζ ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left h]; ring
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) h2
  have hmul : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by
    calc (ζ + 1) * (ζ ^ 2 - ζ + 1) = ζ ^ 3 + 1 := by ring
      _ = 0 := by rw [h3]; ring
  have h2 : ζ ^ 2 = ζ - 1 := by linear_combination (mul_eq_zero.mp hmul).resolve_left hζ_ne_neg1
  have h4 : ζ ^ 4 = -ζ := by calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
                                 _ = -ζ := by rw [h3]; ring
  have h5 : ζ ^ 5 = 1 - ζ := by calc ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
                                   _ = 1 - ζ := by rw [h3, h2]; ring
  exact ⟨h2, h3, h4, h5, h6⟩

end PrivateHelpers

/-! ### Section 13.2: The Group $\mathbb{Z}/6 \times \mathbb{Z}/2$ -/

section ExampleZ6Z2

/-- Explicit additive character $\chi_{(a, b)}$ of $\mathbb{Z}/6\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ sending $(x, y)$ to $\zeta^{ax} (-1)^{by}$ for a primitive $6$-th
root of unity $\zeta$. -/
@[expose] def z6z2AddChar (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (a : ZMod 6) (b : ZMod 2) :
    AddChar (ZMod 6 × ZMod 2) ℂ where
  toFun p := ζ ^ (a.val * p.1.val) * (-1 : ℂ) ^ (b.val * p.2.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    rw [Prod.fst_add, Prod.snd_add, ZMod.val_add, ZMod.val_add]
    have h6 : ζ ^ (a.val * ((p.1.val + q.1.val) % 6)) =
        ζ ^ (a.val * (p.1.val + q.1.val)) :=
      pow_eq_pow_of_modEq ((Nat.mod_modEq _ 6).mul_left a.val) hζ.pow_eq_one
    have h2 : (-1 : ℂ) ^ (b.val * ((p.2.val + q.2.val) % 2)) =
        (-1 : ℂ) ^ (b.val * (p.2.val + q.2.val)) :=
      pow_eq_pow_of_modEq ((Nat.mod_modEq _ 2).mul_left b.val) (by norm_num)
    rw [h6, h2, mul_add, mul_add, pow_add, pow_add]
    ring

/-- Evaluation formula for `z6z2AddChar`. -/
@[simp]
theorem z6z2AddChar_apply (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) (a : ZMod 6) (b : ZMod 2)
    (p : ZMod 6 × ZMod 2) :
    z6z2AddChar ζ hζ a b p = ζ ^ (a.val * p.1.val) * (-1 : ℂ) ^ (b.val * p.2.val) :=
  rfl

/-- Distinct pairs `(a, b) : ZMod 6 × ZMod 2` yield distinct additive characters
`z6z2AddChar ζ hζ a b`. -/
theorem z6z2AddChar_injective (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) :
    Function.Injective (fun p : ZMod 6 × ZMod 2 ↦ z6z2AddChar ζ hζ p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 : ζ ^ a₁.val = ζ ^ a₂.val := by
    simpa [show (1 : ZMod 6).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl] using
      DFunLike.congr_fun h ((1 : ZMod 6), (0 : ZMod 2))
  have ha : a₁ = a₂ := ZMod.val_injective 6 (hζ.pow_inj a₁.val_lt a₂.val_lt h1)
  have h2 : (-1 : ℂ) ^ b₁.val = (-1 : ℂ) ^ b₂.val := by
    simpa [show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] using
      DFunLike.congr_fun h ((0 : ZMod 6), (1 : ZMod 2))
  have hb : b₁ = b₂ := by
    rcases zmod2_cases b₁ with rfl | rfl <;> rcases zmod2_cases b₂ with rfl | rfl <;>
      first | rfl | (rw [show (0 : ZMod 2).val = 0 from rfl,
        show (1 : ZMod 2).val = 1 from rfl] at h2; norm_num at h2)
  exact Prod.ext ha hb

/-- Every complex additive character of `ZMod 6 × ZMod 2` is of the form
`z6z2AddChar ζ hζ a b`. -/
theorem z6z2AddChar_surjective (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) :
    Function.Surjective (fun p : ZMod 6 × ZMod 2 ↦ z6z2AddChar ζ hζ p.1 p.2) := by
  intro χ
  have h1_pow : (χ ((1 : ZMod 6), (0 : ZMod 2))) ^ 6 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h6 : 6 • ((1 : ZMod 6), (0 : ZMod 2)) = (0 : ZMod 6 × ZMod 2) := by decide
    rw [h6, AddChar.map_zero_eq_one]
  have h2_pow : (χ ((0 : ZMod 6), (1 : ZMod 2))) ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h2 : 2 • ((0 : ZMod 6), (1 : ZMod 2)) = (0 : ZMod 6 × ZMod 2) := by decide
    rw [h2, AddChar.map_zero_eq_one]
  obtain ⟨a₀, ha₀_lt, ha₀⟩ := hζ.eq_pow_of_pow_eq_one h1_pow
  let a : ZMod 6 := (a₀ : ZMod 6)
  have ha_val : a.val = a₀ := ZMod.val_natCast_of_lt ha₀_lt
  let b : ZMod 2 := if χ ((0 : ZMod 6), (1 : ZMod 2)) = 1 then 0 else 1
  have hb_pow : (-1 : ℂ) ^ b.val = χ ((0 : ZMod 6), (1 : ZMod 2)) := by
    rcases sq_eq_one_iff.mp h2_pow with h1 | hm1
    · simp [b, h1]
    · have hneg : (-1 : ℂ) ≠ 1 := by norm_num
      simp [b, hm1, hneg, show (1 : ZMod 2).val = 1 from rfl]
  refine ⟨(a, b), ?_⟩
  ext p
  have hp : p = p.1.val • ((1 : ZMod 6), (0 : ZMod 2)) +
      p.2.val • ((0 : ZMod 6), (1 : ZMod 2)) := by
    ext <;> simp
  conv_rhs => rw [hp, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow,
    AddChar.map_nsmul_eq_pow, ← ha₀, ← hb_pow]
  rw [z6z2AddChar_apply, ha_val, pow_mul, pow_mul]

/-- Example 13.2:
$\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
\{(1, 0), (-1, 0), (0, 1)\})) \simeq_a[\mathbb{Q}] \mathbb{Q}^7$, with dimension $7$ and
$2^7 = 128$ idempotents. -/
theorem example_Z6Z2 :
    let G := ZMod 6 × ZMod 2
    let S : Finset G := {((1 : ZMod 6), (0 : ZMod 2)), ((-1 : ZMod 6), (0 : ZMod 2)),
      ((0 : ZMod 6), (1 : ZMod 2))}
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin 7 → ℚ)) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 7 ∧
    ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
      @Fintype.card _ instF = 128 := by
  intro G S
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  let r : Fin 7 → ℚ := ![3, 2, 1, 0, -1, -2, -3]
  let f : Fin 7 → ℚ[X] := fun i ↦ X - C (r i)
  have hprod : (∏ i : Fin 7, f i) =
      (X - 3) * (X - 2) * (X - 1) * X * (X + 1) * (X + 2) * (X + 3) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, f, r,
      Matrix.cons_val_zero, Matrix.cons_val_succ, map_neg, map_zero, map_one, map_ofNat,
      sub_neg_eq_add, sub_zero]
    ring
  have hS_cs : ∀ χ : AddChar G ℂ, charSum S χ = χ (1, 0) + (χ (1, 0))⁻¹ + χ (0, 1) := by
    intro χ
    rw [charSum_def]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      show ((-1 : ZMod 6), (0 : ZMod 2)) = -((1 : ZMod 6), (0 : ZMod 2)) from by decide,
      AddChar.map_neg_eq_inv]
    ring
  have haev : Polynomial.aeval ((addCayley (S : Set G)).adjMatrix ℚ) (∏ i : Fin 7, f i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_sym _ fun χ ↦ ?_
    rw [hprod]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.map_ofNat, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    set ω : ℂ := χ (1, 0)
    set ε : ℂ := χ (0, 1)
    have hω6 : ω ^ 6 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h6 : 6 • ((1 : ZMod 6), (0 : ZMod 2)) = (0 : G) := by decide
      rw [h6, AddChar.map_zero_eq_one]
    have hε2 : ε ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h2 : 2 • ((0 : ZMod 6), (1 : ZMod 2)) = (0 : G) := by decide
      rw [h2, AddChar.map_zero_eq_one]
    have hω_ne : ω ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide)] at hω6
      exact zero_ne_one hω6
    have hfac : (ω - 1) * (ω + 1) * (ω ^ 2 - ω + 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc (ω - 1) * (ω + 1) * (ω ^ 2 - ω + 1) * (ω ^ 2 + ω + 1) = ω ^ 6 - 1 := by ring
        _ = 0 := by rw [hω6, sub_self]
    have hsum_cases : ω + ω⁻¹ = 2 ∨ ω + ω⁻¹ = -2 ∨ ω + ω⁻¹ = 1 ∨ ω + ω⁻¹ = -1 := by
      rcases mul_eq_zero.mp hfac with h123 | h4
      · rcases mul_eq_zero.mp h123 with h12 | h3
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · left; rw [sub_eq_zero.mp h1, inv_one]; ring
          · right; left; rw [eq_neg_of_add_eq_zero_left h2, inv_neg, inv_one]; ring
        · right; right; left
          have hsub : ω + ω⁻¹ - 1 = ω⁻¹ * (ω ^ 2 - ω + 1) := by field_simp; ring
          rw [h3, mul_zero] at hsub; exact sub_eq_zero.mp hsub
      · right; right; right
        have hadd : ω + ω⁻¹ + 1 = ω⁻¹ * (ω ^ 2 + ω + 1) := by field_simp; ring
        rw [h4, mul_zero] at hadd; exact eq_neg_of_add_eq_zero_left hadd
    have hε_cases : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε2
    rw [hS_cs χ]
    rcases hsum_cases with h | h | h | h <;> rcases hε_cases with hε | hε <;>
      (dsimp [ω, ε] at h hε; rw [h, hε]; ring)
  have hmulVec : ∀ (w : G → ℚ) (x : G),
      ((addCayley (S : Set G)).adjMatrix ℚ *ᵥ w) x =
        w (x + (1, 0)) + w (x + (-1, 0)) + w (x + (0, 1)) := fun w x ↦ by
    rw [adjMatrix_addCayley_mulVec_apply hS_sym w x]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  let u1Z : ZMod 6 → ℤ := ![2, 1, -1, -2, -1, 1]
  let u2Z : ZMod 6 → ℤ := ![1, -1, 1, -1, 1, -1]
  let u3Z : ZMod 6 → ℤ := ![2, -1, -1, 2, -1, -1]
  let s2Z : ZMod 2 → ℤ := ![1, -1]
  let u1 : ZMod 6 → ℚ := fun a ↦ (u1Z a : ℚ)
  let u2 : ZMod 6 → ℚ := fun a ↦ (u2Z a : ℚ)
  let u3 : ZMod 6 → ℚ := fun a ↦ (u3Z a : ℚ)
  let s2 : ZMod 2 → ℚ := fun b ↦ (s2Z b : ℚ)
  have hu1 : ∀ a : ZMod 6, u1 (a + 1) + u1 (a + (-1)) = u1 a := fun a ↦ by
    dsimp [u1]; exact_mod_cast (by
      rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide :
      u1Z (a + 1) + u1Z (a + (-1)) = u1Z a)
  have hu2 : ∀ a : ZMod 6, u2 (a + 1) + u2 (a + (-1)) = -2 * u2 a := fun a ↦ by
    dsimp [u2]; exact_mod_cast (by
      rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide :
      u2Z (a + 1) + u2Z (a + (-1)) = -2 * u2Z a)
  have hu3 : ∀ a : ZMod 6, u3 (a + 1) + u3 (a + (-1)) = -u3 a := fun a ↦ by
    dsimp [u3]; exact_mod_cast (by
      rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;> decide :
      u3Z (a + 1) + u3Z (a + (-1)) = -u3Z a)
  have hs2 : ∀ b : ZMod 2, s2 (b + 1) = -s2 b := fun b ↦ by
    dsimp [s2]; exact_mod_cast (by
      rcases zmod2_cases b with rfl | rfl <;> decide : s2Z (b + 1) = -s2Z b)
  let v : Fin 7 → (G → ℚ) :=
    ![fun _ ↦ 1, fun p ↦ u1 p.1, fun p ↦ s2 p.2, fun p ↦ u1 p.1 * s2 p.2,
      fun p ↦ u2 p.1, fun p ↦ u3 p.1 * s2 p.2, fun p ↦ u2 p.1 * s2 p.2]
  have hirr : ∀ i : Fin 7, Irreducible (f i) := fun i ↦ Polynomial.irreducible_X_sub_C (r i)
  have hf_ne : ∀ i j : Fin 7, i ≠ j → f i ≠ f j := fun i j hij heq ↦ by
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) heq
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | (dsimp [f, r] at h0; norm_num at h0)
  have hG1 : ∀ (a : ZMod 6) (b : ZMod 2), ((a, b) + (1, 0) : G) = (a + 1, b) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hG2 : ∀ (a : ZMod 6) (b : ZMod 2), ((a, b) + (-1, 0) : G) = (a + (-1), b) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hG3 : ∀ (a : ZMod 6) (b : ZMod 2), ((a, b) + (0, 1) : G) = (a, b + 1) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hmin : minpoly ℚ ((addCayley (S : Set G)).adjMatrix ℚ) = ∏ i : Fin 7, f i := by
    refine minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f v
      (fun i ↦ monic_X_sub_C (r i)) hirr hf_ne haev (fun i ↦ ?_)
    rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨fun h ↦ by
        have h0 := congrFun h (0, 0)
        dsimp [v, u1, u2, u3, s2, u1Z, u2Z, u3Z, s2Z] at h0
        norm_num at h0,
        (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun ⟨a, b⟩ ↦ ?_⟩
      rw [hmulVec, hG1, hG2, hG3]
      dsimp [v, r]
      first
      | ring1
      | linear_combination hu1 a
      | linear_combination hs2 b
      | linear_combination (s2 b) * hu1 a + (u1 a) * hs2 b
      | linear_combination hu2 a
      | linear_combination (s2 b) * hu3 a + (u3 a) * hs2 b
      | linear_combination (s2 b) * hu2 a + (u2 a) * hs2 b
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_of_monic_irred f (fun i ↦ monic_X_sub_C (r i)) hirr hf_ne
  let e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ] (Fin 7 → ℚ) :=
    (spectralAlgebraEquivQuotientMinpoly ℚ (addCayley (S : Set G))).trans
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin])).trans
        ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans
          (AlgEquiv.piCongrRight fun i ↦ quotientSpanXSubCAlgEquiv ℚ (r i))))
  refine ⟨⟨e⟩, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  · intro instF
    have horb : (orbitPartition ℚ G S).card = 7 :=
      (card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS_sym (by simp) f hirr hmin).trans
        (Fintype.card_fin 7)
    rw [card_isIdempotentElem_spectralAlgebra (instF := instF) ℚ hS_sym (by simp), horb]
    decide

/-- Example 13.2: full $12$-character eigenvalue table for
$\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
\{(1, 0), (-1, 0), (0, 1)\})$, the seven distinct eigenvalues $\{-3, -2, -1, 0, 1, 2, 3\}$, and
algebraic multiplicity $4$ of $0$ occurring at $(a, b) \in \{(1, 1), (2, 0), (4, 0), (5, 1)\}$. -/
theorem example_Z6Z2_table_and_zero_mult (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 6) :
    let G := ZMod 6 × ZMod 2
    let S : Finset G := {((1 : ZMod 6), (0 : ZMod 2)), ((-1 : ZMod 6), (0 : ZMod 2)),
      ((0 : ZMod 6), (1 : ZMod 2))}
    let lam (a : ZMod 6) (b : ZMod 2) : ℂ := charSum S (z6z2AddChar ζ hζ a b)
    (lam 0 0 = 3 ∧ lam 0 1 = 1 ∧ lam 1 0 = 2 ∧ lam 1 1 = 0 ∧
      lam 2 0 = 0 ∧ lam 2 1 = -2 ∧ lam 3 0 = -1 ∧ lam 3 1 = -3 ∧
      lam 4 0 = 0 ∧ lam 4 1 = -2 ∧ lam 5 0 = 2 ∧ lam 5 1 = 0) ∧
    Finset.univ.image (charSum S : AddChar G ℂ → ℂ) = {(-3 : ℂ), -2, -1, 0, 1, 2, 3} ∧
    (Finset.univ.filter (fun χ : AddChar G ℂ ↦ charSum S χ = 0)).card = 4 ∧
    Finset.univ.filter (fun χ : AddChar G ℂ ↦ charSum S χ = 0) =
      ({(1, 1), (2, 0), (4, 0), (5, 1)} : Finset G).image (fun p ↦ z6z2AddChar ζ hζ p.1 p.2) := by
  classical
  intro G S lam
  obtain ⟨h2, h3, h4, h5, h6⟩ := zmod6_primitive_root_identities hζ
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 6) := fun m ↦
    pow_eq_pow_of_modEq (Nat.mod_modEq m 6).symm h6
  have hlam : ∀ a : ZMod 6, ∀ b : ZMod 2,
      lam a b = ζ ^ (a.val % 6) + ζ ^ ((a.val * 5) % 6) + (-1 : ℂ) ^ b.val := by
    intro a b
    dsimp [lam]
    rw [charSum_def]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      z6z2AddChar_apply, z6z2AddChar_apply, z6z2AddChar_apply]
    rw [show (1 : ZMod 6).val = 1 from rfl, show (-1 : ZMod 6).val = 5 from rfl,
      show (0 : ZMod 6).val = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl,
      show (1 : ZMod 2).val = 1 from rfl]
    simp only [mul_zero, mul_one, pow_zero, one_mul]
    rw [hmod a.val, hmod (a.val * 5)]
    ring
  have hv6 : (0 : ZMod 6).val = 0 ∧ (1 : ZMod 6).val = 1 ∧ (2 : ZMod 6).val = 2 ∧
      (3 : ZMod 6).val = 3 ∧ (4 : ZMod 6).val = 4 ∧ (5 : ZMod 6).val = 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hv2 : (0 : ZMod 2).val = 0 ∧ (1 : ZMod 2).val = 1 := ⟨rfl, rfl⟩
  have h00 : lam 0 0 = 3 := by rw [hlam, hv6.1, hv2.1]; norm_num
  have h01 : lam 0 1 = 1 := by rw [hlam, hv6.1, hv2.2]; norm_num
  have h10 : lam 1 0 = 2 := by rw [hlam, hv6.2.1, hv2.1]; norm_num [h5]
  have h11 : lam 1 1 = 0 := by rw [hlam, hv6.2.1, hv2.2]; norm_num [h5]
  have h20 : lam 2 0 = 0 := by rw [hlam, hv6.2.2.1, hv2.1]; norm_num [h2, h4]; ring
  have h21 : lam 2 1 = -2 := by rw [hlam, hv6.2.2.1, hv2.2]; norm_num [h2, h4]; ring
  have h30 : lam 3 0 = -1 := by rw [hlam, hv6.2.2.2.1, hv2.1]; norm_num [h3]
  have h31 : lam 3 1 = -3 := by rw [hlam, hv6.2.2.2.1, hv2.2]; norm_num [h3]
  have h40 : lam 4 0 = 0 := by rw [hlam, hv6.2.2.2.2.1, hv2.1]; norm_num [h4, h2]; ring
  have h41 : lam 4 1 = -2 := by rw [hlam, hv6.2.2.2.2.1, hv2.2]; norm_num [h4, h2]; ring
  have h50 : lam 5 0 = 2 := by rw [hlam, hv6.2.2.2.2.2, hv2.1]; norm_num [h5]
  have h51 : lam 5 1 = 0 := by rw [hlam, hv6.2.2.2.2.2, hv2.2]; norm_num [h5]
  have htable : lam 0 0 = 3 ∧ lam 0 1 = 1 ∧ lam 1 0 = 2 ∧ lam 1 1 = 0 ∧
      lam 2 0 = 0 ∧ lam 2 1 = -2 ∧ lam 3 0 = -1 ∧ lam 3 1 = -3 ∧
      lam 4 0 = 0 ∧ lam 4 1 = -2 ∧ lam 5 0 = 2 ∧ lam 5 1 = 0 :=
    ⟨h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51⟩
  have hzero_iff : ∀ a : ZMod 6, ∀ b : ZMod 2,
      lam a b = 0 ↔ (a, b) ∈ ({(1, 1), (2, 0), (4, 0), (5, 1)} : Finset G) := fun a b ↦ by
    rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      simp only [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51] <;>
      first | exact ⟨fun _ ↦ by decide, fun _ ↦ trivial⟩ |
        exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h (by decide)⟩
  have himg : Finset.univ.image (charSum S : AddChar G ℂ → ℂ) =
      {(-3 : ℂ), -2, -1, 0, 1, 2, 3} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨χ, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := z6z2AddChar_surjective ζ hζ χ
      change lam a b = -3 ∨ lam a b = -2 ∨ lam a b = -1 ∨ lam a b = 0 ∨
        lam a b = 1 ∨ lam a b = 2 ∨ lam a b = 3
      rcases zmod6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases zmod2_cases b with rfl | rfl <;>
        simp [h00, h01, h10, h11, h20, h21, h30, h31, h40, h41, h50, h51]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨z6z2AddChar ζ hζ 3 1, h31⟩, ⟨z6z2AddChar ζ hζ 2 1, h21⟩,
        ⟨z6z2AddChar ζ hζ 3 0, h30⟩, ⟨z6z2AddChar ζ hζ 1 1, h11⟩,
        ⟨z6z2AddChar ζ hζ 0 1, h01⟩, ⟨z6z2AddChar ζ hζ 1 0, h10⟩,
        ⟨z6z2AddChar ζ hζ 0 0, h00⟩]
  have hfilt : Finset.univ.filter (fun χ : AddChar G ℂ ↦ charSum S χ = 0) =
      ({(1, 1), (2, 0), (4, 0), (5, 1)} : Finset G).image
        (fun p ↦ z6z2AddChar ζ hζ p.1 p.2) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hχ
      obtain ⟨⟨a, b⟩, rfl⟩ := z6z2AddChar_surjective ζ hζ χ
      exact ⟨(a, b), (hzero_iff a b).mp hχ, rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact (hzero_iff a b).mpr hab
  have hcard : (Finset.univ.filter (fun χ : AddChar G ℂ ↦ charSum S χ = 0)).card = 4 := by
    rw [hfilt, Finset.card_image_of_injective _ (z6z2AddChar_injective ζ hζ)]
    decide
  exact ⟨htable, himg, hcard, hfilt⟩

end ExampleZ6Z2

/-! ### Section 13.3: The Group $\mathbb{Z}/5 \times \mathbb{Z}/2$ and Figure 4 -/

section ExampleZ5Z2

/-- Explicit additive character $\chi_{(a, b)}$ of $\mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ sending $(x, y)$ to $\zeta^{ax} (-1)^{by}$ for a primitive $5$-th
root of unity $\zeta$. -/
@[expose] def z5z2AddChar {K : Type*} [CommRing K] (ζ : K) (hζ : IsPrimitiveRoot ζ 5)
    (a : ZMod 5) (b : ZMod 2) : AddChar (ZMod 5 × ZMod 2) K where
  toFun p := ζ ^ (a.val * p.1.val) * (-1 : K) ^ (b.val * p.2.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    rw [Prod.fst_add, Prod.snd_add, ZMod.val_add, ZMod.val_add]
    have h5 : ζ ^ (a.val * ((p.1.val + q.1.val) % 5)) =
        ζ ^ (a.val * (p.1.val + q.1.val)) :=
      pow_eq_pow_of_modEq ((Nat.mod_modEq _ 5).mul_left a.val) hζ.pow_eq_one
    have h2 : (-1 : K) ^ (b.val * ((p.2.val + q.2.val) % 2)) =
        (-1 : K) ^ (b.val * (p.2.val + q.2.val)) :=
      pow_eq_pow_of_modEq ((Nat.mod_modEq _ 2).mul_left b.val) (by ring)
    rw [h5, h2, mul_add, mul_add, pow_add, pow_add]
    ring

/-- Evaluation formula for `z5z2AddChar`. -/
@[simp]
theorem z5z2AddChar_apply {K : Type*} [CommRing K] (ζ : K) (hζ : IsPrimitiveRoot ζ 5)
    (a : ZMod 5) (b : ZMod 2) (p : ZMod 5 × ZMod 2) :
    z5z2AddChar ζ hζ a b p = ζ ^ (a.val * p.1.val) * (-1 : K) ^ (b.val * p.2.val) :=
  rfl

/-- Example 13.3:
$\mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
\{(1, 0), (-1, 0), (0, 1)\})) \simeq_a[\mathbb{Q}] \mathbb{Q} \times \mathbb{Q} \times
\mathbb{Q}[X]/(X^2 - X - 1) \times \mathbb{Q}[X]/(X^2 + 3X + 1)$, with dimension $6$ and
$2^4 = 16$ idempotents. -/
theorem example_Z5Z2 :
    let G := ZMod 5 × ZMod 2
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 2)), ((-1 : ZMod 5), (0 : ZMod 2)),
      ((0 : ZMod 5), (1 : ZMod 2))}
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])})) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 6 ∧
    ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
      @Fintype.card _ instF = 16 := by
  intro G S
  have hmin := example_Z5Z2_bezout.1
  let f : Fin 4 → ℚ[X] := ![X - C 3, X - C 1, X ^ 2 - X - 1, X ^ 2 + 3 * X + 1]
  have hprod : (∏ i : Fin 4, f i) =
      (X - 3) * (X - 1) * (X ^ 2 - X - 1) * (X ^ 2 + 3 * X + 1) := by
    rw [Fin.prod_univ_four]
    dsimp [f]
    simp only [map_ofNat, map_one]
  have hirr_q1 : Irreducible (X ^ 2 - X - 1 : ℚ[X]) := by
    convert irreducible_quad_int_odd (b := -1) (c := -1) (by decide) (by decide) using 1
    simp only [Int.cast_neg, Int.cast_one, map_neg, map_one]
    ring
  have hirr_q2 : Irreducible (X ^ 2 + 3 * X + 1 : ℚ[X]) := by
    convert irreducible_quad_int_odd (b := 3) (c := 1) (by decide) (by decide) using 1
    simp only [Int.cast_ofNat, Int.cast_one, map_ofNat, map_one]
  have hirr : ∀ i : Fin 4, Irreducible (f i) := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact Polynomial.irreducible_X_sub_C 3
    · exact Polynomial.irreducible_X_sub_C 1
    · exact hirr_q1
    · exact hirr_q2
  have hmon : ∀ i : Fin 4, (f i).Monic := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp [f] <;> monicity!
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_of_monic_irred f hmon hirr fun i j hij heq ↦ by
      have h3 := congrArg (fun p : ℚ[X] ↦ p.eval 3) heq
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim | (dsimp [f] at h3; norm_num at h3)
  let e0 : (ℚ[X] ⧸ Ideal.span {f 0}) ≃ₐ[ℚ] ℚ :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ 3)
  let e1 : (ℚ[X] ⧸ Ideal.span {f 1}) ≃ₐ[ℚ] ℚ :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ 1)
  let e2 : (ℚ[X] ⧸ Ideal.span {f 2}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) :=
    Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])
  let e3 : (ℚ[X] ⧸ Ideal.span {f 3}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])
  let eFactors : (∀ i : Fin 4, ℚ[X] ⧸ Ideal.span {f i}) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    (fourFactorProdAlgEquiv ℚ (F := fun i ↦ ℚ[X] ⧸ Ideal.span {f i})).trans
      (prodCongrAlgEquiv e0 (prodCongrAlgEquiv e1 (prodCongrAlgEquiv e2 e3)))
  let e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    (spectralAlgebraEquivQuotientMinpoly ℚ (addCayley (S : Set G))).trans
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin, ← hprod])).trans
        ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans eFactors))
  have : Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) :=
    finite_quotient_span (by monicity!)
  have : Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    finite_quotient_span (by monicity!)
  have hfin_q1 : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) = 2 := by
    rw [finrank_quotient_span_eq (by monicity!)]; compute_degree!
  have hfin_q2 : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) = 2 := by
    rw [finrank_quotient_span_eq (by monicity!)]; compute_degree!
  refine ⟨⟨e⟩, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, hfin_q1, hfin_q2]
  · intro instF
    have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
      isSymmetricConnectionSet_of_finset S (by decide) (by decide)
    have horb : (orbitPartition ℚ G S).card = 4 :=
      (card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS_sym (by simp) f hirr
        (by rw [hmin, ← hprod])).trans (Fintype.card_fin 4)
    rw [card_isIdempotentElem_spectralAlgebra (instF := instF) ℚ hS_sym (by simp), horb]
    norm_num

/-- Figure 4: Galois orbit grid for
$\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z},
\{(1, 0), (-1, 0), (0, 1)\})$ inside $\mathbb{Q}(\zeta_5)^+$, giving all $10$ grid cell
eigenvalues $\lambda_{(a, b)}$, the quadratic relations $\alpha + \beta = -1$,
$\alpha \beta = -1$, $(\alpha - \beta)^2 = 5$, and the Galois automorphism
$\sigma \in \mathrm{Aut}(\mathbb{Q}(\zeta_5)^+ / \mathbb{Q})$ swapping $\alpha \leftrightarrow
\beta$ (and $\sqrt{5} \leftrightarrow -\sqrt{5}$), mapping Orbit A ($\alpha + 1 \leftrightarrow
\beta + 1$) and Orbit B ($\alpha - 1 \leftrightarrow \beta - 1$). -/
theorem fig_orbit_grid_Z5Z2 :
    let G := ZMod 5 × ZMod 2
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 2)), ((-1 : ZMod 5), (0 : ZMod 2)),
      ((0 : ZMod 5), (1 : ZMod 2))}
    let : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
      @CyclotomicField.isCyclotomicExtension 5 inferInstance ℚ _ _
    let L := CyclotomicField 5 ℚ
    let Kplus := NumberField.maximalRealSubfield L
    let ζ : L := IsCyclotomicExtension.zeta 5 ℚ L
    let hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ L
    let α : L := ζ + ζ⁻¹
    let β : L := ζ ^ 2 + ζ ^ (-2 : ℤ)
    let lam (a : ZMod 5) (b : ZMod 2) : L := charSum S (z5z2AddChar ζ hζ a b)
    α + β = -1 ∧ α * β = -1 ∧ (α - β) ^ 2 = 5 ∧
    (lam 0 0 = 3 ∧ lam 0 1 = 1 ∧
      lam 1 0 = α + 1 ∧ lam 4 0 = α + 1 ∧ lam 2 0 = β + 1 ∧ lam 3 0 = β + 1 ∧
      lam 1 1 = α - 1 ∧ lam 4 1 = α - 1 ∧ lam 2 1 = β - 1 ∧ lam 3 1 = β - 1) ∧
    (∀ a b, lam a b ∈ Kplus) ∧
    ∃ σ : Kplus ≃ₐ[ℚ] Kplus,
      (∀ a b, ∃ y : Kplus, (y : L) = lam a b ∧ (σ y : L) = lam (2 * a) b) ∧
      ∃ xα xβ : Kplus, (xα : L) = α ∧ (xβ : L) = β ∧
        σ xα = xβ ∧ σ xβ = xα ∧ σ (xα - xβ) = -(xα - xβ) := by
  intro G S instCyc L Kplus ζ hζ α β lam
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hsum5 : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    have hmul : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [h5, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by decide)))
  have hinv1 : ζ⁻¹ = ζ ^ 4 := by
    apply mul_right_cancel₀ hζ_ne
    rw [inv_mul_cancel₀ hζ_ne, show ζ ^ 4 * ζ = ζ ^ 5 by ring, h5]
  have hinv2 : ζ ^ (-2 : ℤ) = ζ ^ 3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hζ_ne)
    rw [zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 2 hζ_ne),
      show ζ ^ 3 * ζ ^ 2 = ζ ^ 5 by ring, h5]
  have hαβ_sum : α + β = -1 := by
    dsimp [α, β]; rw [hinv1, hinv2]; linear_combination hsum5
  have hαβ_mul : α * β = -1 := by
    dsimp [α, β]; rw [hinv1, hinv2]
    have hexp : (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3) = ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 7 := by ring
    rw [hexp, show ζ ^ 6 = ζ ^ 5 * ζ by ring, show ζ ^ 7 = ζ ^ 5 * ζ ^ 2 by ring,
      h5, one_mul, one_mul]
    linear_combination hsum5
  have hdiff_sq : (α - β) ^ 2 = 5 := by
    calc (α - β) ^ 2 = (α + β) ^ 2 - 4 * (α * β) := by ring
      _ = (-1) ^ 2 - 4 * (-1) := by rw [hαβ_sum, hαβ_mul]
      _ = 5 := by ring
  have hmod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 5) := fun m ↦
    pow_eq_pow_of_modEq (Nat.mod_modEq m 5).symm h5
  have hlam : ∀ a : ZMod 5, ∀ b : ZMod 2,
      lam a b = ζ ^ a.val + ζ ^ ((a.val * 4) % 5) + (-1 : L) ^ b.val := by
    intro a b
    dsimp [lam]
    rw [charSum_def]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      z5z2AddChar_apply, z5z2AddChar_apply, z5z2AddChar_apply,
      show (1 : ZMod 5).val = 1 from rfl, show (-1 : ZMod 5).val = 4 from rfl,
      show (0 : ZMod 5).val = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl,
      show (1 : ZMod 2).val = 1 from rfl]
    simp only [mul_zero, mul_one, pow_zero, one_mul]
    rw [hmod (a.val * 4)]
    ring
  have hv5 : (0 : ZMod 5).val = 0 ∧ (1 : ZMod 5).val = 1 ∧ (2 : ZMod 5).val = 2 ∧
      (3 : ZMod 5).val = 3 ∧ (4 : ZMod 5).val = 4 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hv2 : (0 : ZMod 2).val = 0 ∧ (1 : ZMod 2).val = 1 := ⟨rfl, rfl⟩
  have hgrid : lam 0 0 = 3 ∧ lam 0 1 = 1 ∧
      lam 1 0 = α + 1 ∧ lam 4 0 = α + 1 ∧ lam 2 0 = β + 1 ∧ lam 3 0 = β + 1 ∧
      lam 1 1 = α - 1 ∧ lam 4 1 = α - 1 ∧ lam 2 1 = β - 1 ∧ lam 3 1 = β - 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlam, hv5.1, hv2.1]; simp only [pow_zero]; ring
    · rw [hlam, hv5.1, hv2.2]; simp only [pow_zero, pow_one]; ring
    · rw [hlam, hv5.2.1, hv2.1]; dsimp [α]; rw [hinv1]; simp only [pow_zero, pow_one]
    · rw [hlam, hv5.2.2.2.2, hv2.1]; dsimp [α]; rw [hinv1]; simp only [pow_zero, pow_one]; ring
    · rw [hlam, hv5.2.2.1, hv2.1]; dsimp [β]; rw [hinv2]; simp only [pow_zero]
    · rw [hlam, hv5.2.2.2.1, hv2.1]; dsimp [β]; rw [hinv2]; simp only [pow_zero]; ring
    · rw [hlam, hv5.2.1, hv2.2]; dsimp [α]; rw [hinv1]; simp only [pow_one]; ring
    · rw [hlam, hv5.2.2.2.2, hv2.2]; dsimp [α]; rw [hinv1]; simp only [pow_one]; ring
    · rw [hlam, hv5.2.2.1, hv2.2]; dsimp [β]; rw [hinv2]; simp only [pow_one]; ring
    · rw [hlam, hv5.2.2.2.1, hv2.2]; dsimp [β]; rw [hinv2]; simp only [pow_one]; ring
  have hmem_lam : ∀ a b, lam a b ∈ Kplus := by
    intro a b
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro φ
    have hφζ5 : (φ ζ) ^ 5 = 1 := by rw [← map_pow, h5, map_one]
    have hnormζ : ‖φ ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg (φ ζ)) (by decide : 5 ≠ 0)).mp
        (by rw [← norm_pow, hφζ5, norm_one])
    have hstarζ : star (φ ζ) = (φ ζ)⁻¹ :=
      (inv_eq_of_mul_eq_one_right
        (by rw [RCLike.star_def, Complex.mul_conj', hnormζ, Complex.ofReal_one, one_pow])).symm
    have hlam_eq : lam a b = ζ ^ a.val + (ζ ^ a.val)⁻¹ + (-1 : L) ^ b.val := by
      rw [hlam a b]
      have hinv_a : ζ ^ (a.val * 4 % 5) = (ζ ^ a.val)⁻¹ := by
        rw [← hmod (a.val * 4)]
        apply mul_right_cancel₀ (pow_ne_zero a.val hζ_ne)
        rw [inv_mul_cancel₀ (pow_ne_zero a.val hζ_ne), ← pow_add,
          show a.val * 4 + a.val = 5 * a.val by ring, pow_mul, h5, one_pow]
      rw [hinv_a]
    rw [hlam_eq, map_add, map_add, map_pow, map_inv₀, map_pow, map_pow, map_neg, map_one,
      star_add, star_add, star_inv₀, star_pow, star_pow, star_neg, star_one, hstarζ,
      inv_pow, inv_inv, add_comm (φ ζ ^ a.val)⁻¹]
  let σL : L ≃ₐ[ℚ] L :=
    (IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5))).symm
      (ZMod.unitOfCoprime 2 (by decide))
  have hσL_ζ : σL ζ = ζ ^ 2 := by
    dsimp [σL]
    rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta,
      show ((ZMod.unitOfCoprime 2 (by decide) : (ZMod 5)ˣ) : ZMod 5).val = 2 by decide]
  have hσ_mem : ∀ (g : L ≃ₐ[ℚ] L) {x : L}, x ∈ Kplus → g x ∈ Kplus := fun g x hx ↦ by
    rw [NumberField.mem_maximalRealSubfield_iff] at hx ⊢
    exact fun φ ↦ hx (φ.comp g.toAlgHom)
  let σ : Kplus ≃ₐ[ℚ] Kplus :=
    { toFun := fun x ↦ ⟨σL x.1, hσ_mem σL x.2⟩
      invFun := fun x ↦ ⟨σL.symm x.1, hσ_mem σL.symm x.2⟩
      left_inv := fun x ↦ Subtype.ext (σL.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σL.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σL x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add σL x.1 y.1)
      commutes' := fun q ↦ Subtype.ext (σL.commutes q) }
  have hα_mem : α ∈ Kplus := by
    have h : α + 1 - 1 ∈ Kplus := sub_mem (hgrid.2.2.1 ▸ hmem_lam 1 0) Kplus.one_mem
    rwa [add_sub_cancel_right] at h
  have hβ_mem : β ∈ Kplus := by
    have h : β + 1 - 1 ∈ Kplus := sub_mem (hgrid.2.2.2.2.1 ▸ hmem_lam 2 0) Kplus.one_mem
    rwa [add_sub_cancel_right] at h
  let xα : Kplus := ⟨α, hα_mem⟩
  let xβ : Kplus := ⟨β, hβ_mem⟩
  have hσL_α : σL α = β := by
    dsimp [α, β]; rw [map_add, map_inv₀, hσL_ζ, zpow_neg, zpow_ofNat]
  have hσL_β : σL β = α := by
    dsimp [α, β]
    rw [map_add, map_pow, hσL_ζ, hinv2, map_pow, hσL_ζ,
      show (ζ ^ 2) ^ 2 = ζ ^ 4 by ring, show (ζ ^ 2) ^ 3 = ζ ^ 5 * ζ by ring,
      h5, one_mul, hinv1, add_comm]
  have hσL_3 : σL (3 : L) = 3 := map_ofNat σL 3
  have hσL_1 : σL (1 : L) = 1 := map_one σL
  have hσL_α1 : σL (α + 1) = β + 1 := by rw [map_add, hσL_α, hσL_1]
  have hσL_β1 : σL (β + 1) = α + 1 := by rw [map_add, hσL_β, hσL_1]
  have hσL_αm1 : σL (α - 1) = β - 1 := by rw [map_sub, hσL_α, hσL_1]
  have hσL_βm1 : σL (β - 1) = α - 1 := by rw [map_sub, hσL_β, hσL_1]
  have hσ_xα : σ xα = xβ := Subtype.ext hσL_α
  have hσ_xβ : σ xβ = xα := Subtype.ext hσL_β
  have hσ_diff : σ (xα - xβ) = -(xα - xβ) := by rw [map_sub, hσ_xα, hσ_xβ]; ring
  refine ⟨hαβ_sum, hαβ_mul, hdiff_sq, hgrid, hmem_lam, σ, ?_, xα, xβ, rfl, rfl,
    hσ_xα, hσ_xβ, hσ_diff⟩
  intro a b
  refine ⟨⟨lam a b, hmem_lam a b⟩, rfl, ?_⟩
  change σL (lam a b) = lam (2 * a) b
  have hm : (2 * (0 : ZMod 5)) = 0 ∧ (2 * (1 : ZMod 5)) = 2 ∧ (2 * (2 : ZMod 5)) = 4 ∧
      (2 * (3 : ZMod 5)) = 1 ∧ (2 * (4 : ZMod 5)) = 3 := by decide
  rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hgrid.1, hgrid.2.1, hgrid.2.2.1,
      hgrid.2.2.2.1, hgrid.2.2.2.2.1, hgrid.2.2.2.2.2.1, hgrid.2.2.2.2.2.2.1,
      hgrid.2.2.2.2.2.2.2.1, hgrid.2.2.2.2.2.2.2.2.1, hgrid.2.2.2.2.2.2.2.2.2] <;>
    first | exact hσL_3 | exact hσL_1 | exact hσL_α1 | exact hσL_β1 |
      exact hσL_αm1 | exact hσL_βm1

end ExampleZ5Z2

/-! ### Section 13.4: The $5 \times 5$ Grid $C_5 \,\square\, C_5$ -/

section ExampleC5BoxC5

/-- Example 13.4: the $5 \times 5$ grid graph
$C_5 \,\square\, C_5 = \mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z},
\{(1, 0), (-1, 0), (0, 1), (0, -1)\})$ has rational spectral algebra isomorphic to
$\mathbb{Q}^2 \times (\mathbb{Q}[X]/(X^2 - X - 1)) \times (\mathbb{Q}[X]/(X^2 + 3X + 1))$,
of dimension $6$ and $16$ idempotents. -/
theorem example_C5_box_C5 :
    let G := ZMod 5 × ZMod 5
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 5)), ((-1 : ZMod 5), (0 : ZMod 5)),
      ((0 : ZMod 5), (1 : ZMod 5)), ((0 : ZMod 5), (-1 : ZMod 5))}
    Nonempty (spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])})) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 6 ∧
    ∀ [instF : Fintype {e : spectralAlgebra ℚ (addCayley (S : Set G)) // IsIdempotentElem e}],
      @Fintype.card _ instF = 16 := by
  intro G S
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  let A : Matrix G G ℚ := (addCayley (S : Set G)).adjMatrix ℚ
  let f : Fin 4 → ℚ[X] := ![X - C 4, X - C (-1 : ℚ), X ^ 2 - 3 * X + 1, X ^ 2 + 2 * X - 4]
  have hprod : (∏ i : Fin 4, f i) =
      (X - 4) * (X + 1) * (X ^ 2 - 3 * X + 1) * (X ^ 2 + 2 * X - 4) := by
    rw [Fin.prod_univ_four]
    dsimp [f]
    simp only [map_neg, map_one, map_ofNat, sub_neg_eq_add]
  have hS_cs : ∀ χ : AddChar G ℂ,
      charSum S χ = (χ (1, 0) + (χ (1, 0))⁻¹) + (χ (0, 1) + (χ (0, 1))⁻¹) := by
    intro χ
    rw [charSum_def]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      show ((-1 : ZMod 5), (0 : ZMod 5)) = -((1 : ZMod 5), (0 : ZMod 5)) from by decide,
      show ((0 : ZMod 5), (-1 : ZMod 5)) = -((0 : ZMod 5), (1 : ZMod 5)) from by decide,
      AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
    ring
  have hfifth : ∀ ζ : ℂ, ζ ^ 5 = 1 → (ζ + ζ⁻¹ = 2 ∨ (ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1 = 0) := by
    intro ζ hζ5
    have hζ_ne : ζ ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide)] at hζ5
      exact zero_ne_one hζ5
    have hfac : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by
      calc (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
        _ = 0 := by rw [hζ5, sub_self]
    rcases mul_eq_zero.mp hfac with h1 | hcyc
    · left
      have hζ1 : ζ = 1 := sub_eq_zero.mp h1
      rw [hζ1, inv_one]; ring
    · right
      have hid : (ζ + ζ⁻¹) ^ 2 + (ζ + ζ⁻¹) - 1 =
          (ζ⁻¹) ^ 2 * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by
        field_simp
        ring
      rw [hid, hcyc, mul_zero]
  have haev : Polynomial.aeval A (∏ i : Fin 4, f i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_sym _ fun χ ↦ ?_
    rw [hprod]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    set ζ₁ : ℂ := χ (1, 0)
    set ζ₂ : ℂ := χ (0, 1)
    have hζ₁5 : ζ₁ ^ 5 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h5 : 5 • ((1 : ZMod 5), (0 : ZMod 5)) = (0 : G) := by decide
      rw [h5, AddChar.map_zero_eq_one]
    have hζ₂5 : ζ₂ ^ 5 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h5 : 5 • ((0 : ZMod 5), (1 : ZMod 5)) = (0 : G) := by decide
      rw [h5, AddChar.map_zero_eq_one]
    set u₁ : ℂ := ζ₁ + ζ₁⁻¹
    set u₂ : ℂ := ζ₂ + ζ₂⁻¹
    rw [hS_cs χ]
    change (u₁ + u₂ - 4) * (u₁ + u₂ + 1) * ((u₁ + u₂) ^ 2 - 3 * (u₁ + u₂) + 1) *
      ((u₁ + u₂) ^ 2 + 2 * (u₁ + u₂) - 4) = 0
    rcases hfifth ζ₁ hζ₁5 with (hu₁ : u₁ = 2) | (hu₁ : u₁ ^ 2 + u₁ - 1 = 0) <;>
      rcases hfifth ζ₂ hζ₂5 with (hu₂ : u₂ = 2) | (hu₂ : u₂ ^ 2 + u₂ - 1 = 0)
    · rw [hu₁, hu₂]; ring
    · have hq : (u₁ + u₂) ^ 2 - 3 * (u₁ + u₂) + 1 = 0 := by
        rw [hu₁]; linear_combination hu₂
      rw [hq, mul_zero, zero_mul]
    · have hq : (u₁ + u₂) ^ 2 - 3 * (u₁ + u₂) + 1 = 0 := by
        rw [hu₂]; linear_combination hu₁
      rw [hq, mul_zero, zero_mul]
    · have hdiff : (u₁ - u₂) * (u₁ + u₂ + 1) = 0 := by linear_combination hu₁ - hu₂
      rcases mul_eq_zero.mp hdiff with h_eq | h_neg1
      · have hu12 : u₁ = u₂ := sub_eq_zero.mp h_eq
        have hq : (u₁ + u₂) ^ 2 + 2 * (u₁ + u₂) - 4 = 0 := by
          rw [hu12]; linear_combination 4 * hu₂
        rw [hq, mul_zero]
      · rw [h_neg1, mul_zero, zero_mul, zero_mul]
  have hmulVec : ∀ (w : G → ℚ) (x : G),
      (A *ᵥ w) x = w (x + (1, 0)) + w (x + (-1, 0)) + w (x + (0, 1)) + w (x + (0, -1)) := by
    intro w x
    rw [adjMatrix_addCayley_mulVec_apply hS_sym w x]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  let u'Z : ZMod 5 → ℤ := ![-2, 1, 0, 0, 1]
  let w'Z : ZMod 5 → ℤ := ![-2, 0, 1, 1, 0]
  let hdiagZ : ZMod 5 → ℤ := ![4, -1, -1, -1, -1]
  let kdiagZ : ZMod 5 → ℤ := fun d ↦ 2 * hdiagZ (d + 1) + 2 * hdiagZ (d + (-1))
  let u' : ZMod 5 → ℚ := fun a ↦ (u'Z a : ℚ)
  let w' : ZMod 5 → ℚ := fun a ↦ (w'Z a : ℚ)
  let hdiag : ZMod 5 → ℚ := fun a ↦ (hdiagZ a : ℚ)
  let kdiag : ZMod 5 → ℚ := fun d ↦ 2 * hdiag (d + 1) + 2 * hdiag (d + (-1))
  have hu'_step : ∀ a : ZMod 5, u' (a + 1) + u' (a + (-1)) = w' a - 2 * u' a := fun a ↦ by
    dsimp [u', w']
    exact_mod_cast (by rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;> decide :
      u'Z (a + 1) + u'Z (a + (-1)) = w'Z a - 2 * u'Z a)
  have hw'_step : ∀ a : ZMod 5, w' (a + 1) + w' (a + (-1)) = w' a - u' a := fun a ↦ by
    dsimp [u', w']
    exact_mod_cast (by rcases zmod5_cases a with rfl | rfl | rfl | rfl | rfl <;> decide :
      w'Z (a + 1) + w'Z (a + (-1)) = w'Z a - u'Z a)
  have hk_step : ∀ d : ZMod 5,
      2 * kdiag (d + 1) + 2 * kdiag (d + (-1)) + 2 * kdiag d + (-4) * hdiag d = 0 := fun d ↦ by
    dsimp [kdiag, hdiag]
    exact_mod_cast (by rcases zmod5_cases d with rfl | rfl | rfl | rfl | rfl <;> decide :
      2 * kdiagZ (d + 1) + 2 * kdiagZ (d + (-1)) + 2 * kdiagZ d + (-4) * hdiagZ d = 0)
  let v : Fin 4 → (G → ℚ) :=
    ![fun _ ↦ 1,
      fun p ↦ u' p.1 * w' p.2 - w' p.1 * u' p.2,
      fun p ↦ u' p.1,
      fun p ↦ hdiag (p.1 - p.2)]
  have hirr_q1 : Irreducible (X ^ 2 - 3 * X + 1 : ℚ[X]) := by
    convert irreducible_quad_int_odd (b := -3) (c := 1) (by decide) (by decide) using 1
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, map_neg, map_ofNat, map_one]
    ring
  have hirr : ∀ i : Fin 4, Irreducible (f i) := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · exact Polynomial.irreducible_X_sub_C 4
    · exact Polynomial.irreducible_X_sub_C (-1 : ℚ)
    · exact hirr_q1
    · exact irreducible_X2_add_2X_sub_4
  have hmon : ∀ i : Fin 4, (f i).Monic := fun i ↦ by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> dsimp [f] <;> monicity!
  have hG1 : ∀ a b : ZMod 5, ((a, b) + (1, 0) : G) = (a + 1, b) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hG2 : ∀ a b : ZMod 5, ((a, b) + (-1, 0) : G) = (a + (-1), b) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hG3 : ∀ a b : ZMod 5, ((a, b) + (0, 1) : G) = (a, b + 1) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hG4 : ∀ a b : ZMod 5, ((a, b) + (0, -1) : G) = (a, b + (-1)) :=
    fun _ _ ↦ by rw [Prod.mk_add_mk, add_zero]
  have hf_ne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij heq ↦ by
    have h3 := congrArg (fun p : ℚ[X] ↦ p.eval 3) heq
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      first | exact (hij rfl).elim | (dsimp [f] at h3; norm_num at h3)
  have hmin : minpoly ℚ A = ∏ i : Fin 4, f i := by
    refine minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec A f v hmon hirr hf_ne haev
      (fun i ↦ ?_)
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · refine ⟨fun h ↦ by have := congrFun h (0, 0); simp [v] at this,
        (aeval_X_sub_C_mulVec_eq_zero_iff A 4 (v 0)).mpr fun x ↦ by
          rw [hmulVec]; simp [v]; ring⟩
    · refine ⟨fun h ↦ by
          have h01 := congrFun h (0, 1)
          have hval : v 1 (0, 1) = 2 := by
            dsimp [v, u', w']
            exact_mod_cast (by decide : u'Z 0 * w'Z 1 - w'Z 0 * u'Z 1 = 2)
          rw [hval] at h01; norm_num at h01, ?_⟩
      rw [show f 1 = X - C (-1 : ℚ) from rfl, aeval_X_sub_C_mulVec_eq_zero_iff]
      rintro ⟨a, b⟩
      rw [hmulVec, hG1, hG2, hG3, hG4]; dsimp [v]
      have ha1 := hu'_step a; have ha2 := hw'_step a
      have hb1 := hu'_step b; have hb2 := hw'_step b
      linear_combination (w' b) * ha1 - (u' b) * ha2 + (u' a) * hb2 - (w' a) * hb1
    · refine ⟨fun h ↦ by
          have h00 := congrFun h (0, 0)
          have hval : v 2 (0, 0) = -2 := by
            dsimp [v, u']; exact_mod_cast (by decide : u'Z 0 = -2)
          rw [hval] at h00; norm_num at h00, ?_⟩
      have hf2 : f 2 = X ^ 2 + C (-3 : ℚ) * X + C 1 := by
        dsimp [f]; simp only [map_neg, map_ofNat, map_one]; ring
      rw [hf2, aeval_quad_mulVec_eq_zero_iff]
      have hAv2 : ∀ x : G, (A *ᵥ v 2) x = w' x.1 := fun ⟨a, b⟩ ↦ by
        rw [hmulVec, hG1, hG2, hG3, hG4]; dsimp [v]; linear_combination hu'_step a
      rintro ⟨a, b⟩
      rw [hmulVec (A *ᵥ v 2) (a, b), hG1, hG2, hG3, hG4, hAv2, hAv2, hAv2, hAv2, hAv2]
      dsimp [v]; linear_combination hw'_step a
    · refine ⟨fun h ↦ by
          have h00 := congrFun h (0, 0)
          have hval : v 3 (0, 0) = 4 := by
            dsimp [v, hdiag]; exact_mod_cast (by decide : hdiagZ (0 - 0) = 4)
          rw [hval] at h00; norm_num at h00, ?_⟩
      have hf3 : f 3 = X ^ 2 + C (2 : ℚ) * X + C (-4 : ℚ) := by
        dsimp [f]; simp only [map_neg, map_ofNat]; ring
      rw [hf3, aeval_quad_mulVec_eq_zero_iff]
      have hAv3 : ∀ x : G, (A *ᵥ v 3) x = kdiag (x.1 - x.2) := fun ⟨a, b⟩ ↦ by
        rw [hmulVec, hG1, hG2, hG3, hG4]; dsimp [v, kdiag]
        rw [show a + 1 - b = a - b + 1 by ring, show a + (-1) - b = a - b + (-1) by ring,
          show a - (b + 1) = a - b + (-1) by ring, show a - (b + (-1)) = a - b + 1 by ring]
        ring
      have hAAv3 : ∀ x : G, (A *ᵥ (A *ᵥ v 3)) x =
          2 * kdiag (x.1 - x.2 + 1) + 2 * kdiag (x.1 - x.2 + (-1)) := fun ⟨a, b⟩ ↦ by
        rw [hmulVec, hG1, hG2, hG3, hG4, hAv3, hAv3, hAv3, hAv3]; dsimp only
        rw [show a + 1 - b = a - b + 1 by ring, show a + (-1) - b = a - b + (-1) by ring,
          show a - (b + 1) = a - b + (-1) by ring, show a - (b + (-1)) = a - b + 1 by ring]
        ring
      intro x; rw [hAAv3 x, hAv3 x]; exact hk_step (x.1 - x.2)
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_of_monic_irred f hmon hirr hf_ne
  let eq1 : (ℚ[X] ⧸ Ideal.span {(X ^ 2 - 3 * X + 1 : ℚ[X])}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) :=
    quotientSubstAlgEquiv (X ^ 2 - 3 * X + 1) (X ^ 2 - X - 1) (2 - X) (2 - X)
      ⟨1, by simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, map_one,
        Polynomial.aeval_X]; ring⟩
      ⟨1, by simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]; ring⟩
      ⟨0, by simp only [map_sub, map_ofNat, Polynomial.aeval_X]; ring⟩
      ⟨0, by simp only [map_sub, map_ofNat, Polynomial.aeval_X]; ring⟩
  have hc2 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hc4 : (1 : ℚ[X]) = 4 * C (1 / 4 : ℚ) := by
    rw [← map_ofNat C 4, ← map_mul]; norm_num
  have hcsq : (C (1 / 2 : ℚ)) ^ 2 = C (1 / 4 : ℚ) := by rw [← map_pow]; norm_num
  have hchalf : C (1 / 2 : ℚ) = 2 * C (1 / 4 : ℚ) := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  let eq2 : (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 2 * X - 4 : ℚ[X])}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    quotientSubstAlgEquiv (X ^ 2 + 2 * X - 4) (X ^ 2 + 3 * X + 1) (2 * X + 2)
      ((X - 2) * C (1 / 2 : ℚ))
      ⟨4, by simp only [map_sub, map_add, map_pow, map_mul, map_ofNat,
        Polynomial.aeval_X]; ring⟩
      ⟨C (1 / 4 : ℚ), by
        simp only [map_add, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
        rw [mul_pow, hcsq, hchalf]
        conv_lhs => rhs; rw [hc4]
        ring⟩
      ⟨0, by
        simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X]
        calc 2 * ((X - 2) * C (1 / 2 : ℚ)) + 2 - X
            = (X - 2) * (2 * C (1 / 2 : ℚ)) + 2 - X := by ring
          _ = (X ^ 2 + 2 * X - 4) * 0 := by rw [hc2]; ring⟩
      ⟨0, by
        simp only [map_mul, map_sub, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C,
          Polynomial.algebraMap_eq]
        calc (2 * X + 2 - 2) * C (1 / 2 : ℚ) - X = X * (2 * C (1 / 2 : ℚ)) - X := by ring
          _ = (X ^ 2 + 3 * X + 1) * 0 := by rw [hc2]; ring⟩
  let e0 : (ℚ[X] ⧸ Ideal.span {f 0}) ≃ₐ[ℚ] ℚ :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ 4)
  let e1 : (ℚ[X] ⧸ Ideal.span {f 1}) ≃ₐ[ℚ] ℚ :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans (quotientSpanXSubCAlgEquiv ℚ (-1))
  let e2 : (ℚ[X] ⧸ Ideal.span {f 2}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans eq1
  let e3 : (ℚ[X] ⧸ Ideal.span {f 3}) ≃ₐ[ℚ]
      (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    (Ideal.quotientEquivAlgOfEq ℚ (by dsimp [f])).trans eq2
  let eFactors : (∀ i : Fin 4, ℚ[X] ⧸ Ideal.span {f i}) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    (fourFactorProdAlgEquiv ℚ (F := fun i ↦ ℚ[X] ⧸ Ideal.span {f i})).trans
      (prodCongrAlgEquiv e0 (prodCongrAlgEquiv e1 (prodCongrAlgEquiv e2 e3)))
  let e : spectralAlgebra ℚ (addCayley (S : Set G)) ≃ₐ[ℚ]
      ℚ × ℚ × (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) ×
        (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    (spectralAlgebraEquivQuotientMinpoly ℚ (addCayley (S : Set G))).trans
      ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin])).trans
        ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans eFactors))
  have : Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) :=
    finite_quotient_span (by monicity!)
  have : Module.Finite ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) :=
    finite_quotient_span (by monicity!)
  have hfin_q1 : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 - X - 1 : ℚ[X])}) = 2 := by
    rw [finrank_quotient_span_eq (by monicity!)]; compute_degree!
  have hfin_q2 : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 2 + 3 * X + 1 : ℚ[X])}) = 2 := by
    rw [finrank_quotient_span_eq (by monicity!)]; compute_degree!
  refine ⟨⟨e⟩, ?_, ?_⟩
  · rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, hfin_q1, hfin_q2]
  · intro instF
    have horb : (orbitPartition ℚ G S).card = 4 :=
      (card_orbitPartition_eq_of_minpoly_eq_prod ℚ hS_sym (by simp) f hirr hmin).trans
        (Fintype.card_fin 4)
    rw [card_isIdempotentElem_spectralAlgebra (instF := instF) ℚ hS_sym (by simp), horb]
    norm_num

end ExampleC5BoxC5

/-! ### Examples 14.1 & 15.2: $C_7$ over $\mathbb{F}_2$ -/

section ExampleC7OverF2

/-- Examples 14.1 & 15.2: for
$C_7 = \mathrm{Cay}(\mathbb{Z}/7\mathbb{Z}, \{1, -1\})$ over $\mathbb{F}_2$, the minimal
polynomial is $X(X^3 + X^2 + 1)$, both $X^3 + X^2 + 1$ and $X^3 + X + 1$ are irreducible over
$\mathbb{F}_2$, $X^7 - 1 = (X + 1)(X^3 + X^2 + 1)(X^3 + X + 1)$ in $\mathbb{F}_2[X]$, and
$\mathcal{A}_{\mathbb{F}_2}(C_7) \simeq_a[\mathbb{F}_2]
\mathbb{F}_2 \times \mathbb{F}_2[X]/(X^3 + X^2 + 1)$. -/
theorem example_C7_over_F2 :
    let S : Finset (ZMod 7) := {1, -1}
    let A : Matrix (ZMod 7) (ZMod 7) (ZMod 2) :=
      (addCayley (S : Set (ZMod 7))).adjMatrix (ZMod 2)
    minpoly (ZMod 2) A = X * (X ^ 3 + X ^ 2 + 1) ∧
    (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ X ^ 7 - 1 ∧
    Nonempty (spectralAlgebra (ZMod 2) (addCayley (S : Set (ZMod 7))) ≃ₐ[ZMod 2]
      ZMod 2 × ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])})) ∧
    Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∧
    Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) ∧
    (X ^ 7 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X + 1) := by
  intro S A
  have hS_sym : IsSymmetricConnectionSet (S : Set (ZMod 7)) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  have hmulVec : ∀ (w : ZMod 7 → ZMod 2) (x : ZMod 7),
      (A *ᵥ w) x = w (x + 1) + w (x + (-1)) := fun w x ↦ by
    rw [adjMatrix_addCayley_mulVec_apply hS_sym w x]
    dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hchar2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have hpow2 : ∀ (w : ZMod 7 → ZMod 2) (x : ZMod 7),
      ((A ^ 2) *ᵥ w) x = w (x + 2) + w (x + (-2)) := fun w x ↦ by
    rw [pow_two, ← Matrix.mulVec_mulVec, hmulVec, hmulVec, hmulVec,
      show x + 1 + 1 = x + 2 by ring, show x + 1 + (-1) = x by ring,
      show x + (-1) + 1 = x by ring, show x + (-1) + (-1) = x + (-2) by ring,
      add_assoc, ← add_assoc (w x), hchar2 (w x), zero_add]
  have hpow3 : ∀ (w : ZMod 7 → ZMod 2) (x : ZMod 7),
      ((A ^ 3) *ᵥ w) x = w (x + 3) + w (x + 1) + w (x + (-1)) + w (x + (-3)) := fun w x ↦ by
    rw [pow_succ' A 2, ← Matrix.mulVec_mulVec, hmulVec, hpow2, hpow2,
      show x + 1 + 2 = x + 3 by ring, show x + 1 + (-2) = x + (-1) by ring,
      show x + (-1) + 2 = x + 1 by ring, show x + (-1) + (-2) = x + (-3) by ring]
    abel_nf
  have hmulVec_cubic : ∀ (w : ZMod 7 → ZMod 2) (x : ZMod 7),
      ((A ^ 3 + A ^ 2 + 1) *ᵥ w) x = ∑ y : ZMod 7, w y := fun w x ↦ by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hpow3, hpow2]
    have huniv : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, -3, -2, -1} := by decide
    have hsum : ∑ y : ZMod 7, w y =
        w (x + 0) + w (x + 1) + w (x + 2) + w (x + 3) +
          w (x + (-3)) + w (x + (-2)) + w (x + (-1)) := by
      have hcomp : ∑ y : ZMod 7, w y = ∑ y : ZMod 7, w (x + y) :=
        (Equiv.sum_comp (Equiv.addLeft x) w).symm
      rw [hcomp, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      abel_nf
    rw [hsum, add_zero]
    abel_nf
  have hirr_c1 : Irreducible (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) :=
    irreducible_deg3_zmod2 _ (by compute_degree!)
      (fun h ↦ by simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at h; exact absurd h (by decide))
      (fun h ↦ by simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at h; exact absurd h (by decide))
  have hirr_c2 : Irreducible (X ^ 3 + X + 1 : (ZMod 2)[X]) :=
    irreducible_deg3_zmod2 _ (by compute_degree!)
      (fun h ↦ by simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at h; exact absurd h (by decide))
      (fun h ↦ by simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at h; exact absurd h (by decide))
  let f : Fin 2 → (ZMod 2)[X] := ![X - C 0, X ^ 3 + X ^ 2 + 1]
  have hprod : (∏ i : Fin 2, f i) = X * (X ^ 3 + X ^ 2 + 1) := by
    simp [Fin.prod_univ_two, f]
  have haev : Polynomial.aeval A (∏ i : Fin 2, f i) = 0 := by
    rw [hprod]
    have haev_eq : Polynomial.aeval A (X * (X ^ 3 + X ^ 2 + 1) : (ZMod 2)[X]) =
        A * (A ^ 3 + A ^ 2 + 1) := by
      simp only [map_mul, map_add, map_pow, Polynomial.aeval_X, map_one]
    rw [haev_eq]
    ext x y
    have hcol : ((A * (A ^ 3 + A ^ 2 + 1)) *ᵥ Pi.single y (1 : ZMod 2)) x = 0 := by
      rw [← Matrix.mulVec_mulVec, hmulVec]
      simp_rw [hmulVec_cubic]
      exact hchar2 _
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  let v : Fin 2 → (ZMod 7 → ZMod 2) := ![fun _ ↦ 1, Pi.single (0 : ZMod 7) 1 + Pi.single 1 1]
  have hirr : ∀ i : Fin 2, Irreducible (f i) := fun i ↦ by
    rcases fin2_cases i with rfl | rfl
    · simpa [f] using Polynomial.irreducible_X
    · exact hirr_c1
  have hmon : ∀ i : Fin 2, (f i).Monic := fun i ↦ by
    rcases fin2_cases i with rfl | rfl <;> dsimp [f] <;> monicity!
  have hf_ne : ∀ i j : Fin 2, i ≠ j → f i ≠ f j := fun i j hij heq ↦ by
    have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) heq
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      first | exact (hij rfl).elim | simp [f] at h0
  have hmin : minpoly (ZMod 2) A = X * (X ^ 3 + X ^ 2 + 1) := by
    rw [← hprod]
    refine minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec A f v hmon hirr hf_ne haev
      (fun i ↦ ?_)
    rcases fin2_cases i with rfl | rfl
    · refine ⟨fun h ↦ by have h0 := congrFun h 0; simp [v] at h0, ?_⟩
      ext x
      have hf0 : Polynomial.aeval A (f 0) = A := by simp [f]
      rw [hf0, hmulVec]
      exact hchar2 1
    · refine ⟨fun h ↦ by
          have h0 := congrFun h 0
          dsimp [v] at h0; simp only [Pi.single_apply] at h0
          exact absurd h0 (by decide), ?_⟩
      ext x
      have hf1 : Polynomial.aeval A (f 1) = A ^ 3 + A ^ 2 + 1 := by
        simp [f, map_add, map_pow, Polynomial.aeval_X, map_one]
      rw [hf1, hmulVec_cubic]
      simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
        Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
        Pi.zero_apply]
      exact hchar2 1
  have hfac7 : (X ^ 7 - 1 : (ZMod 2)[X]) = (X + 1) * (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X + 1) := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    have hm1 : (-1 : (ZMod 2)[X]) = 1 := by
      rw [← map_one C, ← map_neg, show (-1 : ZMod 2) = 1 by decide]
    have hexp : (X + 1) * (X ^ 3 + X ^ 2 + 1) * (X ^ 3 + X + 1 : (ZMod 2)[X]) =
        X ^ 7 + 2 * (X ^ 6 + X ^ 5 + 2 * X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) + 1 := by ring
    rw [hexp, h2, zero_mul, add_zero, sub_eq_add_neg, hm1]
  have hdvd : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) ∣ X ^ 7 - 1 := by
    refine ⟨(X + 1) * (X ^ 3 + X + 1), ?_⟩; rw [hfac7]; ring
  have hcop : Pairwise (Function.onFun IsCoprime f) :=
    pairwise_coprime_of_monic_irred f hmon hirr hf_ne
  let e0 : ((ZMod 2)[X] ⧸ Ideal.span {f 0}) ≃ₐ[ZMod 2] ZMod 2 :=
    (Ideal.quotientEquivAlgOfEq (ZMod 2) (by dsimp [f])).trans
      (quotientSpanXSubCAlgEquiv (ZMod 2) 0)
  let e1 : ((ZMod 2)[X] ⧸ Ideal.span {f 1}) ≃ₐ[ZMod 2]
      ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])}) :=
    Ideal.quotientEquivAlgOfEq (ZMod 2) (by dsimp [f])
  let e : spectralAlgebra (ZMod 2) (addCayley (S : Set (ZMod 7))) ≃ₐ[ZMod 2]
      ZMod 2 × ((ZMod 2)[X] ⧸ Ideal.span {(X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])}) :=
    (spectralAlgebraEquivQuotientMinpoly (ZMod 2) (addCayley (S : Set (ZMod 7)))).trans
      ((Ideal.quotientEquivAlgOfEq (ZMod 2) (by rw [hmin, ← hprod])).trans
        ((quotientSpanProdEquivPiQuotient (ZMod 2) f hcop).trans
          ((twoFactorProdAlgEquiv (ZMod 2)
            (F := fun i ↦ (ZMod 2)[X] ⧸ Ideal.span {f i})).trans
            (prodCongrAlgEquiv e0 e1))))
  exact ⟨hmin, hdvd, ⟨e⟩, hirr_c1, hirr_c2, hfac7⟩

end ExampleC7OverF2

end Papers.arxiv_2609_09222
