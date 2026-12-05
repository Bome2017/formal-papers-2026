module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Math Dicker, "Adolf Hurwitz and the
   Fundamental Theorem of Galois Theorie: The Königsberg Lectures of 1890-1891",
   arXiv:2604.16122 (v1), https://arxiv.org/abs/2604.16122v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Papers.arxiv_2604_16122.Resolvent
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Hurwitz's Galois Group `G` and Properties I, II, and III

Formalization of Adolf Hurwitz's 1 July 1909 diary construction of the Galois group `G` from
the irreducible factor `G(v)` of the specialized Hurwitz polynomial `F(v)`, together with the
auxiliary lemma and Properties I, II, and III (`artikel1.tex:241-430`, Footnote 2) of
`arXiv:2604.16122v1`, under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2604_16122.hurwitzMinPoly` and `Papers.arxiv_2604_16122.hurwitzGamma`:
  the minimal polynomial `G(v)` of `V_1` over `R` and the finite set `Γ` of permutations `σ`
  whose linear forms `V_σ` are roots of `G(v)`.
- `Papers.arxiv_2604_16122.clearEvalPoly` and
  `Papers.arxiv_2604_16122.hurwitz_auxiliary_lemma`: cleared-denominator evaluation and
  Hurwitz's auxiliary lemma propagating `φ(x) = Φ(V_1)` to `φ(x ∘ σ) = Φ(V_σ)` for `σ ∈ Γ`.
- `Papers.arxiv_2604_16122.hurwitz_property_I` and
  `Papers.arxiv_2604_16122.hurwitz_property_II`: equivalence between invariance under `Γ`
  and rationality `evalRatExpr R P Q x ∈ R`.
- `Papers.arxiv_2604_16122.hurwitz_mul_eval₂_poly`,
  `Papers.arxiv_2604_16122.hurwitz_ratFun_composition_identity`, and
  `Papers.arxiv_2604_16122.hurwitzSubgroup`: closure of `Γ` under composition and inversion,
  forming the subgroup `G ≤ Equiv.Perm (Fin n)` of order `deg G(v)`.

## Source correspondence

- `artikel1.tex:241-270` (irreducible factor `G(v)` and root set `Γ`)
- `artikel1.tex:275-286` (statements of Properties I, II, and III)
- `artikel1.tex:306-324` (Auxiliary Lemma)
- `artikel1.tex:328-356` and Footnote 2 (proofs of Properties I and II)
- `artikel1.tex:358-430` (proof of Property III: group law on `G`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2604_16122

public section

open scoped BigOperators

section IrreducibleFactorAndRootSet

/-- The minimal polynomial `G(v) ∈ R[X]` of the primitive linear form `V_1 = ∑ k, a_k x_k`
over the subfield `R : Subfield L` (`artikel1.tex:241-252`). -/
noncomputable def hurwitzMinPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) : Polynomial ↥R :=
  minpoly ↥R (hurwitzLinearForm x a 1)

theorem hurwitzMinPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    hurwitzMinPoly x R a = minpoly ↥R (hurwitzLinearForm x a 1) := by rfl

/-- When the elementary symmetric functions of `x` lie in `R`, `V_1` is integral over `R`. -/
theorem hurwitzMinPoly_isIntegral {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    IsIntegral ↥R (hurwitzLinearForm x a 1) := by
  refine ⟨hurwitzSpecPoly x R hx_symm a, hurwitzSpecPoly_monic x R hx_symm a, ?_⟩
  change (hurwitzSpecPoly x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a 1) = 0
  exact hurwitzSpecPoly_eval₂_eq_zero x R hx_symm a 1

/-- The polynomial `G(v)` is irreducible over `R`. -/
theorem hurwitzMinPoly_irreducible {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    Irreducible (hurwitzMinPoly x R a) := by
  rw [hurwitzMinPoly_def]
  exact minpoly.irreducible (hurwitzMinPoly_isIntegral x R hx_symm a)

/-- The polynomial `G(v)` is monic. -/
theorem hurwitzMinPoly_monic {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    (hurwitzMinPoly x R a).Monic := by
  rw [hurwitzMinPoly_def]
  exact minpoly.monic (hurwitzMinPoly_isIntegral x R hx_symm a)

theorem hurwitzMinPoly_ne_zero {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    hurwitzMinPoly x R a ≠ 0 :=
  (hurwitzMinPoly_monic x R hx_symm a).ne_zero

/-- `V_1` is a root of `hurwitzMinPoly x R a`. -/
theorem hurwitzMinPoly_eval₂_one {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a 1) = 0 := by
  rw [hurwitzMinPoly_def]
  exact minpoly.aeval ↥R (hurwitzLinearForm x a 1)

/-- `G(v)` divides the specialized Hurwitz polynomial `F(v)` over `R`. -/
theorem hurwitzMinPoly_dvd_hurwitzSpecPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    hurwitzMinPoly x R a ∣ hurwitzSpecPoly x R hx_symm a := by
  rw [hurwitzMinPoly_def]
  refine minpoly.dvd ↥R (hurwitzLinearForm x a 1) ?_
  change (hurwitzSpecPoly x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a 1) = 0
  exact hurwitzSpecPoly_eval₂_eq_zero x R hx_symm a 1

theorem hurwitzMinPoly_natDegree_pos {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) :
    0 < (hurwitzMinPoly x R a).natDegree := by
  rw [hurwitzMinPoly_def]
  exact minpoly.natDegree_pos (hurwitzMinPoly_isIntegral x R hx_symm a)

/-- The finite set `Γ` of permutations `σ` such that `V_σ` is a root of `G(v)`
(`artikel1.tex:254-269`). -/
noncomputable def hurwitzGamma {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    Finset (Equiv.Perm (Fin n)) :=
  let _ := Classical.decPred
    (fun σ : Equiv.Perm (Fin n) ↦
      (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0)
  Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
    (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0)

theorem hurwitzGamma_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    hurwitzGamma x R a =
      let _ := Classical.decPred
        (fun σ : Equiv.Perm (Fin n) ↦
          (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0)
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0) := by
  rfl

@[simp]
theorem mem_hurwitzGamma_iff {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    σ ∈ hurwitzGamma x R a ↔
      (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0 := by
  rw [hurwitzGamma_def]
  simp

theorem one_mem_hurwitzGamma {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    (1 : Equiv.Perm (Fin n)) ∈ hurwitzGamma x R a :=
  (mem_hurwitzGamma_iff x R a 1).mpr (hurwitzMinPoly_eval₂_one x R a)

theorem hurwitzGamma_nonempty {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L) (a : Fin n → ℤ) :
    (hurwitzGamma x R a).Nonempty :=
  ⟨1, one_mem_hurwitzGamma x R a⟩

private lemma roots_prod_perm_X_sub_C {n : ℕ} {L : Type*} [Field L]
    (s : Finset (Equiv.Perm (Fin n))) (v : Equiv.Perm (Fin n) → L) :
    (∏ σ ∈ s, (Polynomial.X - Polynomial.C (v σ))).roots = s.val.map v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert σ s hσ ih =>
    have hprod_ne : (∏ τ ∈ s, (Polynomial.X - Polynomial.C (v τ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Finset.prod_insert hσ,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hprod_ne),
      Polynomial.roots_X_sub_C, ih]
    simp [Finset.insert_val_of_notMem hσ]

/-- When all `n!` values `V_σ` are pairwise distinct, `G(v)` splits completely over `L` as
`∏ σ ∈ Γ, (v - V_σ)`. -/
theorem hurwitzMinPoly_map_eq_prod {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    (hurwitzMinPoly x R a).map R.subtype =
      ∏ σ ∈ hurwitzGamma x R a, (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ)) := by
  classical
  let g : Polynomial L := (hurwitzMinPoly x R a).map R.subtype
  let f : Polynomial L :=
    ∏ σ : Equiv.Perm (Fin n), (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ))
  have hg_monic : g.Monic := (hurwitzMinPoly_monic x R hx_symm a).map R.subtype
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hf_monic : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hf_ne : f ≠ 0 := hf_monic.ne_zero
  have hg_dvd : g ∣ f := by
    change (hurwitzMinPoly x R a).map R.subtype ∣
      ∏ σ : Equiv.Perm (Fin n), (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ))
    rw [← hurwitzSpecPoly_map_eq x R hx_symm a]
    exact Polynomial.map_dvd R.subtype (hurwitzMinPoly_dvd_hurwitzSpecPoly x R hx_symm a)
  have hf_splits : f.Splits :=
    Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have hg_splits : g.Splits := hf_splits.of_dvd hf_ne hg_dvd
  have hf_roots : f.roots = Finset.univ.val.map (fun σ ↦ hurwitzLinearForm x a σ) :=
    roots_prod_perm_X_sub_C Finset.univ (fun σ ↦ hurwitzLinearForm x a σ)
  have hf_nodup : f.roots.Nodup := by
    rw [hf_roots]
    exact Finset.univ.nodup.map ha_inj
  have hle : g.roots ≤ f.roots := Polynomial.roots.le_of_dvd hf_ne hg_dvd
  have hg_nodup : g.roots.Nodup := Multiset.nodup_of_le hle hf_nodup
  have hgamma_nodup : ((hurwitzGamma x R a).val.map (fun σ ↦ hurwitzLinearForm x a σ)).Nodup :=
    (hurwitzGamma x R a).nodup.map ha_inj
  have hroots_eq :
      g.roots = (hurwitzGamma x R a).val.map (fun σ ↦ hurwitzLinearForm x a σ) := by
    refine (Multiset.Nodup.ext hg_nodup hgamma_nodup).mpr fun r ↦ ?_
    rw [Polynomial.mem_roots hg_ne, Polynomial.IsRoot, Polynomial.eval_map,
      Multiset.mem_map]
    constructor
    · intro hr
      have hr_g : r ∈ g.roots := (Polynomial.mem_roots hg_ne).mpr (by
        simpa [g, Polynomial.IsRoot, Polynomial.eval_map] using hr)
      have hr_f : r ∈ f.roots := Multiset.mem_of_le hle hr_g
      rw [hf_roots, Multiset.mem_map] at hr_f
      obtain ⟨σ, -, rfl⟩ := hr_f
      exact ⟨σ, (mem_hurwitzGamma_iff x R a σ).mpr hr, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact (mem_hurwitzGamma_iff x R a σ).mp hσ
  calc
    (hurwitzMinPoly x R a).map R.subtype = (g.roots.map (Polynomial.X - Polynomial.C ·)).prod :=
      hg_splits.eq_prod_roots_of_monic hg_monic
    _ = (((hurwitzGamma x R a).val.map (fun σ ↦ hurwitzLinearForm x a σ)).map
          (Polynomial.X - Polynomial.C ·)).prod := by rw [hroots_eq]
    _ = ((hurwitzGamma x R a).val.map
          (fun σ ↦ Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ))).prod := by
        rw [Multiset.map_map]
        rfl
    _ = ∏ σ ∈ hurwitzGamma x R a, (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ)) :=
        rfl

/-- The cardinality of `Γ` equals `deg G(v)`. -/
theorem hurwitzGamma_card_eq_natDegree {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    (hurwitzGamma x R a).card = (hurwitzMinPoly x R a).natDegree := by
  have hdeg : ((hurwitzMinPoly x R a).map R.subtype).natDegree =
      (hurwitzMinPoly x R a).natDegree :=
    Polynomial.natDegree_map_eq_of_injective R.subtype_injective _
  rw [← hdeg, hurwitzMinPoly_map_eq_prod x R hx_symm a ha_inj,
    Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _),
    Finset.sum_congr rfl (fun σ _ ↦ Polynomial.natDegree_X_sub_C _)]
  simp

/-- Every conjugate `V_σ` (`σ ∈ Γ`) has the same minimal polynomial `G(v)` over `R`. -/
theorem hurwitzMinPoly_eq_minpoly_of_mem_hurwitzGamma {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ hurwitzGamma x R a) :
    minpoly ↥R (hurwitzLinearForm x a σ) = hurwitzMinPoly x R a := by
  refine (minpoly.eq_of_irreducible_of_monic
    (hurwitzMinPoly_irreducible x R hx_symm a) ?_
    (hurwitzMinPoly_monic x R hx_symm a)).symm
  change (hurwitzMinPoly x R a).eval₂ R.subtype (hurwitzLinearForm x a σ) = 0
  exact (mem_hurwitzGamma_iff x R a σ).mp hσ

end IrreducibleFactorAndRootSet

section ClearedDenominatorAndAuxiliaryLemma

/-- Univariate polynomial in `↥R[X]` obtained by substituting the rational functions
`R_k = hurwitzRatNumer k / hurwitzRatDenom` into `M : MvPolynomial (Fin n) ↥R` and clearing
denominators up to degree `d`. -/
noncomputable def clearEvalPoly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (d : ℕ) (M : MvPolynomial (Fin n) ↥R) : Polynomial ↥R :=
  ∑ m ∈ M.support,
    Polynomial.C (M.coeff m) *
      (hurwitzRatDenom x R hx_symm a) ^ (d - ∑ k : Fin n, m k) *
      ∏ k : Fin n, (hurwitzRatNumer x R hx_symm a k) ^ (m k)

theorem clearEvalPoly_def {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (d : ℕ) (M : MvPolynomial (Fin n) ↥R) :
    clearEvalPoly x R hx_symm a d M =
      ∑ m ∈ M.support,
        Polynomial.C (M.coeff m) *
          (hurwitzRatDenom x R hx_symm a) ^ (d - ∑ k : Fin n, m k) *
          ∏ k : Fin n, (hurwitzRatNumer x R hx_symm a k) ^ (m k) := by
  rfl

private lemma eval_intCast_comp_map_eq {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (a : Fin n → ℤ) :
    R.subtype.comp (MvPolynomial.eval (fun k ↦ (a k : ↥R))) =
      (MvPolynomial.eval (fun k ↦ (a k : L))).comp (MvPolynomial.map R.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro k
    simp

private lemma hurwitzRatNumer_eval₂_eq_mul_denom {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    (hurwitzRatNumer x R hx_symm a k).eval₂ R.subtype (hurwitzLinearForm x a σ) =
      (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) *
        x (σ k) := by
  let evA : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i ↦ (a i : L))
  let Lσ : MvPolynomial (Fin n) L :=
    ∑ i : Fin n, MvPolynomial.C (x (σ i)) * MvPolynomial.X i
  have hev_Lσ : evA Lσ = hurwitzLinearForm x a σ := by
    simp only [evA, Lσ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hurwitzLinearForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hterm1 :
      evA ((hurwitzUnivPoly x).derivative.eval Lσ) =
        (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) := by
    rw [← hurwitzUnivPolySubfield_map_eq x R hx_symm, Polynomial.derivative_map,
      Polynomial.eval_map, Polynomial.hom_eval₂, ← eval_intCast_comp_map_eq R a, hev_Lσ,
      ← Polynomial.eval₂_map, ← Polynomial.derivative_map, ← hurwitzSpecPoly_def,
      ← hurwitzRatDenom_def]
  have hev_x : evA (MvPolynomial.C (x (σ k))) = x (σ k) := by
    simp [evA]
  have hsum : evA (∑ j ∈ Finset.range (Nat.factorial n),
      MvPolynomial.pderiv k ((hurwitzUnivPoly x).coeff j) * Lσ ^ j) =
      -(hurwitzRatNumer x R hx_symm a k).eval₂ R.subtype (hurwitzLinearForm x a σ) := by
    rw [hurwitzRatNumer_def, Polynomial.eval₂_neg, neg_neg, ← Polynomial.coe_eval₂RingHom,
      map_sum]
    simp only [Polynomial.coe_eval₂RingHom, map_sum, map_mul, map_pow, hev_Lσ,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [← hurwitzUnivPolySubfield_map_eq x R hx_symm, Polynomial.coeff_map,
      MvPolynomial.pderiv_map]
    exact (congrArg (fun f ↦ f (MvPolynomial.pderiv k
      ((hurwitzUnivPolySubfield x R hx_symm).coeff j)))
      (eval_intCast_comp_map_eq R a)).symm
  have hid := congrArg evA (hurwitzUnivPoly_pderiv_identity x σ k)
  rw [map_zero, map_add, map_mul, hterm1, hev_x, hsum, ← sub_eq_add_neg, sub_eq_zero] at hid
  exact hid.symm

/-- Cleared-denominator evaluation identity: when `M.totalDegree ≤ d`,
`clearEvalPoly d M` evaluated at `V_σ` equals `F'(V_σ)^d * M(x ∘ σ)`. -/
theorem clearEvalPoly_eval₂ {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ) {d : ℕ} {M : MvPolynomial (Fin n) ↥R}
    (hd : M.totalDegree ≤ d) (σ : Equiv.Perm (Fin n)) :
    (clearEvalPoly x R hx_symm a d M).eval₂ R.subtype (hurwitzLinearForm x a σ) =
      ((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ)) ^ d *
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype M) := by
  let D : L := (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ)
  let ev : Polynomial ↥R →+* L := Polynomial.eval₂RingHom R.subtype (hurwitzLinearForm x a σ)
  have hev_M : MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype M) =
      ∑ m ∈ M.support, R.subtype (M.coeff m) * ∏ k : Fin n, x (σ k) ^ m k := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    exact Finset.prod_subset (Finset.subset_univ m.support) fun k _ hk ↦ by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero]
  rw [clearEvalPoly_def, ← Polynomial.coe_eval₂RingHom, map_sum, hev_M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : ∑ k : Fin n, m k ≤ d := by
    have hsum : (∑ k : Fin n, m k) = m.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [hsum]
    exact (MvPolynomial.le_totalDegree hm).trans hd
  have hterm_numer :
      ev (∏ k : Fin n, hurwitzRatNumer x R hx_symm a k ^ m k) =
        D ^ (∑ k : Fin n, m k) * ∏ k : Fin n, x (σ k) ^ m k := by
    rw [map_prod]
    calc
      ∏ k : Fin n, ev (hurwitzRatNumer x R hx_symm a k ^ m k)
        = ∏ k : Fin n, (D * x (σ k)) ^ m k := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [map_pow]
          congr 1
          exact hurwitzRatNumer_eval₂_eq_mul_denom x R hx_symm a σ k
      _ = ∏ k : Fin n, (D ^ m k * x (σ k) ^ m k) := by
          refine Finset.prod_congr rfl fun k _ ↦ mul_pow _ _ _
      _ = (∏ k : Fin n, D ^ m k) * ∏ k : Fin n, x (σ k) ^ m k := Finset.prod_mul_distrib
      _ = D ^ (∑ k : Fin n, m k) * ∏ k : Fin n, x (σ k) ^ m k := by
          rw [Finset.prod_pow_eq_pow_sum]
  calc
    ev (Polynomial.C (M.coeff m) * hurwitzRatDenom x R hx_symm a ^ (d - ∑ k : Fin n, m k) *
        ∏ k : Fin n, hurwitzRatNumer x R hx_symm a k ^ m k)
      = R.subtype (M.coeff m) * D ^ (d - ∑ k : Fin n, m k) *
          (D ^ (∑ k : Fin n, m k) * ∏ k : Fin n, x (σ k) ^ m k) := by
        simp only [map_mul, map_pow]
        rw [← hterm_numer]
        simp [ev, D]
    _ = R.subtype (M.coeff m) * (D ^ (d - ∑ k : Fin n, m k) * D ^ (∑ k : Fin n, m k)) *
          ∏ k : Fin n, x (σ k) ^ m k := by ring
    _ = R.subtype (M.coeff m) * D ^ d * ∏ k : Fin n, x (σ k) ^ m k := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
    _ = D ^ d * (R.subtype (M.coeff m) * ∏ k : Fin n, x (σ k) ^ m k) := by ring

private lemma mvPolynomial_eval_mem_adjoin_range {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (M : MvPolynomial (Fin n) ↥R) (x : Fin n → L) :
    MvPolynomial.eval x (MvPolynomial.map R.subtype M) ∈
      IntermediateField.adjoin ↥R (Set.range x) := by
  induction M using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.map_C, MvPolynomial.eval_C]
    exact IntermediateField.algebraMap_mem _ r
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p k hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin ↥R (Set.range x) ⟨k, rfl⟩)

/-- Every `R`-rational expression `evalRatExpr R P Q x` belongs to `R(x_0, ..., x_{n-1})`. -/
theorem evalRatExpr_mem_adjoin_range {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (P Q : MvPolynomial (Fin n) ↥R) (x : Fin n → L) :
    evalRatExpr R P Q x ∈ IntermediateField.adjoin ↥R (Set.range x) := by
  rw [evalRatExpr_def]
  exact div_mem (mvPolynomial_eval_mem_adjoin_range R P x)
    (mvPolynomial_eval_mem_adjoin_range R Q x)

/-- Hurwitz's Auxiliary Lemma (`artikel1.tex:306-324`): if `Q(x) ≠ 0` and
`Φ(V_1) = P(x) / Q(x)` for `Φ ∈ R[X]`, then for every `σ ∈ Γ`, `Q(x ∘ σ) ≠ 0` and
`P(x ∘ σ) / Q(x ∘ σ) = Φ(V_σ)`. -/
theorem hurwitz_auxiliary_lemma {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {P Q : MvPolynomial (Fin n) ↥R}
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0)
    {Φ : Polynomial ↥R}
    (hΦ : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = evalRatExpr R P Q x)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ hurwitzGamma x R a) :
    MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 ∧
      evalRatExpr R P Q (x ∘ σ) = Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) := by
  have hQσ_ne : MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 := by
    intro hQσ0
    let ΨQ : Polynomial ↥R := clearEvalPoly x R hx_symm a Q.totalDegree Q
    have hΨQσ : ΨQ.eval₂ R.subtype (hurwitzLinearForm x a σ) = 0 := by
      rw [clearEvalPoly_eval₂ x R hx_symm a le_rfl σ, hQσ0, mul_zero]
    have hdvdQ : minpoly ↥R (hurwitzLinearForm x a σ) ∣ ΨQ :=
      minpoly.dvd ↥R (hurwitzLinearForm x a σ) hΨQσ
    rw [hurwitzMinPoly_eq_minpoly_of_mem_hurwitzGamma x R hx_symm a hσ] at hdvdQ
    have hΨQ1 : ΨQ.eval₂ R.subtype (hurwitzLinearForm x a 1) = 0 :=
      Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero R.subtype (hurwitzLinearForm x a 1)
        hdvdQ (hurwitzMinPoly_eval₂_one x R a)
    rw [clearEvalPoly_eval₂ x R hx_symm a le_rfl 1] at hΨQ1
    have hD1 : (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype
        (hurwitzLinearForm x a 1) ≠ 0 :=
      hurwitzRatDenom_eval_ne_zero x R hx_symm a ha_inj 1
    have hD1_pow : ((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype
        (hurwitzLinearForm x a 1)) ^ Q.totalDegree ≠ 0 := pow_ne_zero _ hD1
    have hQ1 :
        MvPolynomial.eval (x ∘ (1 : Equiv.Perm (Fin n))) (MvPolynomial.map R.subtype Q) = 0 :=
      (mul_eq_zero.mp hΨQ1).resolve_left hD1_pow
    exact hQ (by simpa using hQ1)
  refine ⟨hQσ_ne, ?_⟩
  let d : ℕ := max P.totalDegree Q.totalDegree
  let Ψ : Polynomial ↥R :=
    clearEvalPoly x R hx_symm a d P - Φ * clearEvalPoly x R hx_symm a d Q
  have hΨ1 : Ψ.eval₂ R.subtype (hurwitzLinearForm x a 1) = 0 := by
    simp only [Ψ, Polynomial.eval₂_sub, Polynomial.eval₂_mul]
    rw [clearEvalPoly_eval₂ x R hx_symm a (le_max_left _ _) 1,
      clearEvalPoly_eval₂ x R hx_symm a (le_max_right _ _) 1]
    have hP_eq : MvPolynomial.eval x (MvPolynomial.map R.subtype P) =
        Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) *
          MvPolynomial.eval x (MvPolynomial.map R.subtype Q) := by
      rw [hΦ, evalRatExpr_def, div_mul_cancel₀ _ hQ]
    have hx1 : x ∘ (1 : Equiv.Perm (Fin n)) = x := by rfl
    rw [hx1, hP_eq]
    ring
  have hdvd : hurwitzMinPoly x R a ∣ Ψ := minpoly.dvd ↥R (hurwitzLinearForm x a 1) hΨ1
  have hΨσ : Ψ.eval₂ R.subtype (hurwitzLinearForm x a σ) = 0 :=
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero R.subtype (hurwitzLinearForm x a σ)
      hdvd ((mem_hurwitzGamma_iff x R a σ).mp hσ)
  simp only [Ψ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, sub_eq_zero] at hΨσ
  rw [clearEvalPoly_eval₂ x R hx_symm a (le_max_left _ _) σ,
    clearEvalPoly_eval₂ x R hx_symm a (le_max_right _ _) σ] at hΨσ
  have hDσ : (hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ) ≠ 0 :=
    hurwitzRatDenom_eval_ne_zero x R hx_symm a ha_inj σ
  have hDσ_pow : ((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype
      (hurwitzLinearForm x a σ)) ^ d ≠ 0 := pow_ne_zero _ hDσ
  have hPσ_eq : MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype P) =
      Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) *
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) := by
    apply mul_left_cancel₀ hDσ_pow
    calc
      ((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ)) ^ d *
          MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype P)
        = Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) *
            (((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype
              (hurwitzLinearForm x a σ)) ^ d *
              MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q)) := hΨσ
      _ = ((hurwitzRatDenom x R hx_symm a).eval₂ R.subtype (hurwitzLinearForm x a σ)) ^ d *
            (Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) *
              MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q)) := by ring
  rw [evalRatExpr_def, div_eq_iff hQσ_ne]
  exact hPσ_eq

/-- Existence of a polynomial `Φ ∈ R[X]` satisfying the Auxiliary Lemma for any rational
expression `(P, Q)` with `Q(x) ≠ 0` (`artikel1.tex:306-324` and Footnote 1). -/
theorem exists_poly_auxiliary_lemma {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (P Q : MvPolynomial (Fin n) ↥R)
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0) :
    ∃ Φ : Polynomial ↥R,
      Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = evalRatExpr R P Q x ∧
      ∀ σ ∈ hurwitzGamma x R a,
        MvPolynomial.eval (x ∘ σ) (MvPolynomial.map R.subtype Q) ≠ 0 ∧
          evalRatExpr R P Q (x ∘ σ) = Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) := by
  obtain ⟨Φ, hΦ⟩ := exists_poly_eval₂_eq_of_mem_adjoin_range x R hx_symm a ha_inj
    (evalRatExpr_mem_adjoin_range R P Q x)
  exact ⟨Φ, hΦ, fun _ hσ ↦ hurwitz_auxiliary_lemma x R hx_symm a ha_inj hQ hΦ hσ⟩

end ClearedDenominatorAndAuxiliaryLemma

section PropertiesOneAndTwo

/-- Symmetric-sum lemma (`artikel1.tex:336-345`, Footnote 2): for any `Φ ∈ R[X]`, the sum
`∑ σ ∈ Γ, Φ(V_σ)` lies in `R`. -/
theorem sum_eval₂_hurwitzGamma_mem {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (Φ : Polynomial ↥R) :
    (∑ σ ∈ hurwitzGamma x R a, Φ.eval₂ R.subtype (hurwitzLinearForm x a σ)) ∈ R := by
  have hg_monic : (hurwitzMinPoly x R a).Monic := hurwitzMinPoly_monic x R hx_symm a
  have hg_map : (hurwitzMinPoly x R a).map R.subtype =
      ∏ σ ∈ hurwitzGamma x R a, (Polynomial.X - Polynomial.C (hurwitzLinearForm x a σ)) :=
    hurwitzMinPoly_map_eq_prod x R hx_symm a ha_inj
  have hg_split : ((hurwitzMinPoly x R a).map (algebraMap ↥R L)).Splits := by
    change ((hurwitzMinPoly x R a).map R.subtype).Splits
    rw [hg_map]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  have haroots : (hurwitzMinPoly x R a).aroots L =
      (hurwitzGamma x R a).val.map (hurwitzLinearForm x a) := by
    change ((hurwitzMinPoly x R a).map R.subtype).roots = _
    rw [hg_map, roots_prod_perm_X_sub_C]
  have hmem_range :=
    Polynomial.leadingCoeff_pow_natDegree_smul_sum_map_aroots_aeval_mem_range_algebraMap
      (hurwitzMinPoly x R a) Φ hg_split
  rw [hg_monic.leadingCoeff, one_pow, one_smul, haroots, Multiset.map_map] at hmem_range
  have hsum_eq :
      ((hurwitzGamma x R a).val.map (fun σ ↦ Φ.aeval (hurwitzLinearForm x a σ))).sum =
        ∑ σ ∈ hurwitzGamma x R a, Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) := by
    rfl
  rw [Function.comp_def, hsum_eq] at hmem_range
  obtain ⟨r, hr⟩ := hmem_range
  change R.subtype r = _ at hr
  rw [← hr]
  exact r.2

/-- Explicit average formula (`artikel1.tex:336-339`): when `(P, Q)` admits every substitution in
`Γ` and `Φ(V_1) = P(x)/Q(x)`, `P(x)/Q(x) = |Γ|⁻¹ * ∑ σ ∈ Γ, Φ(V_σ)`. -/
theorem hurwitz_evalRatExpr_eq_avg {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {P Q : MvPolynomial (Fin n) ↥R}
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0)
    (hinv : ∀ σ ∈ hurwitzGamma x R a, AdmitsSubst R x P Q σ)
    {Φ : Polynomial ↥R}
    (hΦ : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = evalRatExpr R P Q x) :
    evalRatExpr R P Q x =
      ((hurwitzGamma x R a).card : L)⁻¹ *
        ∑ σ ∈ hurwitzGamma x R a, Φ.eval₂ R.subtype (hurwitzLinearForm x a σ) := by
  have hsum :
      (∑ σ ∈ hurwitzGamma x R a, Φ.eval₂ R.subtype (hurwitzLinearForm x a σ)) =
        ((hurwitzGamma x R a).card : L) * evalRatExpr R P Q x := by
    have hcongr :
        (∑ σ ∈ hurwitzGamma x R a, Φ.eval₂ R.subtype (hurwitzLinearForm x a σ)) =
          ∑ _σ ∈ hurwitzGamma x R a, evalRatExpr R P Q x := by
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have haux := (hurwitz_auxiliary_lemma x R hx_symm a ha_inj hQ hΦ hσ).2
      have hadm := ((admitsSubst_iff R x P Q σ).mp (hinv σ hσ)).2.2
      exact haux.symm.trans hadm
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard_ne : ((hurwitzGamma x R a).card : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hurwitzGamma_nonempty x R a).card_pos.ne'
  rw [hsum, inv_mul_cancel_left₀ hcard_ne]

/-- Hurwitz's Property I (`artikel1.tex:275-278, 328-346`, Footnote 2): in characteristic zero,
if a rational function `P / Q` (`Q(x) ≠ 0`) admits every substitution in `Γ`, then its value
`evalRatExpr R P Q x` belongs to `R`. -/
theorem hurwitz_property_I {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (P Q : MvPolynomial (Fin n) ↥R)
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0)
    (hinv : ∀ σ ∈ hurwitzGamma x R a, AdmitsSubst R x P Q σ) :
    evalRatExpr R P Q x ∈ R := by
  obtain ⟨Φ, hΦ, _⟩ := exists_poly_auxiliary_lemma x R hx_symm a ha_inj P Q hQ
  rw [hurwitz_evalRatExpr_eq_avg x R hx_symm a ha_inj hQ hinv hΦ]
  have hinv_mem : ((hurwitzGamma x R a).card : L)⁻¹ ∈ R :=
    R.inv_mem (natCast_mem R (hurwitzGamma x R a).card)
  exact R.mul_mem hinv_mem (sum_eval₂_hurwitzGamma_mem x R hx_symm a ha_inj Φ)

/-- Hurwitz's Property II (`artikel1.tex:280-283, 349-356`): if `evalRatExpr R P Q x ∈ R` with
`Q(x) ≠ 0`, then `(P, Q)` admits every substitution `σ ∈ Γ`. -/
theorem hurwitz_property_II {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (P Q : MvPolynomial (Fin n) ↥R)
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0)
    (hmem : evalRatExpr R P Q x ∈ R) :
    ∀ σ ∈ hurwitzGamma x R a, AdmitsSubst R x P Q σ := by
  intro σ hσ
  let Φ : Polynomial ↥R := Polynomial.C ⟨evalRatExpr R P Q x, hmem⟩
  have hΦ : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = evalRatExpr R P Q x := by
    simp [Φ]
  have haux := hurwitz_auxiliary_lemma x R hx_symm a ha_inj hQ hΦ hσ
  refine (admitsSubst_iff R x P Q σ).mpr ⟨hQ, haux.1, ?_⟩
  simpa [Φ] using haux.2

end PropertiesOneAndTwo

section PropertyThree

private lemma hurwitzLinearForm_mem_adjoin_range {n : ℕ} {L : Type*} [Field L]
    (R : Subfield L) (x : Fin n → L) (a : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    hurwitzLinearForm x a σ ∈ IntermediateField.adjoin ↥R (Set.range x) := by
  rw [hurwitzLinearForm_apply]
  refine sum_mem fun k _ ↦ mul_mem ?_
    (IntermediateField.subset_adjoin ↥R (Set.range x) ⟨σ k, rfl⟩)
  rw [← map_intCast (algebraMap ↥R L)]
  exact IntermediateField.algebraMap_mem _ _

/-- Polynomial action under multiplication (`artikel1.tex:374-403`): if `σ_i, σ_k ∈ Γ` and
`Φ ∈ R[X]` satisfies `Φ(V_1) = V_{σ_i}`, then `V_{σ_k * σ_i} = Φ(V_{σ_k})` and
`σ_k * σ_i ∈ Γ`. -/
theorem hurwitz_mul_eval₂_poly {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {σ_i σ_k : Equiv.Perm (Fin n)}
    (hσi : σ_i ∈ hurwitzGamma x R a) (hσk : σ_k ∈ hurwitzGamma x R a)
    {Φ : Polynomial ↥R}
    (hΦ : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = hurwitzLinearForm x a σ_i) :
    hurwitzLinearForm x a (σ_k * σ_i) = Φ.eval₂ R.subtype (hurwitzLinearForm x a σ_k) ∧
      σ_k * σ_i ∈ hurwitzGamma x R a := by
  let Pi : MvPolynomial (Fin n) ↥R :=
    ∑ r : Fin n, MvPolynomial.C (a r : ↥R) * MvPolynomial.X (σ_i r)
  have hPi_one : MvPolynomial.eval x (MvPolynomial.map R.subtype Pi) =
      hurwitzLinearForm x a σ_i := by
    simp [Pi, hurwitzLinearForm_apply]
  have hPi_σk : MvPolynomial.eval (x ∘ σ_k) (MvPolynomial.map R.subtype Pi) =
      hurwitzLinearForm x a (σ_k * σ_i) := by
    simp [Pi, hurwitzLinearForm_apply, Equiv.Perm.mul_apply]
  have hQ :
      MvPolynomial.eval x (MvPolynomial.map R.subtype (1 : MvPolynomial (Fin n) ↥R)) ≠ 0 := by
    simp
  have hΦ' : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = evalRatExpr R Pi 1 x := by
    rw [evalRatExpr_one, hPi_one, hΦ]
  have hmul : hurwitzLinearForm x a (σ_k * σ_i) =
      Φ.eval₂ R.subtype (hurwitzLinearForm x a σ_k) := by
    have haux := (hurwitz_auxiliary_lemma x R hx_symm a ha_inj hQ hΦ' hσk).2
    simpa [evalRatExpr_one, hPi_σk] using haux
  refine ⟨hmul, ?_⟩
  let C : Polynomial ↥R := (hurwitzMinPoly x R a).comp Φ
  have hC_one : C.eval₂ R.subtype (hurwitzLinearForm x a 1) = 0 := by
    simp only [C, Polynomial.eval₂_comp, hΦ]
    exact (mem_hurwitzGamma_iff x R a σ_i).mp hσi
  have hdvd : hurwitzMinPoly x R a ∣ C :=
    minpoly.dvd ↥R (hurwitzLinearForm x a 1) hC_one
  have hC_σk : C.eval₂ R.subtype (hurwitzLinearForm x a σ_k) = 0 :=
    Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero R.subtype (hurwitzLinearForm x a σ_k)
      hdvd ((mem_hurwitzGamma_iff x R a σ_k).mp hσk)
  rw [mem_hurwitzGamma_iff, hmul]
  simpa [C, Polynomial.eval₂_comp] using hC_σk

private theorem hurwitzGamma_mul_mem {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {σ_k σ_i : Equiv.Perm (Fin n)}
    (hσk : σ_k ∈ hurwitzGamma x R a) (hσi : σ_i ∈ hurwitzGamma x R a) :
    σ_k * σ_i ∈ hurwitzGamma x R a := by
  obtain ⟨Φ, hΦ⟩ := exists_poly_eval₂_eq_of_mem_adjoin_range x R hx_symm a ha_inj
    (hurwitzLinearForm_mem_adjoin_range R x a σ_i)
  exact (hurwitz_mul_eval₂_poly x R hx_symm a ha_inj hσi hσk hΦ).2

/-- Evaluation identity under polynomial substitution (`artikel1.tex:375-408`): if `σ_i, σ_k ∈ Γ`
and `Φ ∈ R[X]` satisfies `Φ(V_1) = V_{σ_i}`, then `R_r(V_{σ_k}) = R_{σ_i⁻¹ r}(Φ(V_{σ_k}))`. -/
theorem hurwitz_ratFun_eval_poly_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {σ_i σ_k : Equiv.Perm (Fin n)}
    (hσi : σ_i ∈ hurwitzGamma x R a) (hσk : σ_k ∈ hurwitzGamma x R a)
    {Φ : Polynomial ↥R}
    (hΦ : Φ.eval₂ R.subtype (hurwitzLinearForm x a 1) = hurwitzLinearForm x a σ_i)
    (r : Fin n) :
    RatFunc.eval R.subtype (hurwitzLinearForm x a σ_k) (hurwitzRatFun x R hx_symm a r) =
      RatFunc.eval R.subtype (Φ.eval₂ R.subtype (hurwitzLinearForm x a σ_k))
        (hurwitzRatFun x R hx_symm a (σ_i⁻¹ r)) := by
  have hmul := (hurwitz_mul_eval₂_poly x R hx_symm a ha_inj hσi hσk hΦ).1
  rw [← hmul, ratFunc_eval_hurwitzRatFun x R hx_symm a ha_inj σ_k r,
    ratFunc_eval_hurwitzRatFun x R hx_symm a ha_inj (σ_k * σ_i) (σ_i⁻¹ r),
    Equiv.Perm.mul_apply]
  simp

/-- Rational-function composition identity (`artikel1.tex:375-430`): for `σ_i, σ_k ∈ Γ` and
`r : Fin n`, `R_r(V_{σ_k}) = R_{σ_i⁻¹ r}(V_{σ_k * σ_i})`. -/
theorem hurwitz_ratFun_composition_identity {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    {σ_i σ_k : Equiv.Perm (Fin n)}
    (hσi : σ_i ∈ hurwitzGamma x R a) (hσk : σ_k ∈ hurwitzGamma x R a)
    (r : Fin n) :
    RatFunc.eval R.subtype (hurwitzLinearForm x a σ_k) (hurwitzRatFun x R hx_symm a r) =
      RatFunc.eval R.subtype (hurwitzLinearForm x a (σ_k * σ_i))
        (hurwitzRatFun x R hx_symm a (σ_i⁻¹ r)) := by
  obtain ⟨Φ, hΦ⟩ := exists_poly_eval₂_eq_of_mem_adjoin_range x R hx_symm a ha_inj
    (hurwitzLinearForm_mem_adjoin_range R x a σ_i)
  rw [hurwitz_ratFun_eval_poly_eq x R hx_symm a ha_inj hσi hσk hΦ r,
    ← (hurwitz_mul_eval₂_poly x R hx_symm a ha_inj hσi hσk hΦ).1]

/-- Hurwitz's Property III (`artikel1.tex:285-286, 358-430`): the root set `Γ` forms a
subgroup `G ≤ Equiv.Perm (Fin n)`. -/
noncomputable def hurwitzSubgroup {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := (hurwitzGamma x R a : Set (Equiv.Perm (Fin n)))
  one_mem' := one_mem_hurwitzGamma x R a
  mul_mem' hσk hσi := hurwitzGamma_mul_mem x R hx_symm a ha_inj hσk hσi
  inv_mem' {σ} hσ := by
    have hpow : ∀ m : ℕ, σ ^ m ∈ hurwitzGamma x R a := by
      intro m
      induction m with
      | zero => simpa using one_mem_hurwitzGamma x R a
      | succ m ih =>
        rw [pow_succ]
        exact hurwitzGamma_mul_mem x R hx_symm a ha_inj ih hσ
    have hpow_sub : σ ^ (orderOf σ - 1) * σ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
    have hinv : σ⁻¹ = σ ^ (orderOf σ - 1) := by
      rw [← one_mul σ⁻¹, ← hpow_sub, mul_assoc, mul_inv_cancel, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact hpow (orderOf σ - 1)

theorem hurwitzSubgroup_coe {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    (hurwitzSubgroup x R hx_symm a ha_inj : Set (Equiv.Perm (Fin n))) =
      hurwitzGamma x R a := by rfl

@[simp]
theorem mem_hurwitzSubgroup_iff {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (σ : Equiv.Perm (Fin n)) :
    σ ∈ hurwitzSubgroup x R hx_symm a ha_inj ↔ σ ∈ hurwitzGamma x R a := by rfl

/-- The order of the Galois group `G` equals the degree of `G(v)`. -/
theorem hurwitzSubgroup_card_eq {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    Nat.card (hurwitzSubgroup x R hx_symm a ha_inj) = (hurwitzMinPoly x R a).natDegree := by
  have heq :
      Nat.card (hurwitzSubgroup x R hx_symm a ha_inj) = (hurwitzGamma x R a).card := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight
        fun σ ↦ mem_hurwitzSubgroup_iff x R hx_symm a ha_inj σ),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq, hurwitzGamma_card_eq_natDegree x R hx_symm a ha_inj]

theorem hurwitzSubgroup_card_pos {n : ℕ} {L : Type*} [Field L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ)) :
    0 < Nat.card (hurwitzSubgroup x R hx_symm a ha_inj) := by
  rw [hurwitzSubgroup_card_eq]
  exact hurwitzMinPoly_natDegree_pos x R hx_symm a

/-- Combined Properties I and II: in characteristic zero, a rational expression `P / Q`
(`Q(x) ≠ 0`) admits every substitution in `hurwitzSubgroup` if and only if its value
`evalRatExpr R P Q x` lies in `R`. -/
theorem hurwitz_evalRatExpr_mem_iff {n : ℕ} {L : Type*} [Field L] [CharZero L]
    (x : Fin n → L) (R : Subfield L)
    (hx_symm : ∀ k, MvPolynomial.eval x (MvPolynomial.esymm (Fin n) L k) ∈ R)
    (a : Fin n → ℤ)
    (ha_inj : Function.Injective (fun σ ↦ hurwitzLinearForm x a σ))
    (P Q : MvPolynomial (Fin n) ↥R)
    (hQ : MvPolynomial.eval x (MvPolynomial.map R.subtype Q) ≠ 0) :
    (∀ σ ∈ hurwitzSubgroup x R hx_symm a ha_inj, AdmitsSubst R x P Q σ) ↔
      evalRatExpr R P Q x ∈ R :=
  ⟨fun hinv ↦ hurwitz_property_I x R hx_symm a ha_inj P Q hQ hinv,
    fun hmem _ hσ ↦ hurwitz_property_II x R hx_symm a ha_inj P Q hQ hmem _ hσ⟩

end PropertyThree

end

end Papers.arxiv_2604_16122
