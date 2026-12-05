module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.IntegralClosureRegularity
public import Papers.arxiv_2606_08009.RegularityBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Example 1.15: Six-Variable Integral-Closure Regularity Computation

Over any field `k` (in `Type`), this module formalizes Example 1.15 of `arXiv:2606.08009` on
`I = (x₁³ x₂², x₃⁴ x₄³, x₅ x₆², x₁² x₃²) ⊆ k[x₁, …, x₆]` (`Fin 6`):

1. **ACI structure and regularity of `I`:** `example115Tuple` is an ACI generator tuple in
   `IsMinimalLcmDivisibleACITuple example115Tuple 2` form (`q = 3`, `s = 2`), satisfying
   `ACITupleIntegralClosureCondition` (first branch), `ACIIntegralClosureCondition`,
   `reg(R/I) = 9`, and `reg(I) = 10`.
2. **Exact minimal generating set of `Ī`:** `I.integralClosureIdeal` has the exact nine minimal
   generators listed in `Manuscript.tex` line 340 (`example115ICGens`), proved via rational LP
   witnesses and complete case analysis on `MvPolynomial.monomialUpperSet`.
3. **Exact regularity of `Ī`:** via `TauCeti.colonShortComplex` at `X 0`, a structural Lyubeznik
   face analysis bounds `reg(R / (Ī : x₁)) ≤ 6` and Scarf regularity on the semidominant ideal
   `Ī + (x₁)` computes `reg(R / (Ī + (x₁))) = 7`, yielding `reg(R / Ī) = 7`, `reg(Ī) = 8`, and
   `Ideal.HasKuronyaPintyeProperty (example115Ideal k)`.
4. **Line 342 erratum:** witnesses `deg(lcm σ₁) = 12` (rather than `14`), `deg(lcm τ) = 13`, and
   `¬ (lcm τ ≤ lcm σ₁)` (`¬ (lcm τ ≤ lcm σ₂)`).

## Main declarations

- `Papers.arxiv_2606_08009.example115Tuple`,
  `Papers.arxiv_2606_08009.example115Ideal`,
  `Papers.arxiv_2606_08009.example115ICGens`: generators of `I` and `Ī`.
- `Papers.arxiv_2606_08009.isACIGeneratorTuple_example115Ideal`,
  `Papers.arxiv_2606_08009.isMinimalLcmDivisibleACITuple_example115Ideal`: ACI structure (`q = 3`,
  `s = 2`).
- `Papers.arxiv_2606_08009.integralClosureIdeal_example115Ideal`,
  `Papers.arxiv_2606_08009.aciTupleIntegralClosureCondition_example115Ideal`,
  `Papers.arxiv_2606_08009.aciIntegralClosureCondition_example115Ideal`: exact integral closure
  and Remark 1.13 verification.
- `Papers.arxiv_2606_08009.example115_regularities`: exact regularities `reg(R/I) = 9`,
  `reg(I) = 10`, `reg(R/Ī) = 7`, `reg(Ī) = 8`, and `Ideal.HasKuronyaPintyeProperty`.
- `Papers.arxiv_2606_08009.example115_line342_erratum`: refutation of the degree-14 and
  LCM-divisibility claims at line 342 of `Manuscript.tex`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
Example 1.15, lines 338–343).

## Formalization Notes

In `Manuscript.tex` (`arXiv:2606.08009`, Example 1.15, line 342),
the text writes `deg[lcm(τ)] = 13 ≤ 14 = deg[lcm(σ₁)]` and asserts `lcm(τ) ≤ lcm(σ)`. Actually
`lcm(σ₁) = x₁² x₃⁴ x₄³ x₅ x₆²` has degree `12 ≠ 14`, `deg(lcm(τ)) = 13 > 12`, and `lcm(τ)`
does not divide `lcm(σ₁)` or `lcm(σ₂)` (`example115_line342_erratum`), even though the final
Macaulay2 regularity claim `reg(Ī) = 8 ≤ 10 = reg(I)` is true (`example115_regularities`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

section Helpers

private lemma finset_sup_apply6 {ι : Type*} (s : Finset ι) (f : ι → Fin 6 →₀ ℕ) (v : Fin 6) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma degree_equivFunOnFinite_symm6 (f : Fin 6 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin 6, f i := by
  simp [Finsupp.degree_eq_sum]

private lemma degree_sub_monomialGcd_equivFunOnFinite_symm6 (f g : Fin 6 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f -
      monomialGcd (Finsupp.equivFunOnFinite.symm f)
        (Finsupp.equivFunOnFinite.symm g)).degree =
      ∑ i : Fin 6, (f i - min (f i) (g i)) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

private lemma vec_ne6 {a b : Fin 6 →₀ ℕ} (x : Fin 6) (h : a x ≠ b x) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin 6 →₀ ℕ ↦ f x) heq)

private lemma vec_not_le6 {a b : Fin 6 →₀ ℕ} (x : Fin 6) (h : b x < a x) : ¬ (a ≤ b) :=
  fun hab ↦ Nat.not_le_of_gt h (hab x)

private lemma disjoint_support6 {a b : Fin 6 →₀ ℕ} (h : ∀ x : Fin 6, a x = 0 ∨ b x = 0) :
    Disjoint a.support b.support :=
  Finset.disjoint_left.mpr fun x hxa hxb ↦
    (h x).elim (Finsupp.mem_support_iff.mp hxa) (Finsupp.mem_support_iff.mp hxb)

private lemma nat_le_of_sub_one_lt_rat6 {m n : ℕ} {q : ℚ} (hq : q ≤ (n : ℚ))
    (hm : m = 0 ∨ ((m - 1 : ℕ) : ℚ) < q) : m ≤ n := by
  rcases hm with rfl | hlt
  · exact Nat.zero_le n
  · have : m - 1 < n := Nat.cast_lt.mp (hlt.trans_le hq)
    omega

private lemma degree_sup_le_of_le {ι : Type*} (s : Finset ι) (f : ι → Fin 6 →₀ ℕ)
    (top : Fin 6 →₀ ℕ) (hle : ∀ a ∈ s, f a ≤ top) :
    (s.sup f).degree ≤ top.degree := by
  have hsup : s.sup f ≤ top := Finset.sup_le hle
  obtain ⟨δ, hδ⟩ := exists_add_of_le hsup
  rw [hδ, Finsupp.degree_eq_weight_one, map_add]
  exact Nat.le_add_right _ _

private lemma degree_sup_le_mul_card {ι : Type*} (s : Finset ι) (f : ι → Fin 6 →₀ ℕ)
    (B : ℕ) (hB : ∀ a ∈ s, (f a).degree ≤ B) : (s.sup f).degree ≤ B * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert a t hat ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hat]
      have hsup_add : f a ⊔ t.sup f ≤ f a + t.sup f := sup_le le_self_add le_add_self
      obtain ⟨δ, hδ⟩ := exists_add_of_le hsup_add
      have hdeg1 : (f a ⊔ t.sup f).degree ≤ (f a).degree + (t.sup f).degree := by
        have h := congrArg Finsupp.degree hδ
        simp only [Finsupp.degree_eq_weight_one, map_add] at h
        simp only [Finsupp.degree_eq_weight_one]
        omega
      have haB := hB a (Finset.mem_insert_self a t)
      have iht := ih fun x hx ↦ hB x (Finset.mem_insert_of_mem hx)
      nlinarith

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private noncomputable def quotientIdealObj_eq_iso {k : Type} [Field k]
    {I J : Ideal (MvPolynomial (Fin 6) k)} (h : I = J)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 6) k))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialGrade (Fin 6) k)) :
    TauCeti.quotientIdealObj (Fin 6) k I hI ≅ TauCeti.quotientIdealObj (Fin 6) k J hJ :=
  TauCeti.GradedModuleCat.isoMk (Submodule.quotEquivOfEq I J h) fun _ y ↦ by
    induction y using Submodule.Quotient.induction_on with | H a =>
      simp only [Submodule.quotEquivOfEq_mk, TauCeti.mem_quotientIdealGrading_piece_iff]
      subst h; rfl

end Helpers

section Example115Core

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Generator exponent tuple in `Fin 6 →₀ ℕ` for Example 1.15 (`q = 3`, `s = 2`):
`(x₁³ x₂², x₃⁴ x₄³, x₅ x₆², x₁² x₃²)`. -/
noncomputable def example115Tuple : Fin 4 → Fin 6 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![3, 2, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2],
    Finsupp.equivFunOnFinite.symm ![2, 0, 2, 0, 0, 0]]

lemma example115Tuple_def :
    example115Tuple =
      ![Finsupp.equivFunOnFinite.symm ![3, 2, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2],
        Finsupp.equivFunOnFinite.symm ![2, 0, 2, 0, 0, 0]] := by
  unfold example115Tuple; rfl

/-- Six-variable ACI monomial ideal of Example 1.15:
`(x₁³ x₂², x₃⁴ x₄³, x₅ x₆², x₁² x₃²)` in `MvPolynomial (Fin 6) k`. -/
noncomputable def example115Ideal (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 6) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2,
     MvPolynomial.X 2 ^ 4 * MvPolynomial.X 3 ^ 3,
     MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2,
     MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2}

lemma example115Ideal_def (k : Type*) [CommSemiring k] :
    example115Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2,
       MvPolynomial.X 2 ^ 4 * MvPolynomial.X 3 ^ 3,
       MvPolynomial.X 4 * MvPolynomial.X 5 ^ 2,
       MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 2} := by
  unfold example115Ideal; rfl

/-- Exact nine minimal exponent vectors of `(example115Ideal k).integralClosureIdeal`. -/
noncomputable def example115ICGens : Fin 9 → Fin 6 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![2, 0, 2, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 2, 2, 1, 1],
    Finsupp.equivFunOnFinite.symm ![1, 0, 1, 0, 1, 1],
    Finsupp.equivFunOnFinite.symm ![1, 0, 3, 2, 0, 0],
    Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 1, 1],
    Finsupp.equivFunOnFinite.symm ![3, 1, 1, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![3, 2, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2]]

lemma example115ICGens_def :
    example115ICGens =
      ![Finsupp.equivFunOnFinite.symm ![2, 0, 2, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 2, 2, 1, 1],
        Finsupp.equivFunOnFinite.symm ![1, 0, 1, 0, 1, 1],
        Finsupp.equivFunOnFinite.symm ![1, 0, 3, 2, 0, 0],
        Finsupp.equivFunOnFinite.symm ![2, 1, 0, 0, 1, 1],
        Finsupp.equivFunOnFinite.symm ![3, 1, 1, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![3, 2, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2]] := by
  unfold example115ICGens; rfl

private lemma example115Ideal_eq_span_range (k : Type*) [CommSemiring k] :
    example115Ideal k = Ideal.span
      (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (example115Tuple r) (1 : k)) := by
  have hX4 : (MvPolynomial.X 4 : MvPolynomial (Fin 6) k) =
      MvPolynomial.monomial (Finsupp.single 4 1) 1 := rfl
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 6) k) ^ 3 * MvPolynomial.X 1 ^ 2 =
      MvPolynomial.monomial (example115Tuple 0) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example115Tuple])
  have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 6) k) ^ 4 * MvPolynomial.X 3 ^ 3 =
      MvPolynomial.monomial (example115Tuple 1) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example115Tuple])
  have h2 : (MvPolynomial.X 4 : MvPolynomial (Fin 6) k) * MvPolynomial.X 5 ^ 2 =
      MvPolynomial.monomial (example115Tuple 2) (1 : k) := by
    rw [hX4, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example115Tuple])
  have h3 : (MvPolynomial.X 0 : MvPolynomial (Fin 6) k) ^ 2 * MvPolynomial.X 2 ^ 2 =
      MvPolynomial.monomial (example115Tuple 3) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example115Tuple])
  rw [example115Ideal_def, h0, h1, h2, h3]
  congr 1; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]

/-- Over any nontrivial commutative ring `k`, `example115Tuple` is an ACI generator tuple for
`example115Ideal k` (`q = 3`). -/
theorem isACIGeneratorTuple_example115Ideal (k : Type*) [CommRing k] [Nontrivial k] :
    IsACIGeneratorTuple k (example115Ideal k) example115Tuple := by
  have himg : (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (example115Tuple r) (1 : k)) =
      (fun α : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range example115Tuple := by
    ext p; simp
  have hI : MvPolynomial.IsMonomialIdeal (example115Ideal k) := by
    rw [example115Ideal_eq_span_range, himg]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) _
  have hu0 : ∀ i : Fin 3, example115Tuple i.castSucc ≠ 0 := fun i ↦ by
    fin_cases i
    · exact vec_ne6 0 (by simp [example115Tuple])
    · exact vec_ne6 2 (by simp [example115Tuple])
    · exact vec_ne6 4 (by simp [example115Tuple])
  have hdisj : Pairwise fun i j : Fin 3 ↦
      Disjoint (example115Tuple i.castSucc).support (example115Tuple j.castSucc).support :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij
              | exact disjoint_support6 fun x ↦ by fin_cases x <;> simp [example115Tuple]
  have hlast_nle : ∀ i : Fin 3, ¬ (example115Tuple (Fin.last 3) ≤ example115Tuple i.castSucc) :=
    fun i ↦ by
      fin_cases i
      · exact vec_not_le6 2 (by simp [example115Tuple])
      · exact vec_not_le6 0 (by simp [example115Tuple])
      · exact vec_not_le6 0 (by simp [example115Tuple])
  have hcast_nle : ∀ i : Fin 3, ¬ (example115Tuple i.castSucc ≤ example115Tuple (Fin.last 3)) :=
    fun i ↦ by
      fin_cases i
      · exact vec_not_le6 1 (by simp [example115Tuple])
      · exact vec_not_le6 3 (by simp [example115Tuple])
      · exact vec_not_le6 4 (by simp [example115Tuple])
  have hcast_inj : Function.Injective (example115Tuple ∘ Fin.castSucc) :=
    injective_of_ne_zero_of_pairwise_disjoint_support (u := example115Tuple ∘ Fin.castSucc)
      hu0 hdisj
  have hcast_anti : IsAntichain (· ≤ ·) (Set.range (example115Tuple ∘ Fin.castSucc)) :=
    isAntichain_range_of_ne_zero_of_pairwise_disjoint_support (u := example115Tuple ∘ Fin.castSucc)
      hu0 hdisj
  have hinj : Function.Injective example115Tuple := fun a b hab ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg Fin.castSucc (hcast_inj hab)
    · exact False.elim (hlast_nle i hab.symm.le)
    · exact False.elim (hlast_nle j hab.le)
    · rfl
  have hanti : IsAntichain (· ≤ ·) (Set.range example115Tuple) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact hcast_anti (Set.mem_range_self i) (Set.mem_range_self j) hne hle
    · exact hcast_nle i hle
    · exact hlast_nle j hle
    · exact hne rfl
  have hrange :
      Set.range example115Tuple = MvPolynomial.minimalMonomialExponents (example115Ideal k) :=
    (hI.eq_minimalMonomialExponents_iff (B := Set.range example115Tuple)).mpr
      ⟨hanti, (example115Ideal_eq_span_range k).trans (congrArg Ideal.span himg)⟩
  exact IsACIGeneratorTuple.of_pos (by omega) hI hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)

/-- `example115Tuple` is in minimal-LCM-divisible normal form with `s = 2`. -/
theorem isMinimalLcmDivisibleACITuple_example115Ideal :
    IsMinimalLcmDivisibleACITuple example115Tuple 2 := by
  have hu := isACIGeneratorTuple_example115Ideal ℚ
  rw [isMinimalLcmDivisibleACITuple_iff_sup hu.injective]
  refine ⟨le_rfl, by omega, ?_, fun T hTF hTle ↦ ?_⟩
  · intro x
    have hF : (Finset.univ.filter fun i : Fin 3 ↦ i.1 < 2) = {0, 1} := by decide
    rw [finset_sup_apply6, hF]
    simp only [Finset.sup_insert, Finset.sup_singleton, Function.comp_apply]
    fin_cases x <;> simp [example115Tuple]
  · obtain ⟨i, hiF, hiT⟩ := Finset.exists_of_ssubset hTF
    have hi2 : i.1 < 2 := (Finset.mem_filter.mp hiF).2
    have hfail : ∀ x : Fin 6, x ∈ (example115Tuple i.castSucc).support →
        0 < example115Tuple (Fin.last 3) x → False := fun x hxi hx3 ↦ by
      have hTx0 : (T.sup (example115Tuple ∘ Fin.castSucc)) x = 0 := by
        rw [finset_sup_apply6]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hjT ↦ ?_)
        have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
        exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
          (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hji) hxi))
      have hle := (hTle x).trans_eq hTx0
      omega
    fin_cases i
    · exact hfail 0 (by simp [example115Tuple]) (by simp [example115Tuple])
    · exact hfail 2 (by simp [example115Tuple]) (by simp [example115Tuple])
    · exact absurd hi2 (by decide)

private lemma mem_ic115 {k : Type*} [CommRing k] [IsDomain k]
    {b : Fin 6 →₀ ℕ} (w : Fin 4 → ℚ)
    (hw0 : ∀ r, 0 ≤ w r := by intro r; fin_cases r <;> norm_num)
    (hw1 : w 0 + w 1 + w 2 + w 3 = 1 := by norm_num)
    (hwb : ∀ x : Fin 6, w 0 * (example115Tuple 0 x : ℚ) + w 1 * (example115Tuple 1 x : ℚ) +
      w 2 * (example115Tuple 2 x : ℚ) + w 3 * (example115Tuple 3 x : ℚ) ≤ (b x : ℚ) :=
      by intro x; fin_cases x <;> simp [example115Tuple, example115ICGens] <;> norm_num) :
    b ∈ MvPolynomial.monomialUpperSet (example115Ideal k).integralClosureIdeal :=
  ((isACIGeneratorTuple_example115Ideal k).mem_monomialUpperSet_integralClosureIdeal_iff b).mpr
    ⟨w, hw0, by rwa [Fin.sum_univ_four], fun x ↦ by rw [Fin.sum_univ_four]; exact hwb x⟩

private lemma example115ICGens_mem_ic (k : Type*) [CommRing k] [IsDomain k] :
    ∀ r : Fin 9, example115ICGens r ∈
      MvPolynomial.monomialUpperSet (example115Ideal k).integralClosureIdeal := fun r ↦ by
  fin_cases r
  · exact mem_ic115 ![0, 0, 0, 1]
  · exact mem_ic115 ![0, 1 / 2, 1 / 2, 0]
  · exact mem_ic115 ![0, 0, 1 / 2, 1 / 2]
  · exact mem_ic115 ![0, 1 / 2, 0, 1 / 2]
  · exact mem_ic115 ![1 / 2, 0, 1 / 2, 0]
  · exact mem_ic115 ![1 / 2, 0, 0, 1 / 2]
  · exact mem_ic115 ![1, 0, 0, 0]
  · exact mem_ic115 ![0, 1, 0, 0]
  · exact mem_ic115 ![0, 0, 1, 0]

private lemma isAntichain_example115ICGens : IsAntichain (· ≤ ·) (Set.range example115ICGens) := by
  let v : Fin 9 → Fin 6 → ℕ :=
    ![![2, 0, 2, 0, 0, 0],
      ![0, 0, 2, 2, 1, 1],
      ![1, 0, 1, 0, 1, 1],
      ![1, 0, 3, 2, 0, 0],
      ![2, 1, 0, 0, 1, 1],
      ![3, 1, 1, 0, 0, 0],
      ![3, 2, 0, 0, 0, 0],
      ![0, 0, 4, 3, 0, 0],
      ![0, 0, 0, 0, 1, 2]]
  have hv_anti : ∀ a b : Fin 9, a ≠ b → ∃ x : Fin 6, v b x < v a x := by decide
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
  obtain ⟨x, hx⟩ := hv_anti a b fun hab ↦ hne (congrArg example115ICGens hab)
  have ha_eq : example115ICGens a x = v a x := by
    fin_cases a <;> simp [example115ICGens, v]
  have hb_eq : example115ICGens b x = v b x := by
    fin_cases b <;> simp [example115ICGens, v]
  have hlex := hle x
  omega

/-- Over any commutative integral domain `k`, `(example115Ideal k).integralClosureIdeal` equals the
monomial ideal spanned by the nine minimal generators `example115ICGens` (`Manuscript.tex` line
340). -/
theorem integralClosureIdeal_example115Ideal (k : Type*) [CommRing k] [IsDomain k] :
    (example115Ideal k).integralClosureIdeal =
        Ideal.span (Set.range fun r : Fin 9 ↦ MvPolynomial.monomial (example115ICGens r) (1 : k)) ∧
      MvPolynomial.minimalMonomialExponents (example115Ideal k).integralClosureIdeal =
        Set.range example115ICGens := by
  have hu := isACIGeneratorTuple_example115Ideal k
  have hIC_mon : MvPolynomial.IsMonomialIdeal (example115Ideal k).integralClosureIdeal :=
    hu.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal
  have himg : (Set.range fun r : Fin 9 ↦ MvPolynomial.monomial (example115ICGens r) (1 : k)) =
      (fun α : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range example115ICGens := by
    ext p; simp
  have hspan : (example115Ideal k).integralClosureIdeal = Ideal.span
      (Set.range fun r : Fin 9 ↦ MvPolynomial.monomial (example115ICGens r) (1 : k)) := by
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [hIC_mon.eq_span_monomial, Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨w, hw0, hw1, hwb⟩ := (hu.mem_monomialUpperSet_integralClosureIdeal_iff b).mp hb
      have hw1' : w 0 + w 1 + w 2 + w 3 = 1 := by rwa [Fin.sum_univ_four] at hw1
      have hwb' : ∀ x : Fin 6, w 0 * (example115Tuple 0 x : ℚ) +
          w 1 * (example115Tuple 1 x : ℚ) + w 2 * (example115Tuple 2 x : ℚ) +
          w 3 * (example115Tuple 3 x : ℚ) ≤ (b x : ℚ) := fun x ↦ by
        have hx := hwb x; rwa [Fin.sum_univ_four] at hx
      have h0 : w 0 * 3 + w 3 * 2 ≤ (b 0 : ℚ) := by simpa [example115Tuple] using hwb' 0
      have h1 : w 0 * 2 ≤ (b 1 : ℚ) := by simpa [example115Tuple] using hwb' 1
      have h2 : w 1 * 4 + w 3 * 2 ≤ (b 2 : ℚ) := by simpa [example115Tuple] using hwb' 2
      have h3 : w 1 * 3 ≤ (b 3 : ℚ) := by simpa [example115Tuple] using hwb' 3
      have h4 : w 2 ≤ (b 4 : ℚ) := by simpa [example115Tuple] using hwb' 4
      have h5 : w 2 * 2 ≤ (b 5 : ℚ) := by simpa [example115Tuple] using hwb' 5
      have hex : ∃ r : Fin 9, example115ICGens r ≤ b := by
        by_cases hb45 : b 4 = 0 ∨ b 5 = 0
        · have hw2 : w 2 = 0 := by
            rcases hb45 with h4z | h5z
            · rw [h4z, Nat.cast_zero] at h4; linarith [hw0 2]
            · rw [h5z, Nat.cast_zero] at h5; linarith [hw0 2]
          by_cases hb0 : b 0 = 0
          · rw [hb0, Nat.cast_zero] at h0
            have hw0z : w 0 = 0 := by linarith [hw0 0, hw0 3]
            have hw3z : w 3 = 0 := by linarith [hw0 0, hw0 3]
            have hw1_eq : w 1 = 1 := by linarith
            have hb2_ge : 4 ≤ b 2 := nat_le_of_sub_one_lt_rat6 h2
              (Or.inr (by rw [hw1_eq, hw3z]; norm_num))
            have hb3_ge : 3 ≤ b 3 := nat_le_of_sub_one_lt_rat6 h3
              (Or.inr (by rw [hw1_eq]; norm_num))
            exact ⟨7, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
          · by_cases hb2 : b 2 = 0
            · rw [hb2, Nat.cast_zero] at h2
              have hw1z : w 1 = 0 := by linarith [hw0 1, hw0 3]
              have hw3z : w 3 = 0 := by linarith [hw0 1, hw0 3]
              have hw0_eq : w 0 = 1 := by linarith
              have hb0_ge : 3 ≤ b 0 := nat_le_of_sub_one_lt_rat6 h0
                (Or.inr (by rw [hw0_eq, hw3z]; norm_num))
              have hb1_ge : 2 ≤ b 1 := nat_le_of_sub_one_lt_rat6 h1
                (Or.inr (by rw [hw0_eq]; norm_num))
              exact ⟨6, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
            · by_cases hb02 : 2 ≤ b 0 ∧ 2 ≤ b 2
              · exact ⟨0, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
              · have hcases : b 0 = 1 ∨ b 2 = 1 := by omega
                rcases hcases with hb0_1 | hb2_1
                · rw [hb0_1, Nat.cast_one] at h0
                  have hb3_ge : 2 ≤ b 3 := nat_le_of_sub_one_lt_rat6 h3 (Or.inr (by
                    norm_num; linarith [hw0 0, hw0 1, hw0 3]))
                  have hb2_ge : 3 ≤ b 2 := nat_le_of_sub_one_lt_rat6 h2 (Or.inr (by
                    norm_num; linarith [hw0 0, hw0 1, hw0 3]))
                  exact ⟨3, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
                · rw [hb2_1, Nat.cast_one] at h2
                  have hb1_ge : 1 ≤ b 1 := nat_le_of_sub_one_lt_rat6 h1 (Or.inr (by
                    norm_num; linarith [hw0 0, hw0 1, hw0 3]))
                  have hb0_ge : 3 ≤ b 0 := nat_le_of_sub_one_lt_rat6 h0 (Or.inr (by
                    norm_num; linarith [hw0 0, hw0 1, hw0 3]))
                  exact ⟨5, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
        · have hb4_1 : 1 ≤ b 4 := by omega
          have hb5_1 : 1 ≤ b 5 := by omega
          by_cases hb5_2 : 2 ≤ b 5
          · exact ⟨8, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
          · have hb5_eq : b 5 = 1 := by omega
            rw [hb5_eq, Nat.cast_one] at h5
            by_cases hb02 : 1 ≤ b 0 ∧ 1 ≤ b 2
            · exact ⟨2, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
            · have hzero : b 0 = 0 ∨ b 2 = 0 := by omega
              rcases hzero with hb0z | hb2z
              · rw [hb0z, Nat.cast_zero] at h0
                have hw0z : w 0 = 0 := by linarith [hw0 0, hw0 3]
                have hw3z : w 3 = 0 := by linarith [hw0 0, hw0 3]
                have hb2_ge : 2 ≤ b 2 := nat_le_of_sub_one_lt_rat6 h2 (Or.inr (by
                  norm_num; linarith [hw0 1, hw0 2]))
                have hb3_ge : 2 ≤ b 3 := nat_le_of_sub_one_lt_rat6 h3 (Or.inr (by
                  norm_num; linarith [hw0 1, hw0 2]))
                exact ⟨1, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
              · rw [hb2z, Nat.cast_zero] at h2
                have hw1z : w 1 = 0 := by linarith [hw0 1, hw0 3]
                have hw3z : w 3 = 0 := by linarith [hw0 1, hw0 3]
                have hb0_ge : 2 ≤ b 0 := nat_le_of_sub_one_lt_rat6 h0 (Or.inr (by
                  norm_num; linarith [hw0 0, hw0 2]))
                have hb1_ge : 1 ≤ b 1 := nat_le_of_sub_one_lt_rat6 h1 (Or.inr (by
                  norm_num; linarith [hw0 0, hw0 2]))
                exact ⟨4, fun x ↦ by fin_cases x <;> simp [example115ICGens] <;> omega⟩
      obtain ⟨r, hr⟩ := hex
      exact MvPolynomial.monomial_one_mem_of_le hr (Ideal.subset_span (Set.mem_range_self r))
    · rintro _ ⟨r, rfl⟩
      exact MvPolynomial.mem_monomialUpperSet_iff.mp (example115ICGens_mem_ic k r)
  have hrange : MvPolynomial.minimalMonomialExponents (example115Ideal k).integralClosureIdeal =
      Set.range example115ICGens :=
    ((hIC_mon.eq_minimalMonomialExponents_iff (B := Set.range example115ICGens)).mpr
      ⟨isAntichain_example115ICGens, hspan.trans (congrArg Ideal.span himg)⟩).symm
  exact ⟨hspan, hrange⟩

/-- Over any commutative integral domain `k`, `example115Tuple` satisfies the first branch of
`ACITupleIntegralClosureCondition` (`s = 2`) and `ACIIntegralClosureCondition k`. -/
theorem aciTupleIntegralClosureCondition_example115Ideal (k : Type*) [CommRing k] [IsDomain k] :
    ACITupleIntegralClosureCondition k (example115Ideal k) example115Tuple 2 := by
  have hmin := (integralClosureIdeal_example115Ideal k).2
  have hg4_mem : example115ICGens 4 ∈
      MvPolynomial.minimalMonomialExponents (example115Ideal k).integralClosureIdeal := by
    rw [hmin]; exact Set.mem_range_self 4
  have hg1_mem : example115ICGens 1 ∈
      MvPolynomial.minimalMonomialExponents (example115Ideal k).integralClosureIdeal := by
    rw [hmin]; exact Set.mem_range_self 1
  refine Or.inl fun i hi ↦ ?_
  fin_cases i
  · refine ⟨example115ICGens 1, ⟨hg1_mem, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
    · have hj5 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 5) hj
      fin_cases j <;> simp [example115ICGens, example115Tuple] at hj5
    · have h0 : (0 : Fin 6) ∈ (example115Tuple (0 : Fin 3).castSucc).support ∩
          (example115Tuple (Fin.last 3)).support := by simp [example115Tuple]
      exact (by simp [example115ICGens] : (0 : Fin 6) ∉ (example115ICGens 1).support) (hsub h0)
  · refine ⟨example115ICGens 4, ⟨hg4_mem, fun ⟨j, hj⟩ ↦ ?_⟩, fun hsub ↦ ?_⟩
    · have hj5 := congrArg (fun f : Fin 6 →₀ ℕ ↦ f 5) hj
      fin_cases j <;> simp [example115ICGens, example115Tuple] at hj5
    · have h2 : (2 : Fin 6) ∈ (example115Tuple (1 : Fin 3).castSucc).support ∩
          (example115Tuple (Fin.last 3)).support := by simp [example115Tuple]
      exact (by simp [example115ICGens] : (2 : Fin 6) ∉ (example115ICGens 4).support) (hsub h2)
  · exact absurd hi (by decide)

/-- Over any commutative integral domain `k`, `example115Ideal k` satisfies
`ACIIntegralClosureCondition k`. -/
theorem aciIntegralClosureCondition_example115Ideal (k : Type*) [CommRing k] [IsDomain k] :
    ACIIntegralClosureCondition k (example115Ideal k) :=
  Or.inr ⟨3, 2, example115Tuple, isACIGeneratorTuple_example115Ideal k,
    isMinimalLcmDivisibleACITuple_example115Ideal,
    aciTupleIntegralClosureCondition_example115Ideal k⟩

end Example115Core

section Example115RegularitiesAndErratum

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private noncomputable def example115ColonGens : Fin 7 → Fin 6 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2],
    Finsupp.equivFunOnFinite.symm ![0, 0, 1, 0, 1, 1],
    Finsupp.equivFunOnFinite.symm ![1, 0, 2, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 1, 1],
    Finsupp.equivFunOnFinite.symm ![2, 1, 1, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 3, 2, 0, 0]]

private lemma example115_ic_colon_X0 (k : Type*) [CommRing k] [IsDomain k] :
    (example115Ideal k).integralClosureIdeal.colon
        ({(MvPolynomial.X 0 : MvPolynomial (Fin 6) k)} : Set (MvPolynomial (Fin 6) k)) =
      Ideal.span
        (Set.range fun r : Fin 7 ↦ MvPolynomial.monomial (example115ColonGens r) (1 : k)) := by
  have hu := isACIGeneratorTuple_example115Ideal k
  have hIC_mon := hu.isMonomialIdeal.isMonomialIdeal_integralClosureIdeal
  have hspan_ic := (integralClosureIdeal_example115Ideal k).1
  have himg_ic : (Set.range fun r : Fin 9 ↦ MvPolynomial.monomial (example115ICGens r) (1 : k)) =
      (fun α : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range example115ICGens := by
    ext p; simp
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 6) k) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  rw [hX0, hIC_mon.colon_singleton_monomial (Finsupp.single 0 1)]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨α, hα, rfl⟩
    have hα_mem : MvPolynomial.monomial α (1 : k) ∈
        Ideal.span ((fun g : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial g (1 : k)) ''
          Set.range example115ICGens) := by
      rw [← himg_ic, ← hspan_ic]
      exact MvPolynomial.mem_monomialUpperSet_iff.mp hα
    have hα_supp : α ∈ (MvPolynomial.monomial α (1 : k)).support := by
      classical
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton]
    rw [MvPolynomial.mem_ideal_span_monomial_image] at hα_mem
    obtain ⟨_, ⟨j, rfl⟩, hjα⟩ := hα_mem α hα_supp
    have hj_ge : ∃ r : Fin 7, example115ColonGens r ≤ example115ICGens j - Finsupp.single 0 1 := by
      fin_cases j
      · exact ⟨2, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨1, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨1, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨6, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨3, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨4, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨5, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨6, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
      · exact ⟨0, fun x ↦ by fin_cases x <;> simp [example115ColonGens, example115ICGens]⟩
    obtain ⟨r, hr⟩ := hj_ge
    exact MvPolynomial.monomial_one_mem_of_le (hr.trans (tsub_le_tsub_right hjα _))
      (Ideal.subset_span (Set.mem_range_self r))
  · rintro _ ⟨r, rfl⟩
    have hr_eq : ∃ j : Fin 9, example115ICGens j - Finsupp.single 0 1 = example115ColonGens r := by
      fin_cases r
      · exact ⟨8, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨2, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨0, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨4, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨5, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨6, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
      · exact ⟨3, Finsupp.ext fun x ↦ by
          fin_cases x <;> simp [example115ICGens, example115ColonGens]⟩
    obtain ⟨j, hj⟩ := hr_eq
    dsimp only; rw [← hj]
    exact Ideal.subset_span ⟨example115ICGens j, example115ICGens_mem_ic k j, rfl⟩

private lemma polyReg_quotient_example115_ic_colon_X0_le (k : Type) [Field k] :
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
      (isACIGeneratorTuple_example115Ideal k).isMonomialIdeal
    let hIC := Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
    let hcol := hIC.colon_singleton ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 6) k 0⟩
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k
      ((example115Ideal k).integralClosureIdeal.colon
        ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 6) k))) hcol) ≤ (6 : ℤ) := by
  intro hI hIC hcol
  let _ : Module.Finite (MvPolynomial (Fin 6) k)
      (TauCeti.quotientIdealObj (Fin 6) k ((example115Ideal k).integralClosureIdeal.colon
        ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 6) k))) hcol) :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ _))
  rw [TauCeti.polyReg_le_iff]
  intro i j hij
  by_contra hne
  obtain ⟨σ, hσ_lyub, rfl, rfl⟩ := exists_lyubeznikFace_of_polyBetti_quotient_ne_zero
    example115ColonGens hcol (example115_ic_colon_X0 k) hne
  have hle6 : ((σ.sup example115ColonGens).degree : ℤ) - (σ.card : ℤ) ≤ 6 := by
    by_cases h6 : (6 : Fin 7) ∈ σ
    · have hnot345 : ∀ a ∈ σ, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6 := fun a ha ↦ by
        have hbad : ∀ r₀ : Fin 7, r₀ ∈ ({3, 4, 5} : Finset (Fin 7)) → r₀ ∉ σ := fun r₀ hr₀ hr₀σ ↦ by
          have hr2_lt : (2 : Fin 7) < r₀ := by fin_cases r₀ <;> simp at hr₀ ⊢
          have hle_sup :
              example115ColonGens 2 ≤ example115ColonGens r₀ ⊔ example115ColonGens 6 := by
            fin_cases r₀ <;> simp at hr₀ <;>
              exact fun x ↦ by fin_cases x <;> simp [example115ColonGens]
          have hr₀_mem : r₀ ∈ σ.filter (r₀ ≤ ·) := Finset.mem_filter.mpr ⟨hr₀σ, le_rfl⟩
          have h6_mem : (6 : Fin 7) ∈ σ.filter (r₀ ≤ ·) :=
            Finset.mem_filter.mpr ⟨h6, Fin.le_last r₀⟩
          exact hσ_lyub r₀ hr₀σ 2 hr2_lt
            (hle_sup.trans (sup_le (Finset.le_sup hr₀_mem) (Finset.le_sup h6_mem)))
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact False.elim (hbad 3 (by simp) ha)
        · exact False.elim (hbad 4 (by simp) ha)
        · exact False.elim (hbad 5 (by simp) ha)
        · exact Or.inr (Or.inr (Or.inr rfl))
      by_cases hcard : 3 ≤ σ.card
      · let top' : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 3, 2, 1, 2]
        have hle_top : ∀ a ∈ σ, example115ColonGens a ≤ top' := fun a ha ↦ by
          rcases hnot345 a ha with rfl | rfl | rfl | rfl <;>
            exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top']
        have hdeg_top : top'.degree = 9 := by
          dsimp only [top']; rw [degree_equivFunOnFinite_symm6]
          simp only [Fin.sum_univ_six]; decide
        have hdeg := (degree_sup_le_of_le σ example115ColonGens top' hle_top).trans_eq hdeg_top
        omega
      · have hcard2 : σ.card = 1 ∨ σ.card = 2 := by
          have : 0 < σ.card := Finset.card_pos.mpr ⟨6, h6⟩
          omega
        rcases hcard2 with h1 | h2
        · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
          have ha6 : (6 : Fin 7) = a := by rw [ha_eq] at h6; exact Finset.mem_singleton.mp h6
          subst ha6
          rw [ha_eq, Finset.sup_singleton, Finset.card_singleton]
          have hdeg6 : (example115ColonGens 6).degree = 5 := by
            change (Finsupp.equivFunOnFinite.symm ![0, 0, 3, 2, 0, 0]).degree = 5
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          omega
        · have her_card : (σ.erase 6).card = 1 := by
            rw [Finset.card_erase_of_mem h6, h2]
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp her_card
          have ha_er : a ∈ σ.erase 6 := ha_eq ▸ Finset.mem_singleton_self a
          have ha_ne6 : a ≠ 6 := (Finset.mem_erase.mp ha_er).1
          have ha_σ : a ∈ σ := (Finset.mem_erase.mp ha_er).2
          have hσ_eq : σ = {a, 6} := by
            ext y
            rw [← Finset.insert_erase h6, ha_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
          have hdeg8 : (σ.sup example115ColonGens).degree ≤ 8 := by
            rw [hσ_eq, Finset.sup_insert, Finset.sup_singleton]
            rcases hnot345 a ha_σ with rfl | rfl | rfl | rfl
            · let top06 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 3, 2, 1, 2]
              have hsup : example115ColonGens 0 ⊔ example115ColonGens 6 ≤ top06 := sup_le
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top06])
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top06])
              have hdeg : (example115ColonGens 0 ⊔ example115ColonGens 6).degree ≤ top06.degree :=
                by
                obtain ⟨δ, hδ⟩ := exists_add_of_le hsup
                rw [hδ, Finsupp.degree_eq_weight_one, map_add]; exact Nat.le_add_right _ _
              have ht : top06.degree = 8 := by
                dsimp only [top06]; rw [degree_equivFunOnFinite_symm6]
                simp only [Fin.sum_univ_six]; decide
              omega
            · let top16 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 3, 2, 1, 1]
              have hsup : example115ColonGens 1 ⊔ example115ColonGens 6 ≤ top16 := sup_le
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top16])
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top16])
              have hdeg : (example115ColonGens 1 ⊔ example115ColonGens 6).degree ≤ top16.degree :=
                by
                obtain ⟨δ, hδ⟩ := exists_add_of_le hsup
                rw [hδ, Finsupp.degree_eq_weight_one, map_add]; exact Nat.le_add_right _ _
              have ht : top16.degree = 7 := by
                dsimp only [top16]; rw [degree_equivFunOnFinite_symm6]
                simp only [Fin.sum_univ_six]; decide
              omega
            · let top26 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 3, 2, 0, 0]
              have hsup : example115ColonGens 2 ⊔ example115ColonGens 6 ≤ top26 := sup_le
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top26])
                (fun x ↦ by fin_cases x <;> simp [example115ColonGens, top26])
              have hdeg : (example115ColonGens 2 ⊔ example115ColonGens 6).degree ≤ top26.degree :=
                by
                obtain ⟨δ, hδ⟩ := exists_add_of_le hsup
                rw [hδ, Finsupp.degree_eq_weight_one, map_add]; exact Nat.le_add_right _ _
              have ht : top26.degree = 6 := by
                dsimp only [top26]; rw [degree_equivFunOnFinite_symm6]
                simp only [Fin.sum_univ_six]; decide
              omega
            · exact absurd rfl ha_ne6
          omega
    · by_cases hcard : 3 ≤ σ.card
      · let top6 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 2, 2, 0, 1, 2]
        have hle_top : ∀ a ∈ σ, example115ColonGens a ≤ top6 := fun a ha ↦ by
          have ha6 : a ≠ 6 := fun heq ↦ h6 (heq ▸ ha)
          fin_cases a
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact fun x ↦ by fin_cases x <;> simp [example115ColonGens, top6]
          · exact absurd rfl ha6
        have hdeg_top : top6.degree = 9 := by
          dsimp only [top6]
          rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
        have hdeg := (degree_sup_le_of_le σ example115ColonGens top6 hle_top).trans_eq hdeg_top
        omega
      · have hdeg4 : ∀ a ∈ σ, (example115ColonGens a).degree ≤ 4 := fun a ha ↦ by
          have ha6 : a ≠ 6 := fun heq ↦ h6 (heq ▸ ha)
          fin_cases a
          · change (Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · change (Finsupp.equivFunOnFinite.symm ![0, 0, 1, 0, 1, 1]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · change (Finsupp.equivFunOnFinite.symm ![1, 0, 2, 0, 0, 0]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · change (Finsupp.equivFunOnFinite.symm ![1, 1, 0, 0, 1, 1]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · change (Finsupp.equivFunOnFinite.symm ![2, 1, 1, 0, 0, 0]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · change (Finsupp.equivFunOnFinite.symm ![2, 2, 0, 0, 0, 0]).degree ≤ 4
            rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
          · exact absurd rfl ha6
        have hdeg := degree_sup_le_mul_card σ example115ColonGens 4 hdeg4
        omega
  omega

private noncomputable def example115SupGens : Fin 4 → Fin 6 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![1, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2],
    Finsupp.equivFunOnFinite.symm ![0, 0, 2, 2, 1, 1]]

private lemma example115_ic_sup_X0 (k : Type*) [CommRing k] [IsDomain k] :
    (example115Ideal k).integralClosureIdeal ⊔
        Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 6) k)} =
      Ideal.span (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (example115SupGens r) (1 : k)) :=
  by
  have hspan_ic := (integralClosureIdeal_example115Ideal k).1
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 6) k) =
      MvPolynomial.monomial (example115SupGens 0) 1 := by
    rw [MvPolynomial.X]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [example115SupGens])
  refine le_antisymm (sup_le ?_ ?_) (Ideal.span_le.mpr ?_)
  · rw [hspan_ic, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 3))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 0))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 1))
    · exact MvPolynomial.monomial_one_mem_of_le
        (fun x ↦ by fin_cases x <;> simp [example115SupGens, example115ICGens])
        (Ideal.subset_span (Set.mem_range_self 2))
  · rw [Ideal.span_le]; rintro _ rfl
    rw [hX0]; exact Ideal.subset_span (Set.mem_range_self 0)
  · rintro _ ⟨r, rfl⟩
    fin_cases r
    · exact Ideal.mem_sup_right (hX0 ▸ Ideal.subset_span rfl)
    · exact Ideal.mem_sup_left (hspan_ic ▸ Ideal.subset_span ⟨7, rfl⟩)
    · exact Ideal.mem_sup_left (hspan_ic ▸ Ideal.subset_span ⟨8, rfl⟩)
    · exact Ideal.mem_sup_left (hspan_ic ▸ Ideal.subset_span ⟨1, rfl⟩)

private lemma polyReg_quotient_example115_ic_sup_X0 (k : Type) [Field k] :
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
      (isACIGeneratorTuple_example115Ideal k).isMonomialIdeal
    let hIC := Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
    let hsup := hIC.sup (Ideal.homogeneous_span _ _
      (by rintro _ rfl; exact ⟨1, TauCeti.X_mem_mvPolynomialGrade_one (Fin 6) k 0⟩))
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k
      ((example115Ideal k).integralClosureIdeal ⊔ Ideal.span {MvPolynomial.X 0}) hsup) =
      (7 : ℤ) := by
  intro hI hIC hsup
  let J := (example115Ideal k).integralClosureIdeal ⊔
    Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin 6) k)}
  have himg : (Set.range fun r : Fin 4 ↦ MvPolynomial.monomial (example115SupGens r) (1 : k)) =
      (fun α : Fin 6 →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range example115SupGens := by
    ext p; simp
  have hJ_mon : MvPolynomial.IsMonomialIdeal J := by
    change MvPolynomial.IsMonomialIdeal
      ((example115Ideal k).integralClosureIdeal ⊔ Ideal.span {MvPolynomial.X 0})
    rw [example115_ic_sup_X0, himg]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image _
  let v : Fin 4 → Fin 6 → ℕ :=
    ![![1, 0, 0, 0, 0, 0], ![0, 0, 4, 3, 0, 0], ![0, 0, 0, 0, 1, 2], ![0, 0, 2, 2, 1, 1]]
  have hv_anti : ∀ a b : Fin 4, a ≠ b → ∃ x : Fin 6, v b x < v a x := by decide
  have hanti : IsAntichain (· ≤ ·) (Set.range example115SupGens) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    obtain ⟨x, hx⟩ := hv_anti a b fun hab ↦ hne (congrArg example115SupGens hab)
    have ha_eq : example115SupGens a x = v a x := by
      fin_cases a <;> simp [example115SupGens, v]
    have hb_eq : example115SupGens b x = v b x := by
      fin_cases b <;> simp [example115SupGens, v]
    have hlex := hle x
    omega
  have hrange : Set.range example115SupGens = MvPolynomial.minimalMonomialExponents J :=
    (hJ_mon.eq_minimalMonomialExponents_iff (B := Set.range example115SupGens)).mpr
      ⟨hanti, (example115_ic_sup_X0 k).trans (congrArg Ideal.span himg)⟩
  have hfin : MvPolynomial.minimalMonomialFinset J =
      {example115SupGens 0, example115SupGens 1, example115SupGens 2, example115SupGens 3} := by
    ext α; rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hrange]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_range]
    refine ⟨fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr], ?_⟩
    rintro (rfl | rfl | rfl | rfl) <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have h3_not_dom : ¬ IsDominantIn (MvPolynomial.minimalMonomialFinset J : Set (Fin 6 →₀ ℕ))
      (example115SupGens 3) := by
    rintro ⟨x, hx_supp, hall⟩
    have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
      fin_cases x <;> simp [example115SupGens] at hx_supp ⊢
    rcases hx_cases with rfl | rfl | rfl | rfl
    · have hlt := hall (example115SupGens 1) (by rw [hfin]; simp)
        (vec_ne6 2 (by simp [example115SupGens]))
      simp [example115SupGens] at hlt
    · have hlt := hall (example115SupGens 1) (by rw [hfin]; simp)
        (vec_ne6 3 (by simp [example115SupGens]))
      simp [example115SupGens] at hlt
    · have hlt := hall (example115SupGens 2) (by rw [hfin]; simp)
        (vec_ne6 5 (by simp [example115SupGens]))
      simp [example115SupGens] at hlt
    · have hlt := hall (example115SupGens 2) (by rw [hfin]; simp)
        (vec_ne6 5 (by simp [example115SupGens]))
      simp [example115SupGens] at hlt
  have hsemi : IsSemidominantMonomialIdeal J := by
    rw [isSemidominantMonomialIdeal_iff, ← hrange]
    refine ⟨hJ_mon, example115SupGens 3, Set.mem_range_self 3,
      vec_ne6 2 (by simp [example115SupGens]), ?_, fun w hw hne ↦ ?_⟩
    · rwa [MvPolynomial.coe_minimalMonomialFinset, ← hrange] at h3_not_dom
    · obtain ⟨r, rfl⟩ := hw
      fin_cases r
      · refine ⟨0, by simp [example115SupGens], fun z ⟨s, hs⟩ hzs ↦ ?_⟩
        fin_cases s <;> [exact absurd hs.symm hzs; simp [← hs, example115SupGens];
          simp [← hs, example115SupGens]; simp [← hs, example115SupGens]]
      · refine ⟨2, by simp [example115SupGens], fun z ⟨s, hs⟩ hzs ↦ ?_⟩
        fin_cases s <;> [simp [← hs, example115SupGens]; exact absurd hs.symm hzs;
          simp [← hs, example115SupGens]; simp [← hs, example115SupGens]]
      · refine ⟨5, by simp [example115SupGens], fun z ⟨s, hs⟩ hzs ↦ ?_⟩
        fin_cases s <;> [simp [← hs, example115SupGens]; simp [← hs, example115SupGens];
          exact absurd hs.symm hzs; simp [← hs, example115SupGens]]
      · exact absurd rfl hne
  have h3_mem : example115SupGens 3 ∈ MvPolynomial.minimalMonomialFinset J := by
    rw [MvPolynomial.mem_minimalMonomialFinset_iff, ← hrange]; exact Set.mem_range_self 3
  have hsemi_reg := polyReg_quotient_of_isSemidominantMonomialIdeal hsemi h3_mem h3_not_dom
  let σ₁₃ : Finset (Fin 6 →₀ ℕ) := {example115SupGens 1, example115SupGens 3}
  have h13_ne : example115SupGens 1 ≠ example115SupGens 3 :=
    vec_ne6 2 (by simp [example115SupGens])
  have h03_ne : example115SupGens 0 ≠ example115SupGens 3 :=
    vec_ne6 0 (by simp [example115SupGens])
  have h23_ne : example115SupGens 2 ≠ example115SupGens 3 :=
    vec_ne6 5 (by simp [example115SupGens])
  have hσ₁₃_mem : σ₁₃ ∈ semidominantDominantSubsets J (example115SupGens 3) := by
    rw [mem_semidominantDominantSubsets_iff]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨fun α hα ↦ ?_, fun heq ↦ ?_⟩,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun α hα ↦ ?_⟩
    · rw [hfin]
      rcases Finset.mem_insert.mp hα with rfl | hα3
      · simp
      · rw [Finset.mem_singleton.mp hα3]; simp
    · have h0_in : example115SupGens 0 ∈ σ₁₃ := heq ▸ (by rw [hfin]; simp)
      rcases Finset.mem_insert.mp h0_in with h01 | h03
      · exact vec_ne6 0 (by simp [example115SupGens]) h01
      · exact h03_ne (Finset.mem_singleton.mp h03)
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hα) with rfl | hα3
      · refine ⟨2, by simp [example115SupGens], fun w hw hne ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw3
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.mp hw3]; simp [example115SupGens]
      · rw [Finset.mem_singleton.mp hα3]
        refine ⟨4, by simp [example115SupGens], fun w hw hne ↦ ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hw3
        · simp [example115SupGens]
        · rw [Finset.mem_singleton.mp hw3] at hne; exact absurd rfl hne
  have hσ₁₃_val : ((monomialLcm σ₁₃).degree : ℤ) - (σ₁₃.card : ℤ) = 7 := by
    have hcard : σ₁₃.card = 2 := Finset.card_pair h13_ne
    have hlcm : monomialLcm σ₁₃ = Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 1, 1] := by
      ext x; rw [monomialLcm_apply, Finset.sup_insert, Finset.sup_singleton]
      fin_cases x <;> simp [example115SupGens]
    have hdeg : (monomialLcm σ₁₃).degree = 9 := by
      rw [hlcm, degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
    omega
  have hsup_eq7 : (semidominantDominantSubsets J (example115SupGens 3)).sup'
      (semidominantDominantSubsets_nonempty hsemi h3_mem h3_not_dom)
      (fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ)) = 7 := by
    refine le_antisymm (Finset.sup'_le _ _ fun σ hσ ↦ ?_)
      (hσ₁₃_val ▸ Finset.le_sup' (f := fun σ ↦ ((monomialLcm σ).degree : ℤ) - (σ.card : ℤ))
        hσ₁₃_mem)
    obtain ⟨hσ_ssub, h3σ, hσ_dom⟩ := mem_semidominantDominantSubsets_iff.mp hσ
    have hσ_sub4 : ∀ α ∈ σ, α = example115SupGens 0 ∨ α = example115SupGens 1 ∨
        α = example115SupGens 2 ∨ α = example115SupGens 3 := fun α hα ↦ by
      have hmem := hσ_ssub.subset hα
      rw [hfin] at hmem
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hnot12 : ¬ (example115SupGens 1 ∈ σ ∧ example115SupGens 2 ∈ σ) := by
      rintro ⟨h1σ, h2σ⟩
      obtain ⟨x, hx_supp, hall⟩ := hσ_dom (example115SupGens 3) h3σ
      have hx_cases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
        fin_cases x <;> simp [example115SupGens] at hx_supp ⊢
      rcases hx_cases with rfl | rfl | rfl | rfl
      · exact absurd (hall _ h1σ h13_ne) (by simp [example115SupGens])
      · exact absurd (hall _ h1σ h13_ne) (by simp [example115SupGens])
      · exact absurd (hall _ h2σ h23_ne) (by simp [example115SupGens])
      · exact absurd (hall _ h2σ h23_ne) (by simp [example115SupGens])
    by_cases h1σ : example115SupGens 1 ∈ σ
    · have h2n : example115SupGens 2 ∉ σ := fun h2σ ↦ hnot12 ⟨h1σ, h2σ⟩
      let top1 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 4, 3, 1, 1]
      have hle_top1 : monomialLcm σ ≤ top1 := monomialLcm_le_iff.mpr fun α hα ↦ by
        rcases hσ_sub4 α hα with rfl | rfl | rfl | rfl
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top1]
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top1]
        · exact absurd hα h2n
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top1]
      have hdeg_top1 : top1.degree = 10 := by
        dsimp only [top1]; rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
      have hdeg_le : (monomialLcm σ).degree ≤ 10 := by
        have hle_deg : (monomialLcm σ).degree ≤ top1.degree := by
          obtain ⟨δ, hδ⟩ := exists_add_of_le hle_top1
          rw [hδ, Finsupp.degree_eq_weight_one, map_add]
          exact Nat.le_add_right _ _
        omega
      by_cases h0σ : example115SupGens 0 ∈ σ
      · have h01 : example115SupGens 0 ≠ example115SupGens 1 :=
          vec_ne6 0 (by simp [example115SupGens])
        have hsub3 : {example115SupGens 0, example115SupGens 1, example115SupGens 3} ⊆ σ :=
          Finset.insert_subset_iff.mpr ⟨h0σ, Finset.insert_subset_iff.mpr
            ⟨h1σ, Finset.singleton_subset_iff.mpr h3σ⟩⟩
        have hcard3 : 3 ≤ σ.card := by
          have hc := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem (by simp [h01, h03_ne]), Finset.card_pair h13_ne] at hc
          exact hc
        omega
      · let top13 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 1, 1]
        have hle_top13 : monomialLcm σ ≤ top13 := monomialLcm_le_iff.mpr fun α hα ↦ by
          rcases hσ_sub4 α hα with rfl | rfl | rfl | rfl
          · exact absurd hα h0σ
          · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top13]
          · exact absurd hα h2n
          · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top13]
        have hdeg_top13 : top13.degree = 9 := by
          dsimp only [top13]
          rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
        have hdeg13 : (monomialLcm σ).degree ≤ 9 := by
          have hle_deg : (monomialLcm σ).degree ≤ top13.degree := by
            obtain ⟨δ, hδ⟩ := exists_add_of_le hle_top13
            rw [hδ, Finsupp.degree_eq_weight_one, map_add]
            exact Nat.le_add_right _ _
          omega
        have hcard2 : 2 ≤ σ.card := by
          have hc := Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨h1σ, Finset.singleton_subset_iff.mpr h3σ⟩)
          rwa [Finset.card_pair h13_ne] at hc
        omega
    · let top023 : Fin 6 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![1, 0, 2, 2, 1, 2]
      have hle_top023 : monomialLcm σ ≤ top023 := monomialLcm_le_iff.mpr fun α hα ↦ by
        rcases hσ_sub4 α hα with rfl | rfl | rfl | rfl
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top023]
        · exact absurd hα h1σ
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top023]
        · exact fun x ↦ by fin_cases x <;> simp [example115SupGens, top023]
      have hdeg_top023 : top023.degree = 8 := by
        dsimp only [top023]
        rw [degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
      have hdeg023 : (monomialLcm σ).degree ≤ 8 := by
        have hle_deg : (monomialLcm σ).degree ≤ top023.degree := by
          obtain ⟨δ, hδ⟩ := exists_add_of_le hle_top023
          rw [hδ, Finsupp.degree_eq_weight_one, map_add]
          exact Nat.le_add_right _ _
        omega
      have hcard1 : 1 ≤ σ.card := Finset.card_pos.mpr ⟨example115SupGens 3, h3σ⟩
      omega
  change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k J _) = _ at hsemi_reg ⊢
  rw [hsup_eq7] at hsemi_reg
  let _ : Module.Finite (MvPolynomial (Fin 6) k) (TauCeti.quotientIdealObj (Fin 6) k J hsup) :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ J))
  let hJ_hom := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k hsemi.isMonomialIdeal
  let _ : Module.Finite (MvPolynomial (Fin 6) k) (TauCeti.quotientIdealObj (Fin 6) k J hJ_hom) :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ J))
  exact (TauCeti.polyReg_of_iso (quotientIdealObj_eq_iso rfl hsup hJ_hom)).trans hsemi_reg

/-- **Example 1.15:** over any field `k` in `Type`, `example115Ideal k` satisfies `reg(R/I) = 9`,
`reg(I) = 10`, `reg(R/Ī) = 7`, `reg(Ī) = 8`, and
`Ideal.HasKuronyaPintyeProperty (example115Ideal k)`. -/
theorem example115_regularities (k : Type) [Field k] :
    let hI := TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 6) k
      (isACIGeneratorTuple_example115Ideal k).isMonomialIdeal
    let hIC := Ideal.isHomogeneous_integralClosureIdeal_mvPolynomialGrade hI
    TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k (example115Ideal k) hI) = (9 : ℤ) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k) hI) = (10 : ℤ) ∧
      TauCeti.polyReg
        (TauCeti.quotientIdealObj (Fin 6) k (example115Ideal k).integralClosureIdeal hIC) =
        (7 : ℤ) ∧
      TauCeti.polyReg
        (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k).integralClosureIdeal hIC) = (8 : ℤ) ∧
      Ideal.HasKuronyaPintyeProperty (example115Ideal k) := by
  intro hI hIC
  have hu := isACIGeneratorTuple_example115Ideal k
  have hm := isMinimalLcmDivisibleACITuple_example115Ideal
  have hreg_I_pair := polyReg_ofIdeal_of_aci_minimalLcm hI hu hm
  have hreg_q_pair := polyReg_quotient_of_aci_minimalLcm hI hu hm
  have hc0 : example115Tuple (0 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![3, 2, 0, 0, 0, 0] := rfl
  have hc1 : example115Tuple (1 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 4, 3, 0, 0] := rfl
  have hc2 : example115Tuple (2 : Fin 3).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 1, 2] := rfl
  have hcl : example115Tuple (Fin.last 3) =
      Finsupp.equivFunOnFinite.symm ![2, 0, 2, 0, 0, 0] := rfl
  have hdeg_sum : (∑ i : Fin 3, (example115Tuple i.castSucc).degree : ℤ) = 15 := by
    rw [Fin.sum_univ_three]
    change (((example115Tuple (0 : Fin 3).castSucc).degree +
      (example115Tuple (1 : Fin 3).castSucc).degree +
      (example115Tuple (2 : Fin 3).castSucc).degree : ℕ) : ℤ) = 15
    rw [hc0, hc1, hc2, degree_equivFunOnFinite_symm6, degree_equivFunOnFinite_symm6,
      degree_equivFunOnFinite_symm6]
    simp only [Fin.sum_univ_six]; decide
  let S : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 ↦ j.1 < 2
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  have hmin_val : (S.inf' hS fun j ↦
      ((example115Tuple j.castSucc -
        monomialGcd (example115Tuple j.castSucc) (example115Tuple (Fin.last 3))).degree : ℤ)) =
      3 := by
    refine le_antisymm ?_ (Finset.le_inf' hS _ fun j hj ↦ ?_)
    · refine (Finset.inf'_le (f := fun j : Fin 3 ↦ ((example115Tuple j.castSucc -
        monomialGcd (example115Tuple j.castSucc) (example115Tuple (Fin.last 3))).degree : ℤ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 3), by decide⟩)).trans_eq ?_
      rw [hc0, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm6]; decide
    · have hj2 : j.1 < 2 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · change 3 ≤ (((example115Tuple (0 : Fin 3).castSucc - monomialGcd
          (example115Tuple (0 : Fin 3).castSucc) (example115Tuple (Fin.last 3))).degree : ℤ))
        rw [hc0, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm6]; decide
      · change 3 ≤ (((example115Tuple (1 : Fin 3).castSucc - monomialGcd
          (example115Tuple (1 : Fin 3).castSucc) (example115Tuple (Fin.last 3))).degree : ℤ))
        rw [hc1, hcl, degree_sub_monomialGcd_equivFunOnFinite_symm6]; decide
      · exact absurd hj2 (by decide)
  have hreg_q : TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin 6) k (example115Ideal k) hI) = (9 : ℤ) := by
    have h2 := hreg_q_pair.2
    change TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k (example115Ideal k) hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hreg_I : TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k) hI) = (10 : ℤ) := by
    have h2 := hreg_I_pair.2
    change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k) hI) = _ at h2
    rw [hdeg_sum, hmin_val] at h2
    exact h2.trans (congrArg (fun z : ℤ ↦ (z : WithBot ℤ)) (by norm_num))
  have hX0 := TauCeti.X_mem_mvPolynomialGrade_one (Fin 6) k 0
  let SC := TauCeti.colonShortComplex hX0 hIC
  have hSC_exact := TauCeti.colonShortComplex_shortExact hX0 hIC
  let _ : Module.Finite (MvPolynomial (Fin 6) k) SC.X₁ :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ _))
  let _ : Module.Finite (MvPolynomial (Fin 6) k) SC.X₂ :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ _))
  let _ : Module.Finite (MvPolynomial (Fin 6) k) SC.X₃ :=
    inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (MvPolynomial (Fin 6) k ⧸ _))
  have hcol_le := polyReg_quotient_example115_ic_colon_X0_le k
  dsimp only at hcol_le
  have hsup_eq := polyReg_quotient_example115_ic_sup_X0 k
  dsimp only at hsup_eq
  have hX1_le : TauCeti.polyReg SC.X₁ ≤ TauCeti.polyReg SC.X₃ := by
    change TauCeti.polyReg ((TauCeti.quotientIdealObj (Fin 6) k _ _).shiftObj 1) ≤
      TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k _ _)
    rw [TauCeti.polyReg_shiftObj, hsup_eq]
    cases hq : TauCeti.polyReg (TauCeti.quotientIdealObj (Fin 6) k
        ((example115Ideal k).integralClosureIdeal.colon
          ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 6) k))) _) with
    | bot => exact bot_le
    | coe a =>
        rw [hq, WithBot.coe_le_coe] at hcol_le
        rw [← WithBot.coe_add, WithBot.coe_le_coe]
        omega
  have hIC_q : TauCeti.polyReg
      (TauCeti.quotientIdealObj (Fin 6) k (example115Ideal k).integralClosureIdeal hIC) = (7 : ℤ) :=
    (TauCeti.polyReg_X₂_eq_X₃_of_X₁_le hSC_exact hX1_le).trans hsup_eq
  have hIC_bot : (example115Ideal k).integralClosureIdeal ≠ ⊥ :=
    integralClosureIdeal_ne_bot hu.ne_bot
  have hIC_top : (example115Ideal k).integralClosureIdeal ≠ ⊤ :=
    integralClosureIdeal_ne_top hu.ne_top
  have hIC_I : TauCeti.polyReg
      (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k).integralClosureIdeal hIC) = (8 : ℤ) := by
    have hadd := TauCeti.polyReg_quotientIdealObj_add_one hIC hIC_bot hIC_top
    rw [hIC_q] at hadd
    exact hadd.symm
  have hkp : Ideal.HasKuronyaPintyeProperty (example115Ideal k) := by
    rw [Ideal.hasKuronyaPintyeProperty_iff]
    intro hI'
    let _ : Module.Finite (MvPolynomial (Fin 6) k)
        (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k) hI) :=
      inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (example115Ideal k))
    let _ : Module.Finite (MvPolynomial (Fin 6) k)
        (TauCeti.ofIdealObj (Fin 6) k (example115Ideal k) hI') :=
      inferInstanceAs (Module.Finite (MvPolynomial (Fin 6) k) (example115Ideal k))
    rw [hIC_I, hreg_I]
    decide
  exact ⟨hreg_q, hreg_I, hIC_q, hIC_I, hkp⟩

/-- **Erratum witness for Example 1.15 (`Manuscript.tex` line 342):**
`σ₁ = {x₁² x₃², x₃⁴ x₄³, x₅ x₆²}` has `deg(lcm σ₁) = 12` (not `14`), `σ₂ = {x₁³ x₂², x₅ x₆²,
x₁² x₃²}` has `deg(lcm σ₂) = 10`, and `τ` from line 341 has `deg(lcm τ) = 13` with
`¬ (lcm τ ≤ lcm σ₁)` and `¬ (lcm τ ≤ lcm σ₂)`. -/
theorem example115_line342_erratum :
    let σ₁ : Finset (Fin 6 →₀ ℕ) :=
      {example115Tuple 3, example115Tuple 1, example115Tuple 2}
    let σ₂ : Finset (Fin 6 →₀ ℕ) :=
      {example115Tuple 0, example115Tuple 2, example115Tuple 3}
    let τ : Finset (Fin 6 →₀ ℕ) :=
      {example115ICGens 0, example115ICGens 1, example115ICGens 2, example115ICGens 3,
       example115ICGens 4, example115ICGens 5, example115ICGens 7}
    (monomialLcm σ₁).degree = 12 ∧
      (monomialLcm σ₂).degree = 10 ∧
      (monomialLcm τ).degree = 13 ∧
      ¬ (monomialLcm τ ≤ monomialLcm σ₁) ∧
      ¬ (monomialLcm τ ≤ monomialLcm σ₂) := by
  intro σ₁ σ₂ τ
  have hlcm1 : monomialLcm σ₁ = Finsupp.equivFunOnFinite.symm ![2, 0, 4, 3, 1, 2] := by
    ext x; simp only [σ₁, monomialLcm_insert, monomialLcm_singleton, Finsupp.sup_apply]
    fin_cases x <;> simp [example115Tuple]
  have hlcm2 : monomialLcm σ₂ = Finsupp.equivFunOnFinite.symm ![3, 2, 2, 0, 1, 2] := by
    ext x; simp only [σ₂, monomialLcm_insert, monomialLcm_singleton, Finsupp.sup_apply]
    fin_cases x <;> simp [example115Tuple]
  have hlcmt : monomialLcm τ = Finsupp.equivFunOnFinite.symm ![3, 1, 4, 3, 1, 1] := by
    ext x; simp only [τ, monomialLcm_insert, monomialLcm_singleton, Finsupp.sup_apply]
    fin_cases x <;> simp [example115ICGens]
  have hd1 : (monomialLcm σ₁).degree = 12 := by
    rw [hlcm1, degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
  have hd2 : (monomialLcm σ₂).degree = 10 := by
    rw [hlcm2, degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
  have hdt : (monomialLcm τ).degree = 13 := by
    rw [hlcmt, degree_equivFunOnFinite_symm6]; simp only [Fin.sum_univ_six]; decide
  have hn1 : ¬ (monomialLcm τ ≤ monomialLcm σ₁) := fun hle ↦ by
    have h0 := hle 0
    rw [hlcmt, hlcm1] at h0
    simp at h0
  have hn2 : ¬ (monomialLcm τ ≤ monomialLcm σ₂) := fun hle ↦ by
    have h2 := hle 2
    rw [hlcmt, hlcm2] at h2
    simp at h2
  exact ⟨hd1, hd2, hdt, hn1, hn2⟩

end Example115RegularitiesAndErratum

end Papers.arxiv_2606_08009
