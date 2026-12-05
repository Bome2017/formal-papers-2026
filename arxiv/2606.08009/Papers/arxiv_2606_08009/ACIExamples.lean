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

public import Papers.arxiv_2606_08009.ACIRegularity

/-!
# Examples 1.7 and 1.8: Explicit Ten-Variable ACI Regularity Computations

Over `k[x_1, ..., x_{10}]` (`Fin 10`), this module verifies Examples 1.7 and 1.8 of
`arXiv:2606.08009`, exhibiting both a semidominant ACI monomial ideal (`q = 5`, `s = 3`,
`reg = 32`) and a dominant ACI monomial ideal (`q = 5`, `h = 3`, `reg = 39`) satisfying the
hypotheses of Theorem 1.6.

## Main declarations

- `Papers.arxiv_2606_08009.example17Tuple`,
  `Papers.arxiv_2606_08009.example17Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_example17Ideal`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_example17Ideal`: Example 1.7 (`reg = 32`).
- `Papers.arxiv_2606_08009.example18Tuple`,
  `Papers.arxiv_2606_08009.example18Ideal`,
  `Papers.arxiv_2606_08009.isACIGeneratorTuple_example18Ideal`,
  `Papers.arxiv_2606_08009.polyReg_ofIdeal_example18Ideal`: Example 1.8 (`reg = 39`).

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
Examples 1.7–1.8, lines 213–249).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators

section Examples17And18
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma finset_sup_apply10 {ι : Type*} (s : Finset ι) (f : ι → Fin 10 →₀ ℕ) (v : Fin 10) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

private lemma degree_equivFunOnFinite_symm10 (f : Fin 10 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f).degree = ∑ i : Fin 10, f i := by
  simp [Finsupp.degree_eq_sum]

private lemma degree_monomialGcd_equivFunOnFinite_symm10 (f g : Fin 10 → ℕ) :
    (monomialGcd (Finsupp.equivFunOnFinite.symm f)
      (Finsupp.equivFunOnFinite.symm g)).degree = ∑ i : Fin 10, min (f i) (g i) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

private lemma degree_sub_monomialGcd_equivFunOnFinite_symm10 (f g : Fin 10 → ℕ) :
    (Finsupp.equivFunOnFinite.symm f -
      monomialGcd (Finsupp.equivFunOnFinite.symm f)
        (Finsupp.equivFunOnFinite.symm g)).degree =
      ∑ i : Fin 10, (f i - min (f i) (g i)) := by
  simp [Finsupp.degree_eq_sum, monomialGcd_apply]

private lemma vec_ne10 {a b : Fin 10 →₀ ℕ} (x : Fin 10) (h : a x ≠ b x) : a ≠ b :=
  fun heq ↦ h (congrArg (fun f : Fin 10 →₀ ℕ ↦ f x) heq)

private lemma vec_not_le10 {a b : Fin 10 →₀ ℕ} (x : Fin 10) (h : b x < a x) : ¬ (a ≤ b) :=
  fun hab ↦ Nat.not_le_of_gt h (hab x)

private lemma disjoint_support10 {a b : Fin 10 →₀ ℕ} (h : ∀ x : Fin 10, a x = 0 ∨ b x = 0) :
    Disjoint a.support b.support :=
  Finset.disjoint_left.mpr fun x hxa hxb ↦
    (h x).elim (Finsupp.mem_support_iff.mp hxa) (Finsupp.mem_support_iff.mp hxb)

private noncomputable def tenVarTuple (a0 a2 a5 : ℕ) : Fin 6 → Fin 10 →₀ ℕ :=
  ![Finsupp.equivFunOnFinite.symm ![5, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 6, 3, 3, 0, 0, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 7, 2, 0, 0, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 5, 4, 0],
    Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
    Finsupp.equivFunOnFinite.symm ![a0, 0, a2, 0, 0, a5, 0, 0, 0, 0]]

private noncomputable def tenVarIdeal (k : Type*) [CommSemiring k] (a0 a2 a5 : ℕ) :
    Ideal (MvPolynomial (Fin 10) k) :=
  Ideal.span
    {MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 4,
     MvPolynomial.X 2 ^ 6 * MvPolynomial.X 3 ^ 3 * MvPolynomial.X 4 ^ 3,
     MvPolynomial.X 5 ^ 7 * MvPolynomial.X 6 ^ 2,
     MvPolynomial.X 7 ^ 5 * MvPolynomial.X 8 ^ 4,
     MvPolynomial.X 9 ^ 3,
     MvPolynomial.X 0 ^ a0 * MvPolynomial.X 2 ^ a2 * MvPolynomial.X 5 ^ a5}

private lemma tenVarIdeal_eq_span_range (k : Type*) [CommSemiring k] (a0 a2 a5 : ℕ) :
    tenVarIdeal k a0 a2 a5 =
      Ideal.span (Set.range fun r : Fin 6 ↦
        MvPolynomial.monomial (tenVarTuple a0 a2 a5 r) (1 : k)) := by
  have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin 10) k) ^ 5 * MvPolynomial.X 1 ^ 4 =
      MvPolynomial.monomial (tenVarTuple a0 a2 a5 0) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  have h1 : (MvPolynomial.X 2 : MvPolynomial (Fin 10) k) ^ 6 * MvPolynomial.X 3 ^ 3 *
        MvPolynomial.X 4 ^ 3 = MvPolynomial.monomial (tenVarTuple a0 a2 a5 1) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  have h2 : (MvPolynomial.X 5 : MvPolynomial (Fin 10) k) ^ 7 * MvPolynomial.X 6 ^ 2 =
      MvPolynomial.monomial (tenVarTuple a0 a2 a5 2) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  have h3 : (MvPolynomial.X 7 : MvPolynomial (Fin 10) k) ^ 5 * MvPolynomial.X 8 ^ 4 =
      MvPolynomial.monomial (tenVarTuple a0 a2 a5 3) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  have h4 : (MvPolynomial.X 9 : MvPolynomial (Fin 10) k) ^ 3 =
      MvPolynomial.monomial (tenVarTuple a0 a2 a5 4) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  have h5 : (MvPolynomial.X 0 : MvPolynomial (Fin 10) k) ^ a0 * MvPolynomial.X 2 ^ a2 *
        MvPolynomial.X 5 ^ a5 = MvPolynomial.monomial (tenVarTuple a0 a2 a5 5) (1 : k) := by
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : k))
      (Finsupp.ext fun x ↦ by fin_cases x <;> simp [tenVarTuple])
  rw [tenVarIdeal, h0, h1, h2, h3, h4, h5]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  refine ⟨?_, fun ⟨r, hr⟩ ↦ by fin_cases r <;> simp [← hr]⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩; exact ⟨5, rfl⟩]

private lemma isACIGeneratorTuple_tenVar (k : Type*) [CommRing k] [Nontrivial k]
    {a0 a2 a5 : ℕ} (ha0 : 1 ≤ a0) (ha2 : 1 ≤ a2) (_ : 1 ≤ a5) :
    IsACIGeneratorTuple k (tenVarIdeal k a0 a2 a5) (tenVarTuple a0 a2 a5) := by
  have hu0 : ∀ i : Fin 5, tenVarTuple a0 a2 a5 i.castSucc ≠ 0 := fun i ↦ by
    fin_cases i <;>
      [exact vec_ne10 0 (by simp [tenVarTuple]);
       exact vec_ne10 2 (by simp [tenVarTuple]);
       exact vec_ne10 5 (by simp [tenVarTuple]);
       exact vec_ne10 7 (by simp [tenVarTuple]);
       exact vec_ne10 9 (by simp [tenVarTuple])]
  have hdisj : Pairwise fun i j : Fin 5 ↦
      Disjoint (tenVarTuple a0 a2 a5 i.castSucc).support
        (tenVarTuple a0 a2 a5 j.castSucc).support :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij
              | exact disjoint_support10 fun x ↦ by fin_cases x <;> simp [tenVarTuple]
  have hlast_nle : ∀ i : Fin 5,
      ¬ (tenVarTuple a0 a2 a5 (Fin.last 5) ≤ tenVarTuple a0 a2 a5 i.castSucc) := fun i ↦ by
    fin_cases i
    · exact vec_not_le10 2 (by simpa [tenVarTuple] using Nat.lt_of_lt_of_le Nat.zero_lt_one ha2)
    · exact vec_not_le10 0 (by simpa [tenVarTuple] using Nat.lt_of_lt_of_le Nat.zero_lt_one ha0)
    · exact vec_not_le10 0 (by simpa [tenVarTuple] using Nat.lt_of_lt_of_le Nat.zero_lt_one ha0)
    · exact vec_not_le10 0 (by simpa [tenVarTuple] using Nat.lt_of_lt_of_le Nat.zero_lt_one ha0)
    · exact vec_not_le10 0 (by simpa [tenVarTuple] using Nat.lt_of_lt_of_le Nat.zero_lt_one ha0)
  have hcast_nle : ∀ i : Fin 5,
      ¬ (tenVarTuple a0 a2 a5 i.castSucc ≤ tenVarTuple a0 a2 a5 (Fin.last 5)) := fun i ↦ by
    fin_cases i
    · exact vec_not_le10 1 (by simp [tenVarTuple])
    · exact vec_not_le10 3 (by simp [tenVarTuple])
    · exact vec_not_le10 6 (by simp [tenVarTuple])
    · exact vec_not_le10 7 (by simp [tenVarTuple])
    · exact vec_not_le10 9 (by simp [tenVarTuple])
  have hcast_inj : Function.Injective (tenVarTuple a0 a2 a5 ∘ Fin.castSucc) :=
    injective_of_ne_zero_of_pairwise_disjoint_support
      (u := tenVarTuple a0 a2 a5 ∘ Fin.castSucc) hu0 hdisj
  have hcast_anti : IsAntichain (· ≤ ·) (Set.range (tenVarTuple a0 a2 a5 ∘ Fin.castSucc)) :=
    isAntichain_range_of_ne_zero_of_pairwise_disjoint_support
      (u := tenVarTuple a0 a2 a5 ∘ Fin.castSucc) hu0 hdisj
  have hinj : Function.Injective (tenVarTuple a0 a2 a5) := fun a b hab ↦ by
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact congrArg Fin.castSucc (hcast_inj hab)
    · exact False.elim (hlast_nle i hab.symm.le)
    · exact False.elim (hlast_nle j hab.le)
    · rfl
  have hanti : IsAntichain (· ≤ ·) (Set.range (tenVarTuple a0 a2 a5)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne hle
    rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
    · exact hcast_anti (Set.mem_range_self i) (Set.mem_range_self j) hne hle
    · exact hcast_nle i hle
    · exact hlast_nle j hle
    · exact hne rfl
  have himg : (Set.range fun r : Fin 6 ↦
        MvPolynomial.monomial (tenVarTuple a0 a2 a5 r) (1 : k)) =
      (fun α : Fin 10 →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) ''
        Set.range (tenVarTuple a0 a2 a5) := by ext p; simp
  have hI : MvPolynomial.IsMonomialIdeal (tenVarIdeal k a0 a2 a5) := by
    rw [tenVarIdeal_eq_span_range k a0 a2 a5, himg]
    exact MvPolynomial.isMonomialIdeal_span_monomial_image (R := k) _
  have hrange : Set.range (tenVarTuple a0 a2 a5) =
      MvPolynomial.minimalMonomialExponents (tenVarIdeal k a0 a2 a5) :=
    (hI.eq_minimalMonomialExponents_iff (B := Set.range (tenVarTuple a0 a2 a5))).mpr
      ⟨hanti, (tenVarIdeal_eq_span_range k a0 a2 a5).trans (congrArg Ideal.span himg)⟩
  exact IsACIGeneratorTuple.of_pos (by omega) hI hinj hrange
    (isRegular_monomial_ofFn_iff.mpr ⟨hu0, hdisj⟩)

/-- Generator exponent tuple in `Fin 10 →₀ ℕ` for Example 1.7 (`q = 5, s = 3`). -/
noncomputable def example17Tuple : Fin 6 → Fin 10 →₀ ℕ := tenVarTuple 3 4 2

lemma example17Tuple_def :
    example17Tuple =
      ![Finsupp.equivFunOnFinite.symm ![5, 4, 0, 0, 0, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 6, 3, 3, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 7, 2, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 5, 4, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
        Finsupp.equivFunOnFinite.symm ![3, 0, 4, 0, 0, 2, 0, 0, 0, 0]] := by
  unfold example17Tuple tenVarTuple; rfl

/-- Ten-variable semidominant ACI monomial ideal of Example 1.7:
`(x_1^5 x_2^4, x_3^6 x_4^3 x_5^3, x_6^7 x_7^2, x_8^5 x_9^4, x_{10}^3, x_1^3 x_3^4 x_6^2)`. -/
noncomputable def example17Ideal (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 10) k) :=
  tenVarIdeal k 3 4 2

lemma example17Ideal_def (k : Type*) [CommSemiring k] :
    example17Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 4,
       MvPolynomial.X 2 ^ 6 * MvPolynomial.X 3 ^ 3 * MvPolynomial.X 4 ^ 3,
       MvPolynomial.X 5 ^ 7 * MvPolynomial.X 6 ^ 2,
       MvPolynomial.X 7 ^ 5 * MvPolynomial.X 8 ^ 4,
       MvPolynomial.X 9 ^ 3,
       MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 4 * MvPolynomial.X 5 ^ 2} := by
  unfold example17Ideal tenVarIdeal; rfl

/-- Over any nontrivial commutative ring `k`, `example17Tuple` is an ACI generator tuple for
`example17Ideal k`. -/
theorem isACIGeneratorTuple_example17Ideal (k : Type*) [CommRing k] [Nontrivial k] :
    IsACIGeneratorTuple k (example17Ideal k) example17Tuple :=
  isACIGeneratorTuple_tenVar k (by omega) (by omega) (by omega)

/-- **Example 1.7:** over any field `k` in `Type`, `example17Ideal k` is a semidominant ACI
monomial ideal with `q = 5`, `s = 3`, and `polyReg (example17Ideal k) = 32`. -/
theorem polyReg_ofIdeal_example17Ideal (k : Type) [Field k] :
    let hI := (isACIGeneratorTuple_example17Ideal k).isMonomialIdeal
    IsACIGeneratorTuple k (example17Ideal k) example17Tuple ∧
      IsMinimalLcmDivisibleACITuple example17Tuple 3 ∧
      IsSemidominantMonomialIdeal (example17Ideal k) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) k (example17Ideal k)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 10) k hI)) = (32 : ℤ) := by
  have hu := isACIGeneratorTuple_example17Ideal k
  have hm : IsMinimalLcmDivisibleACITuple example17Tuple 3 := by
    rw [isMinimalLcmDivisibleACITuple_iff_sup hu.injective]
    refine ⟨by omega, by omega, ?_, fun T hTF hTle ↦ ?_⟩
    · intro x
      have hF : (Finset.univ.filter fun i : Fin 5 ↦ i.1 < 3) = {0, 1, 2} := by decide
      rw [finset_sup_apply10, hF]
      simp only [Finset.sup_insert, Finset.sup_singleton, Function.comp_apply,
        example17Tuple, tenVarTuple]
      fin_cases x <;> simp
    · let F : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ i.1 < 3
      obtain ⟨i, hiF, hiT⟩ := Finset.exists_of_ssubset hTF
      have hi3 : i.1 < 3 := (Finset.mem_filter.mp hiF).2
      have hfail : ∀ x : Fin 10, x ∈ (example17Tuple i.castSucc).support →
          0 < example17Tuple (Fin.last 5) x → False := fun x hxi hx5 ↦ by
        have hTx0 : (T.sup (example17Tuple ∘ Fin.castSucc)) x = 0 := by
          rw [finset_sup_apply10]
          refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hjT ↦ ?_)
          have hji : j ≠ i := fun h ↦ hiT (h ▸ hjT)
          exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
            (Finset.disjoint_right.mp (hu.pairwise_disjoint_support hji) hxi))
        have hle := (hTle x).trans_eq hTx0
        omega
      fin_cases i
      · exact hfail 0 (by simp [example17Tuple, tenVarTuple])
          (by simp [example17Tuple, tenVarTuple])
      · exact hfail 2 (by simp [example17Tuple, tenVarTuple])
          (by simp [example17Tuple, tenVarTuple])
      · exact hfail 5 (by simp [example17Tuple, tenVarTuple])
          (by simp [example17Tuple, tenVarTuple])
      · exact absurd hi3 (by decide)
      · exact absurd hi3 (by decide)
  have hsemi := hu.isSemidominantMonomialIdeal_of_minimalLcm hm
  have hreg := (polyReg_ofIdeal_of_aci_minimalLcm
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 10) k hu.isMonomialIdeal) hu hm).2
  have h0 : example17Tuple (0 : Fin 5).castSucc =
      Finsupp.equivFunOnFinite.symm ![5, 4, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have h1 : example17Tuple (1 : Fin 5).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 6, 3, 3, 0, 0, 0, 0, 0] := rfl
  have h2 : example17Tuple (2 : Fin 5).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 7, 2, 0, 0, 0] := rfl
  have h3 : example17Tuple (3 : Fin 5).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 5, 4, 0] := rfl
  have h4 : example17Tuple (4 : Fin 5).castSucc =
      Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3] := rfl
  have hl : example17Tuple (Fin.last 5) =
      Finsupp.equivFunOnFinite.symm ![3, 0, 4, 0, 0, 2, 0, 0, 0, 0] := rfl
  have hdeg_sum : (∑ i : Fin 5, (example17Tuple i.castSucc).degree : ℤ) = 42 := by
    rw [Fin.sum_univ_five]
    change (((example17Tuple (0 : Fin 5).castSucc).degree +
      (example17Tuple (1 : Fin 5).castSucc).degree +
      (example17Tuple (2 : Fin 5).castSucc).degree +
      (example17Tuple (3 : Fin 5).castSucc).degree +
      (example17Tuple (4 : Fin 5).castSucc).degree : ℕ) : ℤ) = 42
    rw [h0, h1, h2, h3, h4, degree_equivFunOnFinite_symm10, degree_equivFunOnFinite_symm10,
      degree_equivFunOnFinite_symm10, degree_equivFunOnFinite_symm10,
      degree_equivFunOnFinite_symm10]
    decide
  let S : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ j.1 < 3
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  have hmin_val : (S.inf' hS fun j ↦
      ((example17Tuple j.castSucc -
        monomialGcd (example17Tuple j.castSucc) (example17Tuple (Fin.last 5))).degree : ℤ)) =
      6 := by
    refine le_antisymm ?_ (Finset.le_inf' hS _ fun j hj ↦ ?_)
    · refine (Finset.inf'_le (f := fun j : Fin 5 ↦ ((example17Tuple j.castSucc -
        monomialGcd (example17Tuple j.castSucc) (example17Tuple (Fin.last 5))).degree : ℤ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (0 : Fin 5), by decide⟩)).trans_eq ?_
      rw [h0, hl, degree_sub_monomialGcd_equivFunOnFinite_symm10]
      decide
    · have hj3 : j.1 < 3 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · change 6 ≤ (((example17Tuple (0 : Fin 5).castSucc - monomialGcd
          (example17Tuple (0 : Fin 5).castSucc) (example17Tuple (Fin.last 5))).degree : ℤ))
        rw [h0, hl, degree_sub_monomialGcd_equivFunOnFinite_symm10]; decide
      · change 6 ≤ (((example17Tuple (1 : Fin 5).castSucc - monomialGcd
          (example17Tuple (1 : Fin 5).castSucc) (example17Tuple (Fin.last 5))).degree : ℤ))
        rw [h1, hl, degree_sub_monomialGcd_equivFunOnFinite_symm10]; decide
      · change 6 ≤ (((example17Tuple (2 : Fin 5).castSucc - monomialGcd
          (example17Tuple (2 : Fin 5).castSucc) (example17Tuple (Fin.last 5))).degree : ℤ))
        rw [h2, hl, degree_sub_monomialGcd_equivFunOnFinite_symm10]; decide
      · exact absurd hj3 (by decide)
      · exact absurd hj3 (by decide)
  change TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) k (example17Ideal k) _) = _ at hreg
  rw [hdeg_sum, hmin_val] at hreg
  exact ⟨hu, hm, hsemi, hreg⟩

/-- Generator exponent tuple in `Fin 10 →₀ ℕ` for Example 1.8 (dominant ACI, `q = 5, h = 3`). -/
noncomputable def example18Tuple : Fin 6 → Fin 10 →₀ ℕ := tenVarTuple 6 7 2

lemma example18Tuple_def :
    example18Tuple =
      ![Finsupp.equivFunOnFinite.symm ![5, 4, 0, 0, 0, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 6, 3, 3, 0, 0, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 7, 2, 0, 0, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 5, 4, 0],
        Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
        Finsupp.equivFunOnFinite.symm ![6, 0, 7, 0, 0, 2, 0, 0, 0, 0]] := by
  unfold example18Tuple tenVarTuple; rfl

/-- Ten-variable dominant ACI monomial ideal of Example 1.8:
`(x_1^5 x_2^4, x_3^6 x_4^3 x_5^3, x_6^7 x_7^2, x_8^5 x_9^4, x_{10}^3, x_1^6 x_3^7 x_6^2)`. -/
noncomputable def example18Ideal (k : Type*) [CommSemiring k] : Ideal (MvPolynomial (Fin 10) k) :=
  tenVarIdeal k 6 7 2

lemma example18Ideal_def (k : Type*) [CommSemiring k] :
    example18Ideal k = Ideal.span
      {MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 4,
       MvPolynomial.X 2 ^ 6 * MvPolynomial.X 3 ^ 3 * MvPolynomial.X 4 ^ 3,
       MvPolynomial.X 5 ^ 7 * MvPolynomial.X 6 ^ 2,
       MvPolynomial.X 7 ^ 5 * MvPolynomial.X 8 ^ 4,
       MvPolynomial.X 9 ^ 3,
       MvPolynomial.X 0 ^ 6 * MvPolynomial.X 2 ^ 7 * MvPolynomial.X 5 ^ 2} := by
  unfold example18Ideal tenVarIdeal; rfl

/-- Over any nontrivial commutative ring `k`, `example18Tuple` is an ACI generator tuple for
`example18Ideal k`. -/
theorem isACIGeneratorTuple_example18Ideal (k : Type*) [CommRing k] [Nontrivial k] :
    IsACIGeneratorTuple k (example18Ideal k) example18Tuple :=
  isACIGeneratorTuple_tenVar k (by omega) (by omega) (by omega)

/-- **Example 1.8:** over any field `k` in `Type`, `example18Ideal k` is a dominant ACI monomial
ideal with `q = 5`, `h = 3`, and `polyReg (example18Ideal k) = 39`. -/
theorem polyReg_ofIdeal_example18Ideal (k : Type) [Field k] :
    let hI := (isACIGeneratorTuple_example18Ideal k).isMonomialIdeal
    IsACIGeneratorTuple k (example18Ideal k) example18Tuple ∧
      IsDominantMonomialIdeal (example18Ideal k) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Fin 10) k (example18Ideal k)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 10) k hI)) = (39 : ℤ) := by
  have hu := isACIGeneratorTuple_example18Ideal k
  have hnot : ¬ (example18Tuple (Fin.last 5) ≤ Finset.univ.sup (example18Tuple ∘ Fin.castSucc)) :=
    fun hle ↦ by
      have h0 := hle 0
      rw [finset_sup_apply10] at h0
      have hle5 : (Finset.univ.sup fun i : Fin 5 ↦ (example18Tuple ∘ Fin.castSucc) i 0) ≤ 5 :=
        Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [example18Tuple, tenVarTuple]
      have h6 : example18Tuple (Fin.last 5) 0 = 6 := by simp [example18Tuple, tenVarTuple]
      omega
  have hdom := hu.isDominantMonomialIdeal_of_not_le_sup hnot
  have hreg := polyReg_ofIdeal_of_aci_not_le_sup_cutoff
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin 10) k hu.isMonomialIdeal) hu hnot
    (h := 3) (by omega) (by omega)
    (fun i hi ↦ by
      fin_cases i
      · exact Finset.not_disjoint_iff.mpr
          ⟨0, by simp [example18Tuple, tenVarTuple], by simp [example18Tuple, tenVarTuple]⟩
      · exact Finset.not_disjoint_iff.mpr
          ⟨2, by simp [example18Tuple, tenVarTuple], by simp [example18Tuple, tenVarTuple]⟩
      · exact Finset.not_disjoint_iff.mpr
          ⟨5, by simp [example18Tuple, tenVarTuple], by simp [example18Tuple, tenVarTuple]⟩
      · exact absurd hi (by decide)
      · exact absurd hi (by decide))
    (fun i hi ↦ by
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · exact disjoint_support10 fun x ↦ by fin_cases x <;> simp [example18Tuple, tenVarTuple]
      · exact disjoint_support10 fun x ↦ by fin_cases x <;> simp [example18Tuple, tenVarTuple])
  have h0 : example18Tuple 0 = Finsupp.equivFunOnFinite.symm ![5, 4, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  have h1 : example18Tuple 1 = Finsupp.equivFunOnFinite.symm ![0, 0, 6, 3, 3, 0, 0, 0, 0, 0] := rfl
  have h2 : example18Tuple 2 = Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 7, 2, 0, 0, 0] := rfl
  have h3 : example18Tuple 3 = Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 5, 4, 0] := rfl
  have h4 : example18Tuple 4 = Finsupp.equivFunOnFinite.symm ![0, 0, 0, 0, 0, 0, 0, 0, 0, 3] := rfl
  have h5 : example18Tuple 5 = Finsupp.equivFunOnFinite.symm ![6, 0, 7, 0, 0, 2, 0, 0, 0, 0] := rfl
  have hdeg : (∑ l : Fin 6, (example18Tuple l).degree : ℤ) = 57 := by
    rw [Fin.sum_univ_six]
    change (((example18Tuple 0).degree + (example18Tuple 1).degree + (example18Tuple 2).degree +
      (example18Tuple 3).degree + (example18Tuple 4).degree + (example18Tuple 5).degree : ℕ) :
      ℤ) = 57
    rw [h0, h1, h2, h3, h4, h5, degree_equivFunOnFinite_symm10, degree_equivFunOnFinite_symm10,
      degree_equivFunOnFinite_symm10, degree_equivFunOnFinite_symm10,
      degree_equivFunOnFinite_symm10, degree_equivFunOnFinite_symm10]
    decide
  have hgcd : (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i.1 < 3),
      ((monomialGcd (example18Tuple i.castSucc) (example18Tuple (Fin.last 5))).degree : ℤ)) =
      13 := by
    have hfilt : (Finset.univ.filter fun i : Fin 5 ↦ i.1 < 3) = {0, 1, 2} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change ((monomialGcd (example18Tuple 0) (example18Tuple 5)).degree : ℤ) +
      (((monomialGcd (example18Tuple 1) (example18Tuple 5)).degree : ℤ) +
        ((monomialGcd (example18Tuple 2) (example18Tuple 5)).degree : ℤ)) = 13
    rw [h0, h1, h2, h5, degree_monomialGcd_equivFunOnFinite_symm10,
      degree_monomialGcd_equivFunOnFinite_symm10, degree_monomialGcd_equivFunOnFinite_symm10]
    decide
  rw [hdeg, hgcd] at hreg
  exact ⟨hu, hdom, by simpa using hreg⟩

end Examples17And18

end Papers.arxiv_2606_08009
