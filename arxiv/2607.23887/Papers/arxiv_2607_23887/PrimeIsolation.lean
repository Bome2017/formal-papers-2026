module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Wilson, "A face-isolation proof of
   the two-variable Gaussian Moments Conjecture", arXiv:2607.23887,
   https://arxiv.org/abs/2607.23887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.LaurentConstantTerm
public import Papers.arxiv_2607_23887.AlgebraicSpecialization
public import Papers.arxiv_2607_23887.MixedEdge

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Section 4: Prime Isolation of a Lower Face

Formalization of Section 4 (`\label{sec:isolation}`, Remark `\ref{rem:injective}`, Lemma
`\ref{lem:isolation}`, and `\eqref{eq:CTvanish}`) of Michael Wilson, *A face-isolation proof of the
two-variable Gaussian Moments Conjecture* (`arXiv:2607.23887`), proved under standard Lean axioms.

Given a polynomial `P ∈ (AlgebraicClosure ℚ)[Z, W]` with all positive diagonal moments vanishing
and an exposed lower face `F = {α ∈ S | c * a + d * b = λ}` satisfying `c + d > 0` and
`λ / (c + d) ≥ 0`, we show that all constant terms of `(R(z))^(B n)` vanish (`n ≥ 1`) and hence,
by Duistermaat--van der Kallen (`PaperLib.Algebra.Polynomial.LaurentConstantTerm`) and weight
injectivity on `F`, all weights occurring on `F` share a single strict sign.
-/

public section

namespace Papers.arxiv_2607_23887

/-! ### Weight injectivity on an exposed face (`\ref{rem:injective}`) and face weight polynomial -/

/-- Remark `\ref{rem:injective}`: the weight `w(a, b) = a - b` is injective on any face where a
linear form `c * a + d * b` (`c + d ≠ 0`) is constant. -/
theorem pairWeight_injOn_exposedFace {S : Finset (ℕ × ℕ)} {c d lam : ℤ} (hcd : c + d ≠ 0) :
    Set.InjOn pairWeight {α : ℕ × ℕ | α ∈ S ∧ evalForm c d α = lam} := by
  intro α₁ h₁ α₂ h₂ hw
  have he₁ : c * (α₁.1 : ℤ) + d * (α₁.2 : ℤ) = lam := by simpa using h₁.2
  have he₂ : c * (α₂.1 : ℤ) + d * (α₂.2 : ℤ) = lam := by simpa using h₂.2
  have hw' : (α₁.1 : ℤ) - (α₁.2 : ℤ) = (α₂.1 : ℤ) - (α₂.2 : ℤ) := by
    simpa using hw
  have hdiff : c * ((α₁.1 : ℤ) - (α₂.1 : ℤ)) + d * ((α₁.2 : ℤ) - (α₂.2 : ℤ)) = 0 := by linarith
  have hveq : (α₁.1 : ℤ) - (α₂.1 : ℤ) = (α₁.2 : ℤ) - (α₂.2 : ℤ) := by linarith
  have hv1 : (c + d) * ((α₁.1 : ℤ) - (α₂.1 : ℤ)) = 0 := by
    calc (c + d) * ((α₁.1 : ℤ) - (α₂.1 : ℤ))
      _ = c * ((α₁.1 : ℤ) - (α₂.1 : ℤ)) + d * ((α₁.1 : ℤ) - (α₂.1 : ℤ)) := by ring
      _ = c * ((α₁.1 : ℤ) - (α₂.1 : ℤ)) + d * ((α₁.2 : ℤ) - (α₂.2 : ℤ)) := by rw [hveq]
      _ = 0 := hdiff
  rcases mul_eq_zero.mp hv1 with hc | hd
  · exact absurd hc hcd
  · have h12 : (α₁.1 : ℤ) = (α₂.1 : ℤ) := sub_eq_zero.mp hd
    have h22 : (α₁.2 : ℤ) = (α₂.2 : ℤ) := by linarith
    ext <;> omega

/-- Face weight Laurent polynomial `R(z) = ∑_{α ∈ F} P.coeff (zwPair α) * z^(a - b)`. -/
noncomputable def faceWeightPoly {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (F : Finset (ℕ × ℕ)) : LaurentPolynomial R :=
  ∑ α ∈ F, LaurentPolynomial.C (P.coeff (zwPair α)) * LaurentPolynomial.T (pairWeight α)

/-- Definitional expansion of `faceWeightPoly`. -/
theorem faceWeightPoly_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (F : Finset (ℕ × ℕ)) :
    faceWeightPoly P F =
      ∑ α ∈ F, LaurentPolynomial.C (P.coeff (zwPair α)) * LaurentPolynomial.T (pairWeight α) := by
  rfl

/-- Mapping coefficients of `faceWeightPoly` commutes with ring homomorphisms. -/
theorem faceWeightPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (F : Finset (ℕ × ℕ)) :
    AddMonoidAlgebra.mapRingHom ℤ φ (faceWeightPoly P F) =
      faceWeightPoly (MvPolynomial.map φ P) F := by
  rw [faceWeightPoly_def, faceWeightPoly_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C_mul_T, MvPolynomial.coeff_map]

private lemma coeff_C_mul_T_apply {R : Type*} [CommRing R] (r : R) (k i : ℤ) :
    (LaurentPolynomial.C r * LaurentPolynomial.T k).coeff i = if k = i then r else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

private lemma coeff_laurent_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial R) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

/-- No cancellation occurs in `faceWeightPoly P F` when `evalForm c d` (`c + d ≠ 0`) is constant on
`F`: each `α ∈ F` uniquely determines the coefficient at `pairWeight α`. -/
theorem faceWeightPoly_coeff {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    {F : Finset (ℕ × ℕ)} {c d lam : ℤ} (hcd : c + d ≠ 0)
    (hF : ∀ α ∈ F, evalForm c d α = lam) {α : ℕ × ℕ} (hα : α ∈ F) :
    (faceWeightPoly P F).coeff (pairWeight α) = P.coeff (zwPair α) := by
  classical
  have hinj : ∀ β ∈ F, pairWeight β = pairWeight α → β = α := fun β hβ hw ↦
    pairWeight_injOn_exposedFace (S := F) hcd ⟨hβ, hF β hβ⟩ ⟨hα, hF α hα⟩ hw
  rw [faceWeightPoly_def, coeff_laurent_sum]
  rw [Finset.sum_eq_single_of_mem α hα]
  · simp [coeff_C_mul_T_apply]
  · intro β hβ hne
    rw [coeff_C_mul_T_apply, ite_eq_right (mt (hinj β hβ) hne)]

/-- Support characterization of `faceWeightPoly P F` when every `α ∈ F` has nonzero coefficient in
`P` and `evalForm c d` (`c + d ≠ 0`) is constant on `F`. -/
theorem faceWeightPoly_support {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    {F : Finset (ℕ × ℕ)} (hP : ∀ α ∈ F, P.coeff (zwPair α) ≠ 0) {c d lam : ℤ} (hcd : c + d ≠ 0)
    (hF : ∀ α ∈ F, evalForm c d α = lam) :
    (faceWeightPoly P F).coeff.support = F.image pairWeight := by
  classical
  ext k
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hk
    rw [faceWeightPoly_def, coeff_laurent_sum] at hk
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [coeff_C_mul_T_apply, ite_eq_right (fun hw ↦ hnot ⟨α, hα, hw⟩)]
  · rintro ⟨α, hα, rfl⟩
    rw [faceWeightPoly_coeff P hcd hF hα]
    exact hP α hα

/-! ### Private prime-valuation and multinomial divisibility helpers -/

private lemma padicValNat_prod_factorial_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    [hp : Fact p.Prime] :
    padicValNat p (∏ i ∈ s, (f i).factorial) = ∑ i ∈ s, padicValNat p (f i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.padicValNat_def,
      Nat.multiplicity_mul (Nat.factorial_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _),
      ← Nat.padicValNat_def, ← Nat.padicValNat_def, ih]

private lemma padicValNat_prod_factorial_lt_of_not_dvd {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) {p q : ℕ} [hp : Fact p.Prime] (hsum : ∑ i ∈ s, k i = q * p)
    (hnd : ∃ i ∈ s, ¬ p ∣ k i) :
    ∑ i ∈ s, padicValNat p (k i).factorial < padicValNat p (q * p).factorial := by
  have hdiv : ∀ i : ι,
      padicValNat p (k i).factorial = padicValNat p (k i / p).factorial + k i / p := by
    intro i
    rw [Nat.padicValNat_def, Nat.padicValNat_def, ← multiplicity_mul_div_factorial,
      multiplicity_factorial_mul]
  have hqmul : padicValNat p (q * p).factorial = padicValNat p q.factorial + q := by
    rw [Nat.padicValNat_def, Nat.padicValNat_def, mul_comm q p, multiplicity_factorial_mul]
  have hsum_quot_lt : ∑ i ∈ s, k i / p < q := by
    have hsplit : ∑ i ∈ s, k i = p * (∑ i ∈ s, k i / p) + ∑ i ∈ s, k i % p := by
      calc ∑ i ∈ s, k i
        _ = ∑ i ∈ s, (p * (k i / p) + k i % p) := by
          refine Finset.sum_congr rfl fun i _ ↦ (Nat.div_add_mod (k i) p).symm
        _ = p * (∑ i ∈ s, k i / p) + ∑ i ∈ s, k i % p := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    rcases hnd with ⟨i₀, hi₀, hnd₀⟩
    have hmod_pos : 0 < ∑ i ∈ s, k i % p := by
      have h0 : 0 < k i₀ % p := Nat.pos_of_ne_zero (fun hm ↦ hnd₀ (Nat.dvd_of_mod_eq_zero hm))
      exact lt_of_lt_of_le h0
        (Finset.single_le_sum (f := fun i ↦ k i % p) (fun _ _ ↦ Nat.zero_le _) hi₀)
    have hmul_lt : p * (∑ i ∈ s, k i / p) < p * q := by nlinarith [hsum, hsplit, hmod_pos]
    exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le p)
  have hprod_dvd_sum : (∏ i ∈ s, (k i / p).factorial) ∣ (∑ i ∈ s, k i / p).factorial :=
    ⟨Nat.multinomial s (fun i ↦ k i / p), (Nat.multinomial_spec s (fun i ↦ k i / p)).symm⟩
  have hsum_dvd_q : (∑ i ∈ s, k i / p).factorial ∣ q.factorial :=
    Nat.factorial_dvd_factorial hsum_quot_lt.le
  have hval_le :
      ∑ i ∈ s, padicValNat p (k i / p).factorial ≤ padicValNat p q.factorial := by
    rw [← padicValNat_prod_factorial_eq, Nat.padicValNat_def, Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero q)).mp
      ((pow_multiplicity_dvd _ _).trans (hprod_dvd_sum.trans hsum_dvd_q))
  simp_rw [hdiv, Finset.sum_add_distrib]
  omega

private lemma one_le_padicValNat_multinomial {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) {p q : ℕ} [hp : Fact p.Prime] (hsum : ∑ i ∈ s, k i = q * p)
    (hnd : ∃ i ∈ s, ¬ p ∣ k i) :
    1 ≤ padicValNat p (Nat.multinomial s k) := by
  have hspec := Nat.multinomial_spec s k
  rw [hsum] at hspec
  have hprod_ne : (∏ i ∈ s, (k i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _
  have hmult_ne : Nat.multinomial s k ≠ 0 := (Nat.multinomial_pos s k).ne'
  have hval_spec := congrArg (padicValNat p) hspec
  rw [Nat.padicValNat_def, Nat.multiplicity_mul hprod_ne hmult_ne, ← Nat.padicValNat_def,
    ← Nat.padicValNat_def, padicValNat_prod_factorial_eq] at hval_spec
  have hlt := padicValNat_prod_factorial_lt_of_not_dvd s k hsum hnd
  omega

private lemma div_le_padicValNat_factorial {p N : ℕ} [hp : Fact p.Prime] :
    N / p ≤ padicValNat p N.factorial := by
  rw [Nat.padicValNat_def, ← multiplicity_mul_div_factorial, multiplicity_factorial_mul]
  omega

private lemma not_prime_dvd_factorial_of_lt {p n : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    exact hp.prime.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hn)
      (ih (Nat.lt_of_succ_lt hn))

private lemma padicValNat_factorial_mul_of_lt {p R0 : ℕ} [hp : Fact p.Prime] (hR0 : R0 < p) :
    padicValNat p (p * R0).factorial = R0 := by
  rw [Nat.padicValNat_def, multiplicity_factorial_mul]
  have hp_prime : Nat.Prime p := hp.out
  have hzero : multiplicity p R0.factorial = 0 := by
    by_contra hne
    have hdvd : p ∣ R0.factorial := Nat.multiplicity_dvd_of_ne_zero hne
    exact not_prime_dvd_factorial_of_lt hp_prime hR0 hdvd
  omega

private lemma coeff_zero_faceWeightPoly_pow {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (F : Finset (ℕ × ℕ)) (m : ℕ) :
    ((faceWeightPoly P F) ^ m).coeff 0 =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset F) m,
        if (∑ α : F, k α * α.1.1) = (∑ α : F, k α * α.1.2) then
          (Nat.multinomial Finset.univ k : R) * ∏ α : F, (P.coeff (zwPair α.1)) ^ k α
        else 0 := by
  classical
  have hsum : faceWeightPoly P F =
      ∑ α : F, LaurentPolynomial.C (P.coeff (zwPair α.1)) *
        LaurentPolynomial.T (pairWeight α.1) := by
    rw [faceWeightPoly_def, ← Finset.sum_coe_sort F
      (fun α ↦ LaurentPolynomial.C (P.coeff (zwPair α)) * LaurentPolynomial.T (pairWeight α))]
  rw [hsum, Finset.sum_pow_eq_sum_piAntidiag, coeff_laurent_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod :
      ∏ α : F,
          (LaurentPolynomial.C (P.coeff (zwPair α.1)) *
            LaurentPolynomial.T (pairWeight α.1)) ^ k α =
        LaurentPolynomial.C (∏ α : F, (P.coeff (zwPair α.1)) ^ k α) *
          LaurentPolynomial.T (∑ α : F, (k α : ℤ) * pairWeight α.1) := by
    have hC :
        (∏ α : F, (LaurentPolynomial.C (P.coeff (zwPair α.1))) ^ k α) =
          LaurentPolynomial.C (∏ α : F, (P.coeff (zwPair α.1)) ^ k α) := by
      simp_rw [← map_pow]
      exact (map_prod (LaurentPolynomial.C : R →+* LaurentPolynomial R) _ _).symm
    have hT :
        (∏ α : F, (LaurentPolynomial.T (pairWeight α.1) : LaurentPolynomial R) ^ k α) =
          LaurentPolynomial.T (∑ α : F, (k α : ℤ) * pairWeight α.1) := by
      simp_rw [LaurentPolynomial.T_pow]
      induction (Finset.univ : Finset F) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← LaurentPolynomial.T_add]
    simp_rw [mul_pow, Finset.prod_mul_distrib, hC, hT]
  rw [hprod, ← mul_assoc, ← map_natCast LaurentPolynomial.C (Nat.multinomial Finset.univ k),
    ← map_mul, coeff_C_mul_T_apply]
  have heq_sum :
      (∑ α : F, (k α : ℤ) * pairWeight α.1) = 0 ↔
        (∑ α : F, k α * α.1.1) = (∑ α : F, k α * α.1.2) := by
    have hleft :
        (∑ α : F, (k α : ℤ) * pairWeight α.1) =
          ((∑ α : F, k α * α.1.1 : ℕ) : ℤ) - ((∑ α : F, k α * α.1.2 : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [pairWeight_apply, mul_sub]
    rw [hleft, sub_eq_zero]
    exact Int.ofNat_inj
  simp only [heq_sum]

private lemma sum_extend_eq {S F : Finset (ℕ × ℕ)} (hFS : F ⊆ S) (f : S → ℕ)
    (hf : ∀ α : S, α.1 ∉ F → f α = 0) :
    ∑ β : F, f ⟨β.1, hFS β.2⟩ = ∑ α : S, f α := by
  refine Finset.sum_of_injOn (fun β : F ↦ (⟨β.1, hFS β.2⟩ : S))
    (fun β₁ _ β₂ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h))
    (fun β _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ (fun _ _ ↦ rfl)
  intro α _ hnot
  apply hf α
  intro hF
  exact hnot ⟨⟨α.1, hF⟩, Finset.mem_univ _, rfl⟩

private lemma prod_extend_eq {M : Type*} [CommMonoid M] {S F : Finset (ℕ × ℕ)} (hFS : F ⊆ S)
    (f : S → M) (hf : ∀ α : S, α.1 ∉ F → f α = 1) :
    ∏ β : F, f ⟨β.1, hFS β.2⟩ = ∏ α : S, f α := by
  refine Finset.prod_of_injOn (fun β : F ↦ (⟨β.1, hFS β.2⟩ : S))
    (fun β₁ _ β₂ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.1) h))
    (fun β _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ (fun _ _ ↦ rfl)
  intro α _ hnot
  apply hf α
  intro hF
  exact hnot ⟨⟨α.1, hF⟩, Finset.mem_univ _, rfl⟩

private lemma sum_piAntidiag_restrict_face {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 2) R) {S F : Finset (ℕ × ℕ)} (hFS : F ⊆ S) (m : ℕ)
    (c0 : R) (hc0 : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset S) m,
      (∀ α : S, α.1 ∉ F → k α = 0) →
      (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) →
      ((∑ α : S, k α * α.1.1).factorial : R) = c0) :
    (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) m).filter
        (fun k ↦ ∀ α : S, α.1 ∉ F → k α = 0),
      if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
        ((Nat.multinomial Finset.univ k : R) * ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
          ((∑ α : S, k α * α.1.1).factorial : R)
      else 0) =
    c0 * ((faceWeightPoly P F) ^ m).coeff 0 := by
  classical
  let ext : (F → ℕ) → (S → ℕ) := fun l α ↦ if h : α.1 ∈ F then l ⟨α.1, h⟩ else 0
  have hext_mem : ∀ l ∈ Finset.piAntidiag (Finset.univ : Finset F) m,
      ext l ∈ (Finset.piAntidiag (Finset.univ : Finset S) m).filter
        (fun k ↦ ∀ α : S, α.1 ∉ F → k α = 0) := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    have hl' := Finset.mem_piAntidiag.mp hl
    refine ⟨⟨?_, fun α _ ↦ Finset.mem_univ _⟩, fun α hα ↦ by simp [ext, hα]⟩
    calc ∑ α : S, ext l α
      _ = ∑ β : F, ext l ⟨β.1, hFS β.2⟩ :=
        (sum_extend_eq hFS (ext l) fun α hα ↦ by simp [ext, hα]).symm
      _ = ∑ β : F, l β := Finset.sum_congr rfl fun β _ ↦ by simp [ext, β.2]
      _ = m := hl'.1
  rw [coeff_zero_faceWeightPoly_pow, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun l ↦ ext l) (fun k β ↦ k ⟨β.1, hFS β.2⟩)
    hext_mem ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun β _ ↦ Finset.mem_univ _⟩
    rw [sum_extend_eq hFS k hk.2, hk.1.1]
  · intro l _
    ext β
    simp [ext, β.2]
  · intro k hk
    rw [Finset.mem_filter] at hk
    ext α
    dsimp [ext]
    split_ifs with hF
    · rfl
    · exact (hk.2 α hF).symm
  · intro l hl
    have hext_hl := hext_mem l hl
    have hzero : ∀ α : S, α.1 ∉ F → ext l α = 0 := (Finset.mem_filter.mp hext_hl).2
    have hsum1 : (∑ α : S, ext l α * α.1.1) = ∑ β : F, l β * β.1.1 := by
      rw [← sum_extend_eq hFS (fun α ↦ ext l α * α.1.1)
        (fun α hα ↦ by simp [hzero α hα])]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp [ext, β.2]
    have hsum2 : (∑ α : S, ext l α * α.1.2) = ∑ β : F, l β * β.1.2 := by
      rw [← sum_extend_eq hFS (fun α ↦ ext l α * α.1.2)
        (fun α hα ↦ by simp [hzero α hα])]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp [ext, β.2]
    have hprod_eq :
        (∏ α : S, (P.coeff (zwPair α.1)) ^ ext l α) =
          ∏ β : F, (P.coeff (zwPair β.1)) ^ l β := by
      rw [← prod_extend_eq hFS (fun α ↦ (P.coeff (zwPair α.1)) ^ ext l α)
        (fun α hα ↦ by simp [hzero α hα])]
      refine Finset.prod_congr rfl fun β _ ↦ ?_
      simp [ext, β.2]
    have hmult_eq : Nat.multinomial Finset.univ (ext l) = Nat.multinomial Finset.univ l := by
      have hspec1 := Nat.multinomial_spec (Finset.univ : Finset S) (ext l)
      have hspec2 := Nat.multinomial_spec (Finset.univ : Finset F) l
      have hsum_eq : ∑ α : S, ext l α = ∑ β : F, l β := by
        rw [(Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hext_hl).1).1,
          (Finset.mem_piAntidiag.mp hl).1]
      have hfac_eq :
          (∏ α : S, (ext l α).factorial) = ∏ β : F, (l β).factorial := by
        rw [← prod_extend_eq hFS (fun α ↦ (ext l α).factorial)
          (fun α hα ↦ by simp [hzero α hα])]
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        simp [ext, β.2]
      have hne : ∏ β : F, (l β).factorial ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _
      rw [hsum_eq, hfac_eq, ← hspec2] at hspec1
      exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hne) hspec1
    rw [hsum1, hsum2]
    split_ifs with hbal
    · have hc0' := hc0 (ext l) (Finset.mem_filter.mp hext_hl).1 hzero
        (by rw [hsum1, hsum2]; exact hbal)
      rw [hsum1] at hc0'
      rw [hc0', hprod_eq, hmult_eq]
      ring
    · rw [mul_zero]

/-! ### Prime isolation (`\eqref{eq:CTvanish}` and Lemma `\ref{lem:isolation}`) -/

private lemma exists_denom_clearing_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (S : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → K) :
    ∃ D : ℕ, 0 < D ∧ ∃ cInt : (ℕ × ℕ) → NumberField.RingOfIntegers K,
      ∀ α ∈ S, (cInt α : K) = (D : K) * c α := by
  classical
  have hex : ∀ α : S, ∃ d : ℕ, 0 < d ∧ ∃ x : NumberField.RingOfIntegers K,
      (x : K) = (d : K) * c α.1 := by
    intro α
    obtain ⟨⟨a, b, hb⟩, hab⟩ :=
      IsLocalization.surj (nonZeroDivisors (NumberField.RingOfIntegers K)) (c α.1)
    have hnorm_pos : 0 < Ideal.absNorm (Ideal.span ({b} : Set (NumberField.RingOfIntegers K))) :=
      Ideal.absNorm_pos_of_nonZeroDivisors ⟨Ideal.span {b}, by
        rw [mem_nonZeroDivisors_iff_ne_zero, Ideal.zero_eq_bot, ne_eq,
          Ideal.span_singleton_eq_bot]
        exact nonZeroDivisors.ne_zero hb⟩
    have hmem := Ideal.absNorm_mem (Ideal.span ({b} : Set (NumberField.RingOfIntegers K)))
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨q, hq⟩
    refine ⟨Ideal.absNorm (Ideal.span {b}), hnorm_pos, a * q, ?_⟩
    have hK : (c α.1) * (b : K) = (a : K) := hab
    have hqK : ((Ideal.absNorm (Ideal.span ({b} : Set (NumberField.RingOfIntegers K))) : ℕ) : K) =
        (b : K) * (q : K) := by
      exact_mod_cast hq
    have haqK : ((a * q : NumberField.RingOfIntegers K) : K) = (a : K) * (q : K) := by
      push_cast; rfl
    rw [haqK, hqK, ← hK]
    ring
  choose d hd_pos x hx using hex
  let D : ℕ := ∏ α ∈ (Finset.univ : Finset S), d α
  have hD_pos : 0 < D := Finset.prod_pos fun α _ ↦ hd_pos α
  refine ⟨D, hD_pos, fun α ↦ if hα : α ∈ S then
      x ⟨α, hα⟩ * ((∏ β ∈ (Finset.univ : Finset S).erase ⟨α, hα⟩, d β : ℕ) :
        NumberField.RingOfIntegers K)
    else 0, ?_⟩
  intro α hα
  simp only [hα, ↓reduceDIte, map_mul, map_natCast]
  change ((x ⟨α, hα⟩ : K) * _) = _
  rw [hx ⟨α, hα⟩]
  have hprod_D : (D : K) = (d ⟨α, hα⟩ : K) *
      ((∏ β ∈ (Finset.univ : Finset S).erase (⟨α, hα⟩ : S), d β : ℕ) : K) := by
    have hnat : D = d ⟨α, hα⟩ * ∏ β ∈ (Finset.univ : Finset S).erase (⟨α, hα⟩ : S), d β :=
      (Finset.mul_prod_erase (Finset.univ : Finset S) d (Finset.mem_univ (⟨α, hα⟩ : S))).symm
    exact_mod_cast hnat
  rw [hprod_D]
  ring

private lemma intValuation_natCast_of_unramified {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {p : ℕ}
    [hp : Fact p.Prime] [hover_inst : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hun : v.asIdeal.ramificationIdx ℤ = 1) (m : ℕ) (hm : m ≠ 0) :
    v.intValuation (m : NumberField.RingOfIntegers K) =
      WithZero.exp (-(padicValNat p m : ℤ)) := by
  have hfac : m.factorization p = padicValNat p m := by
    rw [Nat.factorization_def m hp.out, Nat.padicValNat_def]
  have hdecomp : m = p ^ padicValNat p m * ordCompl[p] m := by
    rw [← hfac]
    exact (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hp_val : v.intValuation (p : NumberField.RingOfIntegers K) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_natCast_eq_exp_neg_ramificationIdx v, hun]
    rfl
  let qord := ordCompl[p] m
  have hord_not_dvd : ¬ p ∣ qord := Nat.not_dvd_ordCompl hp.out hm
  have hord_not_mem : (qord : NumberField.RingOfIntegers K) ∉ v.asIdeal := by
    intro hmem
    have hmemZ : ((qord : ℕ) : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      have hover : (Ideal.span {(p : ℤ)} : Ideal ℤ) =
          v.asIdeal.comap (algebraMap ℤ (NumberField.RingOfIntegers K)) := hover_inst.over
      rw [hover, Ideal.mem_comap, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      exact hmem
    rw [Ideal.mem_span_singleton] at hmemZ
    exact hord_not_dvd (Int.natCast_dvd_natCast.mp hmemZ)
  have hord_val : v.intValuation (qord : NumberField.RingOfIntegers K) = 1 :=
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hord_not_mem
  have hdecomp' : m = p ^ padicValNat p m * qord := hdecomp
  conv_lhs => rw [hdecomp']
  push_cast
  rw [map_mul, map_pow, hp_val, hord_val, mul_one, ← WithZero.exp_nsmul, smul_neg, nsmul_one]

private lemma mem_ideal_pow_of_good_prime {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {p : ℕ}
    [hp : Fact p.Prime] [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (hun : v.asIdeal.ramificationIdx ℤ = 1) {n : ℕ} (hn : n ≠ 0) (r : ℕ)
    (hr : r ≤ padicValNat p n) (a : NumberField.RingOfIntegers K) :
    (n : NumberField.RingOfIntegers K) * a ∈ v.asIdeal ^ r := by
  rw [← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem]
  rw [map_mul, intValuation_natCast_of_unramified (p := p) v hun n hn]
  have hle₁ : WithZero.exp (-(padicValNat p n : ℤ)) ≤ WithZero.exp (-(r : ℤ)) :=
    WithZero.exp_le_exp.mpr (by omega)
  have hle₂ : v.intValuation a ≤ 1 := v.intValuation_le_one a
  calc WithZero.exp (-(padicValNat p n : ℤ)) * v.intValuation a
    _ ≤ WithZero.exp (-(r : ℤ)) * 1 := mul_le_mul' hle₁ hle₂
    _ = WithZero.exp (-(r : ℤ)) := mul_one _

private lemma prime_isolation_integer_vanish {K : Type*} [Field K] [NumberField K]
    (P : MvPolynomial (Fin 2) (NumberField.RingOfIntegers K))
    (hP : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (P ^ m) = 0)
    (c d : ℤ) (hcd : 0 < c + d)
    (hS : (P.support.image pairOfExp).Nonempty)
    (hlam_nn :
      let S := P.support.image pairOfExp
      let lam := (S.image (evalForm c d)).min' (hS.image _)
      0 ≤ (lam : ℚ) / ((c + d : ℤ) : ℚ)) :
    let S := P.support.image pairOfExp
    let lam := (S.image (evalForm c d)).min' (hS.image _)
    let F := S.filter (fun α ↦ evalForm c d α = lam)
    let B := ((lam : ℚ) / ((c + d : ℤ) : ℚ)).den
    ∀ n : ℕ, 1 ≤ n → ((faceWeightPoly P F) ^ (B * n)).coeff 0 = 0 := by
  intro S lam F B n hn
  have hB_pos : 0 < B := Rat.den_pos ((lam : ℚ) / ((c + d : ℤ) : ℚ))
  have hlam_min : ∀ α ∈ S, lam ≤ evalForm c d α := fun α hα ↦
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
  have hFS : F ⊆ S := Finset.filter_subset _ _
  let q_rat : ℚ := (lam : ℚ) / ((c + d : ℤ) : ℚ)
  let R0 : ℕ := q_rat.num.toNat * n
  let q : ℕ := B * n
  have hq_pos : 0 < q := mul_pos hB_pos (by omega)
  have hR0_eq : (R0 : ℤ) * (c + d) = (q : ℤ) * lam := by
    have hnum_nn : 0 ≤ q_rat.num := Rat.num_nonneg.mpr hlam_nn
    have hnum_eq : (q_rat.num.toNat : ℤ) = q_rat.num := Int.toNat_of_nonneg hnum_nn
    have hrat : (q_rat.num : ℚ) / (B : ℚ) = (lam : ℚ) / ((c + d : ℤ) : ℚ) := Rat.num_div_den _
    have hB_ne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have hcd_ne : ((c + d : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcd.ne'
    have hcross : (q_rat.num : ℚ) * ((c + d : ℤ) : ℚ) = (B : ℚ) * (lam : ℚ) := by
      field_simp [hB_ne, hcd_ne] at hrat ⊢; linarith
    have hZ : q_rat.num * (c + d) = (B : ℤ) * lam := by exact_mod_cast hcross
    dsimp [R0, q]
    rw [hnum_eq]
    calc (q_rat.num * (n : ℤ)) * (c + d)
      _ = (n : ℤ) * (q_rat.num * (c + d)) := by ring
      _ = (n : ℤ) * ((B : ℤ) * lam) := by rw [hZ]
      _ = ((B : ℤ) * (n : ℤ)) * lam := by ring
  let x : NumberField.RingOfIntegers K := ((faceWeightPoly P F) ^ q).coeff 0
  by_contra hx_ne
  have hIx_ne : Ideal.span ({x} : Set (NumberField.RingOfIntegers K)) ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]; exact hx_ne
  let M : ℕ := Ideal.absNorm (Ideal.span ({x} : Set (NumberField.RingOfIntegers K)))
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hIx_ne)
  let bound : ℕ := (NumberField.discr K).natAbs + (c + d).natAbs + R0 + M + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes bound
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hp_gt_discr : ¬ (p : ℤ) ∣ NumberField.discr K := by
    intro hdvd
    have hle : p ≤ (NumberField.discr K).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) (Int.natCast_dvd.mp hdvd)
    omega
  have hp_not_dvd_cd : ¬ p ∣ (c + d).natAbs := by
    intro hdvd
    have hle : p ≤ (c + d).natAbs := Nat.le_of_dvd (by omega) hdvd
    omega
  have hp_gt_R0 : R0 < p := by omega
  have hp_gt_M : M < p := by omega
  obtain ⟨Pid, hPid_prime, hPid_ne, hPid_over⟩ :=
    NumberField.exists_prime_ne_zero_liesOver (K := K) p hp_prime
  have hPid_max : Pid.IsMaximal := hPid_prime.isMaximal hPid_ne
  have hun_at : Algebra.IsUnramifiedAt ℤ Pid := by
    have hmem_p : ((p : ℤ) : NumberField.RingOfIntegers K) ∈ Pid := by
      have hover : (Ideal.span {(p : ℤ)} : Ideal ℤ) =
          Pid.comap (algebraMap ℤ (NumberField.RingOfIntegers K)) := hPid_over.over
      have hmemZ : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
      rw [hover, Ideal.mem_comap] at hmemZ
      simpa using hmemZ
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    exact (NumberField.not_dvd_discr_iff_forall_mem K (NumberField.RingOfIntegers K) hpZ).mp
      hp_gt_discr Pid hPid_prime hmem_p
  have hun : Pid.ramificationIdx ℤ = 1 := Pid.ramificationIdx_eq_one ℤ
  let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) :=
    ⟨Pid, hPid_prime, hPid_ne⟩
  have hv_over : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hPid_over
  have hmom := hP (q * p) (mul_pos hq_pos hp_prime.pos)
  have hP_eq : P =
      ∑ α ∈ S, MvPolynomial.C (P.coeff (zwPair α)) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
        MvPolynomial.X (1 : Fin 2) ^ α.2 := eq_sum_support_pairOfExp P
  rw [hP_eq, zwDiagonalMomentFunctional_pow_eq_sum] at hmom
  let term : (S → ℕ) → NumberField.RingOfIntegers K := fun k ↦
    if (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) then
      ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
        ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
        ((∑ α : S, k α * α.1.1).factorial : NumberField.RingOfIntegers K)
    else 0
  have hsplit :
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) (q * p), term k) =
        (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) (q * p)).filter
            (fun k ↦ ∀ α : S, α.1 ∉ F → k α = 0), term k) +
          ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) (q * p)).filter
            (fun k ↦ ¬ ∀ α : S, α.1 ∉ F → k α = 0), term k :=
    (Finset.sum_filter_add_sum_filter_not _ _ term).symm
  change (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset S) (q * p), term k) = 0 at hmom
  rw [hsplit] at hmom
  have hN_eq_on_face :
      ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset S) (q * p),
        (∀ α : S, α.1 ∉ F → k α = 0) →
        (∑ α : S, k α * α.1.1) = (∑ α : S, k α * α.1.2) →
        ((∑ α : S, k α * α.1.1).factorial : NumberField.RingOfIntegers K) =
          ((p * R0).factorial : NumberField.RingOfIntegers K) := by
    intro k hk hface hbal
    set N := ∑ α : S, k α * α.1.1
    have hsum_k : ∑ α : S, k α = q * p := (Finset.mem_piAntidiag.mp hk).1
    have hbalZ :
        ((c + d) : ℤ) * (N : ℤ) = ∑ α : S, (k α : ℤ) * evalForm c d α.1 := by
      have hbal1 : (N : ℤ) = ∑ α : S, (k α : ℤ) * (α.1.1 : ℤ) := by
        dsimp [N]; push_cast; rfl
      have hbal2 : (N : ℤ) = ∑ α : S, (k α : ℤ) * (α.1.2 : ℤ) := by
        dsimp [N]; exact_mod_cast hbal
      calc (c + d) * (N : ℤ)
        _ = c * (N : ℤ) + d * (N : ℤ) := by ring
        _ = c * (∑ α : S, (k α : ℤ) * (α.1.1 : ℤ)) +
              d * (∑ α : S, (k α : ℤ) * (α.1.2 : ℤ)) := by
            congr 2
        _ = ∑ α : S, (k α : ℤ) * evalForm c d α.1 := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [evalForm_apply]; ring
    have heval_face :
        (∑ α : S, (k α : ℤ) * evalForm c d α.1) = (∑ α : S, (k α : ℤ)) * lam := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hαF : α.1 ∈ F
      · rw [(Finset.mem_filter.mp hαF).2]
      · rw [hface α hαF]; simp
    have hsum_Z : ∑ α : S, (k α : ℤ) = (q : ℤ) * (p : ℤ) := by exact_mod_cast hsum_k
    rw [heval_face, hsum_Z] at hbalZ
    have hN_Z : (c + d) * (N : ℤ) = (c + d) * ((p * R0 : ℕ) : ℤ) := by
      calc (c + d) * (N : ℤ)
        _ = (q : ℤ) * (p : ℤ) * lam := hbalZ
        _ = (p : ℤ) * ((q : ℤ) * lam) := by ring
        _ = (p : ℤ) * ((R0 : ℤ) * (c + d)) := by rw [hR0_eq]
        _ = (c + d) * ((p * R0 : ℕ) : ℤ) := by push_cast; ring
    have hN_eq : N = p * R0 := Int.ofNat.inj (mul_left_cancel₀ hcd.ne' hN_Z)
    rw [hN_eq]
  have hpure :
      (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) (q * p)).filter
          (fun k ↦ ∀ α : S, α.1 ∉ F → k α = 0), term k) =
        ((p * R0).factorial : NumberField.RingOfIntegers K) *
          ((faceWeightPoly P F) ^ (q * p)).coeff 0 :=
    sum_piAntidiag_restrict_face P hFS (q * p)
      ((p * R0).factorial : NumberField.RingOfIntegers K) hN_eq_on_face
  have hoff_mem :
      (∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) (q * p)).filter
          (fun k ↦ ¬ ∀ α : S, α.1 ∉ F → k α = 0), term k) ∈ Pid ^ (R0 + 1) := by
    refine Ideal.sum_mem _ fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hk
    have hsum_k : ∑ α : S, k α = q * p := hk.1.1
    push Not at hk
    rcases hk.2 with ⟨β, hβF, hβ_pos⟩
    dsimp only [term]
    split_ifs with hbal
    · set N := ∑ α : S, k α * α.1.1
      have hbalZ :
          (c + d) * (N : ℤ) = ∑ α : S, (k α : ℤ) * evalForm c d α.1 := by
        have hbal1 : (N : ℤ) = ∑ α : S, (k α : ℤ) * (α.1.1 : ℤ) := by
          dsimp [N]; push_cast; rfl
        have hbal2 : (N : ℤ) = ∑ α : S, (k α : ℤ) * (α.1.2 : ℤ) := by
          dsimp [N]; exact_mod_cast hbal
        calc (c + d) * (N : ℤ)
          _ = c * (N : ℤ) + d * (N : ℤ) := by ring
          _ = c * (∑ α : S, (k α : ℤ) * (α.1.1 : ℤ)) +
                d * (∑ α : S, (k α : ℤ) * (α.1.2 : ℤ)) := by
              congr 2
          _ = ∑ α : S, (k α : ℤ) * evalForm c d α.1 := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [evalForm_apply]; ring
      have hN_ge : p * R0 ≤ N := by
        have hsum_ge : (∑ α : S, (k α : ℤ)) * lam ≤ ∑ α : S, (k α : ℤ) * evalForm c d α.1 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun α _ ↦
            mul_le_mul_of_nonneg_left (hlam_min α.1 α.2) (Nat.cast_nonneg _)
        have hsum_Z : ∑ α : S, (k α : ℤ) = (q : ℤ) * (p : ℤ) := by exact_mod_cast hsum_k
        have hZ : (c + d) * ((p * R0 : ℕ) : ℤ) ≤ (c + d) * (N : ℤ) := by
          calc (c + d) * ((p * R0 : ℕ) : ℤ)
            _ = (p : ℤ) * ((R0 : ℤ) * (c + d)) := by push_cast; ring
            _ = (p : ℤ) * ((q : ℤ) * lam) := by rw [hR0_eq]
            _ = ((q : ℤ) * (p : ℤ)) * lam := by ring
            _ = (∑ α : S, (k α : ℤ)) * lam := by rw [hsum_Z]
            _ ≤ ∑ α : S, (k α : ℤ) * evalForm c d α.1 := hsum_ge
            _ = (c + d) * (N : ℤ) := hbalZ.symm
        exact Int.ofNat_le.mp (le_of_mul_le_mul_left hZ hcd)
      by_cases hnd : ∃ α : S, ¬ p ∣ k α
      · have hnd' : ∃ α ∈ (Finset.univ : Finset S), ¬ p ∣ k α := by
          rcases hnd with ⟨α, hα⟩; exact ⟨α, Finset.mem_univ α, hα⟩
        have hval_mult : 1 ≤ padicValNat p (Nat.multinomial Finset.univ k) :=
          one_le_padicValNat_multinomial Finset.univ k hsum_k hnd'
        have hval_N : R0 ≤ padicValNat p N.factorial := by
          have hdiv : R0 ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith)
          exact hdiv.trans div_le_padicValNat_factorial
        have hrew :
            ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
                ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
                (N.factorial : NumberField.RingOfIntegers K) =
              ((Nat.multinomial Finset.univ k * N.factorial : ℕ) :
                NumberField.RingOfIntegers K) * ∏ α : S, (P.coeff (zwPair α.1)) ^ k α := by
          push_cast; ring
        change ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
            ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
            (N.factorial : NumberField.RingOfIntegers K) ∈ Pid ^ (R0 + 1)
        rw [hrew]
        refine @mem_ideal_pow_of_good_prime K _ _ v p hp_fact hv_over hun
          (Nat.multinomial Finset.univ k * N.factorial)
          (mul_ne_zero (Nat.multinomial_pos _ _).ne' (Nat.factorial_ne_zero N)) (R0 + 1) ?_ _
        rw [Nat.padicValNat_def, Nat.multiplicity_mul (Nat.multinomial_pos _ _).ne'
          (Nat.factorial_ne_zero N), ← Nat.padicValNat_def, ← Nat.padicValNat_def]
        omega
      · push Not at hnd
        let l : S → ℕ := fun α ↦ k α / p
        have hk_eq : ∀ α : S, k α = p * l α := fun α ↦ (Nat.mul_div_cancel' (hnd α)).symm
        have hl_sum : ∑ α : S, l α = q := by
          have hmul : p * ∑ α : S, l α = p * q := by
            rw [Finset.mul_sum]
            calc ∑ α : S, p * l α
              _ = ∑ α : S, k α := Finset.sum_congr rfl fun α _ ↦ (hk_eq α).symm
              _ = q * p := hsum_k
              _ = p * q := mul_comm q p
          exact mul_left_cancel₀ hp_prime.ne_zero hmul
        have hlβ_pos : 0 < l β := by
          have hkβ_pos : 0 < k β := Nat.pos_of_ne_zero hβ_pos
          have := hk_eq β
          nlinarith
        have hlam_lt : lam < evalForm c d β.1 := by
          have hle := hlam_min β.1 β.2
          have hne : evalForm c d β.1 ≠ lam := fun heq ↦ hβF (Finset.mem_filter.mpr ⟨β.2, heq⟩)
          omega
        let Delta : ℤ := ∑ α : S, (l α : ℤ) * (evalForm c d α.1 - lam)
        have hDelta_pos : 0 < Delta := by
          have hterm_nn : ∀ α : S, 0 ≤ (l α : ℤ) * (evalForm c d α.1 - lam) := fun α ↦
            mul_nonneg (Nat.cast_nonneg _) (by linarith [hlam_min α.1 α.2])
          have hterm_pos : 0 < (l β : ℤ) * (evalForm c d β.1 - lam) :=
            mul_pos (Int.natCast_pos.mpr hlβ_pos) (by omega)
          exact lt_of_lt_of_le hterm_pos
            (Finset.single_le_sum (fun α _ ↦ hterm_nn α) (Finset.mem_univ β))
        have hcd_N : (c + d) * (N : ℤ) = (p : ℤ) * ((R0 : ℤ) * (c + d) + Delta) := by
          rw [hbalZ]
          calc ∑ α : S, (k α : ℤ) * evalForm c d α.1
            _ = ∑ α : S, (p : ℤ) * (l α : ℤ) * evalForm c d α.1 := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [hk_eq α]; push_cast; ring
            _ = (p : ℤ) * (∑ α : S, (l α : ℤ) * evalForm c d α.1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by ring
            _ = (p : ℤ) * ((∑ α : S, (l α : ℤ)) * lam + Delta) := by
              congr 1
              dsimp [Delta]
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ by ring
            _ = (p : ℤ) * ((R0 : ℤ) * (c + d) + Delta) := by
              have hl_Z : ∑ α : S, (l α : ℤ) = (q : ℤ) := by exact_mod_cast hl_sum
              rw [hl_Z, hR0_eq]
        have hdvd_pDelta : (c + d) ∣ (p : ℤ) * Delta := by
          refine ⟨(N : ℤ) - (p : ℤ) * (R0 : ℤ), ?_⟩
          linarith
        have hcop : IsCoprime (c + d) (p : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one]
          have hgcd := (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_cd).symm
          simpa [Int.gcd] using hgcd
        have hdvd_Delta : (c + d) ∣ Delta := hcop.dvd_of_dvd_mul_left hdvd_pDelta
        have hcd_le_Delta : c + d ≤ Delta := Int.le_of_dvd hDelta_pos hdvd_Delta
        have hN_ge_succ : p * (R0 + 1) ≤ N := by
          have hZ : (c + d) * ((p * (R0 + 1) : ℕ) : ℤ) ≤ (c + d) * (N : ℤ) := by
            rw [hcd_N]
            push_cast
            nlinarith [hcd_le_Delta, (by positivity : (0 : ℤ) ≤ p)]
          exact Int.ofNat_le.mp (le_of_mul_le_mul_left hZ hcd)
        have hval_N : R0 + 1 ≤ padicValNat p N.factorial := by
          have hdiv : R0 + 1 ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith)
          exact hdiv.trans div_le_padicValNat_factorial
        have hrew :
            ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
                ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
                (N.factorial : NumberField.RingOfIntegers K) =
              (N.factorial : NumberField.RingOfIntegers K) *
                ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
                  ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) := by ring
        change ((Nat.multinomial Finset.univ k : NumberField.RingOfIntegers K) *
            ∏ α : S, (P.coeff (zwPair α.1)) ^ k α) *
            (N.factorial : NumberField.RingOfIntegers K) ∈ Pid ^ (R0 + 1)
        rw [hrew]
        exact @mem_ideal_pow_of_good_prime K _ _ v p hp_fact hv_over hun N.factorial
          (Nat.factorial_ne_zero N) (R0 + 1) hval_N _
    · exact Ideal.zero_mem _
  rw [hpure] at hmom
  have hmem_pure :
      ((p * R0).factorial : NumberField.RingOfIntegers K) *
          ((faceWeightPoly P F) ^ (q * p)).coeff 0 ∈
        Pid ^ (R0 + 1) := by
    have hneg :
        ((p * R0).factorial : NumberField.RingOfIntegers K) *
            ((faceWeightPoly P F) ^ (q * p)).coeff 0 =
          -(∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset S) (q * p)).filter
            (fun k ↦ ¬ ∀ α : S, α.1 ∉ F → k α = 0), term k) :=
      eq_neg_of_add_eq_zero_left hmom
    rw [hneg]
    exact Submodule.neg_mem _ hoff_mem
  have hcoeff_qp_mem : ((faceWeightPoly P F) ^ (q * p)).coeff 0 ∈ Pid := by
    rw [← pow_one Pid, ← IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem (v := v)]
    have hv_le := (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem
      (v := v) _ (R0 + 1)).mpr hmem_pure
    rw [map_mul, @intValuation_natCast_of_unramified K _ _ v p hp_fact hv_over hun
      (p * R0).factorial (Nat.factorial_ne_zero _), padicValNat_factorial_mul_of_lt hp_gt_R0]
      at hv_le
    have hmul :
        WithZero.exp (-(R0 : ℤ)) * v.intValuation (((faceWeightPoly P F) ^ (q * p)).coeff 0) ≤
          WithZero.exp (-(R0 : ℤ)) * WithZero.exp (-1 : ℤ) := by
      calc WithZero.exp (-(R0 : ℤ)) * v.intValuation (((faceWeightPoly P F) ^ (q * p)).coeff 0)
        _ ≤ WithZero.exp (-((R0 + 1 : ℕ) : ℤ)) := hv_le
        _ = WithZero.exp (-(R0 : ℤ) + (-1 : ℤ)) := by congr 1; push_cast; ring
        _ = WithZero.exp (-(R0 : ℤ)) * WithZero.exp (-1 : ℤ) := by rw [WithZero.exp_add]
    have hpos_exp : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (-(R0 : ℤ)) :=
      WithZero.zero_lt_coe _
    exact (mul_le_mul_iff_right₀ hpos_exp).mp hmul
  let κ := NumberField.RingOfIntegers K ⧸ Pid
  have hκ_field : Field κ := @Ideal.Quotient.field _ _ Pid hPid_max
  have hchar : CharP κ p := by
    have hp_zero : (p : κ) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk Pid) p, Ideal.Quotient.eq_zero_iff_mem]
      have hover : (Ideal.span {(p : ℤ)} : Ideal ℤ) =
          Pid.comap (algebraMap ℤ (NumberField.RingOfIntegers K)) := hPid_over.over
      have hmemZ : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
      rw [hover, Ideal.mem_comap] at hmemZ
      simpa using hmemZ
    exact (CharP.charP_iff_prime_eq_zero hp_prime).mpr hp_zero
  let Rbar : LaurentPolynomial κ := AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk Pid)
    (faceWeightPoly P F)
  have hRbar_qp : ((Rbar ^ (q * p)).coeff 0) = 0 := by
    have hmap : (Rbar ^ (q * p)).coeff 0 =
        Ideal.Quotient.mk Pid (((faceWeightPoly P F) ^ (q * p)).coeff 0) := by
      dsimp [Rbar]
      rw [← map_pow, AddMonoidAlgebra.coeff_mapRingHom]
    rw [hmap, Ideal.Quotient.eq_zero_iff_mem]
    exact hcoeff_qp_mem
  have hpow_qp : Rbar ^ (q * p) = (Rbar ^ q) ^ p := by rw [pow_mul]
  rw [hpow_qp, LaurentPolynomial.coeff_zero_pow_prime_of_charP hp_prime (Rbar ^ q)] at hRbar_qp
  have hx_bar : Ideal.Quotient.mk Pid x = 0 := by
    have hmap : Ideal.Quotient.mk Pid x = (Rbar ^ q).coeff 0 := by
      dsimp [x, Rbar]
      rw [← map_pow, AddMonoidAlgebra.coeff_mapRingHom]
    rw [hmap]
    exact eq_zero_of_pow_eq_zero hRbar_qp
  have hx_mem : x ∈ Pid := Ideal.Quotient.eq_zero_iff_mem.mp hx_bar
  have hle_Ix : Ideal.span ({x} : Set (NumberField.RingOfIntegers K)) ≤ Pid :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem)
  have hM_mem : (M : NumberField.RingOfIntegers K) ∈ Pid := hle_Ix (Ideal.absNorm_mem _)
  have hM_memZ : (M : ℤ) ∈ Ideal.span {(p : ℤ)} := by
    have hover : (Ideal.span {(p : ℤ)} : Ideal ℤ) =
        Pid.comap (algebraMap ℤ (NumberField.RingOfIntegers K)) := hPid_over.over
    rw [hover, Ideal.mem_comap]
    simpa using hM_mem
  rw [Ideal.mem_span_singleton] at hM_memZ
  have hp_dvd_M : p ∣ M := Int.natCast_dvd_natCast.mp hM_memZ
  have hp_le_M : p ≤ M := Nat.le_of_dvd hM_pos hp_dvd_M
  omega

/-- Equation `\eqref{eq:CTvanish}`: for `P ∈ (AlgebraicClosure ℚ)[Z, W]` with all positive
diagonal moments vanishing and an exposed lower face `F` with `c + d > 0` and `λ / (c + d) ≥ 0`,
the constant term of `faceWeightPoly P F ^ (B * n)` vanishes for every `n ≥ 1`, where `B` is the
lowest-terms denominator of `λ / (c + d)`. -/
theorem prime_isolation_CT_vanish (P : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hP : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (P ^ m) = 0)
    (c d : ℤ) (hcd : 0 < c + d)
    (hS : (P.support.image pairOfExp).Nonempty)
    (hlam_nn :
      let S := P.support.image pairOfExp
      let lam := (S.image (evalForm c d)).min' (hS.image _)
      0 ≤ (lam : ℚ) / ((c + d : ℤ) : ℚ)) :
    let S := P.support.image pairOfExp
    let lam := (S.image (evalForm c d)).min' (hS.image _)
    let F := S.filter (fun α ↦ evalForm c d α = lam)
    let B := ((lam : ℚ) / ((c + d : ℤ) : ℚ)).den
    ∀ n : ℕ, 1 ≤ n → ((faceWeightPoly P F) ^ (B * n)).coeff 0 = 0 := by
  classical
  intro S lam F B n hn
  let coeffs : Set (AlgebraicClosure ℚ) := (S.image (fun α ↦ P.coeff (zwPair α)) : Finset _)
  let K : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ coeffs
  have : Finite coeffs := Finset.finite_toSet _
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ ↦ Algebra.IsIntegral.isIntegral x)
  have : NumberField K := ⟨⟩
  let cK : (ℕ × ℕ) → K := fun α ↦
    if hα : α ∈ S then
      ⟨P.coeff (zwPair α), IntermediateField.subset_adjoin ℚ coeffs
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨α, hα, rfl⟩))⟩
    else 0
  obtain ⟨D, hD_pos, cInt, hcInt⟩ := exists_denom_clearing_ringOfIntegers S cK
  let Pint : MvPolynomial (Fin 2) (NumberField.RingOfIntegers K) :=
    ∑ α ∈ S, MvPolynomial.C (cInt α) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
      MvPolynomial.X (1 : Fin 2) ^ α.2
  let ι : NumberField.RingOfIntegers K →+* AlgebraicClosure ℚ :=
    (algebraMap K (AlgebraicClosure ℚ)).comp (algebraMap (NumberField.RingOfIntegers K) K)
  have hι_inj : Function.Injective ι :=
    (RingHom.injective (algebraMap K (AlgebraicClosure ℚ))).comp
      NumberField.RingOfIntegers.coe_injective
  have hPint_map : MvPolynomial.map ι Pint = MvPolynomial.C (D : AlgebraicClosure ℚ) * P := by
    have hP_eq : P =
        ∑ α ∈ S, MvPolynomial.C (P.coeff (zwPair α)) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
          MvPolynomial.X (1 : Fin 2) ^ α.2 := eq_sum_support_pairOfExp P
    calc MvPolynomial.map ι Pint
      _ = ∑ α ∈ S, MvPolynomial.C (ι (cInt α)) * MvPolynomial.X (0 : Fin 2) ^ α.1 *
            MvPolynomial.X (1 : Fin 2) ^ α.2 := by
          simp only [Pint, map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
      _ = ∑ α ∈ S, MvPolynomial.C ((D : AlgebraicClosure ℚ) * P.coeff (zwPair α)) *
            MvPolynomial.X (0 : Fin 2) ^ α.1 * MvPolynomial.X (1 : Fin 2) ^ α.2 := by
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hcι : ι (cInt α) = (D : AlgebraicClosure ℚ) * P.coeff (zwPair α) := by
            have hK := hcInt α hα
            change algebraMap K (AlgebraicClosure ℚ) (cInt α : K) =
              (D : AlgebraicClosure ℚ) * P.coeff (zwPair α)
            rw [hK, map_mul, map_natCast]
            simp [cK, hα]
          rw [hcι]
      _ = MvPolynomial.C (D : AlgebraicClosure ℚ) * P := by
          conv_rhs => rw [hP_eq]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [map_mul]; ring
  have hPint_supp : Pint.support = P.support := by
    have hCD : (D : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    have hcInt_ne : ∀ α ∈ S, cInt α ≠ 0 := by
      intro α hα hc0
      have hcK := hcInt α hα
      rw [hc0] at hcK
      have hzeroK : ((0 : NumberField.RingOfIntegers K) : K) = 0 := rfl
      rw [hzeroK] at hcK
      have hprod0 : (D : K) * cK α = 0 := hcK.symm
      rcases mul_eq_zero.mp hprod0 with hD0 | hcK0
      · exact hCD (by exact_mod_cast hD0)
      · have hcα : (cK α : AlgebraicClosure ℚ) = P.coeff (zwPair α) := by simp [cK, hα]
        have hP0 : P.coeff (zwPair α) = 0 := by
          rw [← hcα, hcK0]
          rfl
        rcases Finset.mem_image.mp hα with ⟨β, hβ, rfl⟩
        rw [zwPair_pairOfExp] at hP0
        exact (MvPolynomial.mem_support_iff.mp hβ) hP0
    rw [support_sum_zwPair S hcInt_ne]
    ext β
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨α, ⟨γ, hγ, rfl⟩, rfl⟩; rwa [zwPair_pairOfExp]
    · intro hβ; exact ⟨pairOfExp β, ⟨β, hβ, rfl⟩, zwPair_pairOfExp β⟩
  have hPint_mom : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (Pint ^ m) = 0 := by
    intro m hm
    apply hι_inj
    rw [← zwDiagonalMomentFunctional_map ι, map_pow, hPint_map, mul_pow, ← map_pow,
      ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, hP m hm, mul_zero, map_zero]
  have hS_eq : Pint.support.image pairOfExp = S := by rw [hPint_supp]
  have hvis : ((faceWeightPoly Pint F) ^ (B * n)).coeff 0 = 0 := by
    have hvis0 := prime_isolation_integer_vanish Pint hPint_mom c d hcd (hS_eq ▸ hS)
      (by simpa only [hS_eq] using hlam_nn) n hn
    simpa only [hS_eq] using hvis0
  have hface_map : faceWeightPoly (MvPolynomial.map ι Pint) F =
      AddMonoidAlgebra.mapRingHom ℤ ι (faceWeightPoly Pint F) :=
    (faceWeightPoly_map ι Pint F).symm
  have hD_pow_ne : (D : AlgebraicClosure ℚ) ^ (B * n) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hscale : faceWeightPoly (MvPolynomial.C (D : AlgebraicClosure ℚ) * P) F =
      LaurentPolynomial.C (D : AlgebraicClosure ℚ) * faceWeightPoly P F := by
    simp only [faceWeightPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hcoeff : (MvPolynomial.C (D : AlgebraicClosure ℚ) * P).coeff (zwPair α) =
        (D : AlgebraicClosure ℚ) * P.coeff (zwPair α) := by
      rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, smul_eq_mul]
    rw [hcoeff, map_mul]; ring
  have hzero_scaled :
      ((faceWeightPoly (MvPolynomial.C (D : AlgebraicClosure ℚ) * P) F) ^ (B * n)).coeff 0 = 0 := by
    rw [← hPint_map, hface_map, ← map_pow, AddMonoidAlgebra.coeff_mapRingHom, hvis, map_zero]
  rw [hscale, mul_pow, ← map_pow, ← LaurentPolynomial.smul_eq_C_mul,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hzero_scaled
  exact (mul_eq_zero.mp hzero_scaled).resolve_left hD_pow_ne

/-- Lemma `\ref{lem:isolation}` (Prime isolation): with `P ∈ (AlgebraicClosure ℚ)[Z, W]` having
all positive diagonal moments vanishing (`m ≥ 1`) and `λ / (c + d) ≥ 0` (`c + d > 0`), all
monomial weights occurring on the exposed face `F` share a single strict sign. -/
theorem prime_isolation (P : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hP : ∀ m : ℕ, 1 ≤ m → zwDiagonalMomentFunctional (P ^ m) = 0)
    (c d : ℤ) (hcd : 0 < c + d)
    (hS : (P.support.image pairOfExp).Nonempty)
    (hlam_nn :
      let S := P.support.image pairOfExp
      let lam := (S.image (evalForm c d)).min' (hS.image _)
      0 ≤ (lam : ℚ) / ((c + d : ℤ) : ℚ)) :
    let S := P.support.image pairOfExp
    let lam := (S.image (evalForm c d)).min' (hS.image _)
    let F := S.filter (fun α ↦ evalForm c d α = lam)
    (∀ α ∈ F, 0 < pairWeight α) ∨ (∀ α ∈ F, pairWeight α < 0) := by
  intro S lam F
  let B : ℕ := ((lam : ℚ) / ((c + d : ℤ) : ℚ)).den
  have hB_pos : 1 ≤ B := Rat.den_pos _
  have hCT : ∀ n : ℕ, 1 ≤ n → (((faceWeightPoly P F) ^ B) ^ n).coeff 0 = 0 := by
    intro n hn
    rw [← pow_mul]
    exact prime_isolation_CT_vanish P hP c d hcd hS hlam_nn n hn
  have hsign_pow := LaurentPolynomial.forall_pos_or_forall_neg_of_forall_coeff_zero_pow hCT
  have hsign : (∀ i ∈ (faceWeightPoly P F).coeff.support, 0 < i) ∨
      (∀ i ∈ (faceWeightPoly P F).coeff.support, i < 0) :=
    (LaurentPolynomial.forall_pos_or_forall_neg_of_pow (g := faceWeightPoly P F) hB_pos).mp
      hsign_pow
  have hP_F : ∀ α ∈ F, P.coeff (zwPair α) ≠ 0 := by
    intro α hα
    have hαS : α ∈ S := Finset.filter_subset _ _ hα
    rcases Finset.mem_image.mp hαS with ⟨β, hβ, rfl⟩
    rw [zwPair_pairOfExp]
    exact MvPolynomial.mem_support_iff.mp hβ
  have hF_const : ∀ α ∈ F, evalForm c d α = lam := fun α hα ↦ (Finset.mem_filter.mp hα).2
  have hsupp : (faceWeightPoly P F).coeff.support = F.image pairWeight :=
    faceWeightPoly_support hP_F hcd.ne' hF_const
  rw [hsupp] at hsign
  rcases hsign with hpos | hneg
  · left; intro α hα; exact hpos (pairWeight α) (Finset.mem_image.mpr ⟨α, hα, rfl⟩)
  · right; intro α hα; exact hneg (pairWeight α) (Finset.mem_image.mpr ⟨α, hα, rfl⟩)

end Papers.arxiv_2607_23887
