module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myriam AbiHabib, Ayman Badawi, "The
   $n$-total graph of an integral domain", arXiv:2601.10845, https://arxiv.org/abs/2601.10845.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2601_10845.Defs
public import Papers.arxiv_2601_10845.GraphMetrics
public import Papers.arxiv_2601_10845.DomainConnectivity
public import Papers.arxiv_2601_10845.ComplementDiameter
public import Papers.arxiv_2601_10845.FiniteFieldCase
public import Papers.arxiv_2601_10845.ProductAndGirth
public import Papers.arxiv_2601_10845.PrescribedDiameter

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counterexamples, Literal Refutations, and Non-Vacuity Witnesses for $n$-Total Graphs

Statement-discrepancy counterexamples, literal refutations under all standing hypotheses, and
unconditional non-degenerate joint-hypothesis non-vacuity witnesses for M. AbiHabib and A. Badawi,
*The $n$-total graph of an integral domain* (`arXiv:2601.10845v1`).

## Main declarations

* Counterexamples and literal refutations: `section_1_cross_edge_literal_refutation`,
  `section_1_cross_edge_domain_literal_refutation`, `example_2_7_sharpness_not_connected`,
  `not_connected_nTotalGraph_int_three_seven_two`, `remark_2_13_2_literal_refutation`,
  `nTotalGraph_int_two_three_two_edist_ne_ediam`,
  `exists_three_primes_pi_fst_connected_not_coprime`,
  `exists_two_primes_pi_fst_coprime_not_connected`, `theorem_2_28_literal_refutation`,
  `theorem_2_28_odd_literal_refutation`.
* Non-degenerate joint-hypothesis non-vacuity witnesses: `witness_finiteField_char_two`,
  `witness_finiteField_char_ne_two_connected`, `witness_prod_prime_not_connected`,
  `witness_maximal_union_odd`, `witness_domain_coprime_even_pow_neg_one`,
  `witness_induce_compl_connected_odd`, `witness_induce_compl_connected_even_pow_neg_one`,
  `witness_sub_two_le_ediam_compl`, `witness_pi_distinct_coord_even_pow_neg_one`,
  `witness_domain_induce_compl_egirth`.
-/

public section

namespace Papers.arxiv_2601_10845

open SimpleGraph

private def zmod37 : Fin 2 → Type := Fin.cases (ZMod 3) (fun _ ↦ ZMod 7)
private def zmod35 : Fin 2 → Type := Fin.cases (ZMod 3) (fun _ ↦ ZMod 5)

private lemma zmod_isDomain (p : ℕ) (hp : p.Prime) : IsDomain (ZMod p) :=
  let _ : Fact p.Prime := ⟨hp⟩; inferInstance

private lemma zmod_bot_isPrime (p : ℕ) (hp : p.Prime) : (⊥ : Ideal (ZMod p)).IsPrime :=
  let _ : Fact p.Prime := ⟨hp⟩; Ideal.isPrime_bot

private local instance instCommRingZMod37 (i : Fin 2) : CommRing (zmod37 i) :=
  Fin.cases (inferInstanceAs (CommRing (ZMod 3)))
    (fun _ ↦ inferInstanceAs (CommRing (ZMod 7))) i

private local instance instIsDomainZMod37 (i : Fin 2) : IsDomain (zmod37 i) :=
  @Fin.cases 1 (fun j ↦ @IsDomain (zmod37 j) (instCommRingZMod37 j).toSemiring)
    (zmod_isDomain 3 (by decide)) (fun _ ↦ zmod_isDomain 7 (by decide)) i

private local instance instCommRingZMod35 (i : Fin 2) : CommRing (zmod35 i) :=
  Fin.cases (inferInstanceAs (CommRing (ZMod 3)))
    (fun _ ↦ inferInstanceAs (CommRing (ZMod 5))) i

private local instance instIsDomainZMod35 (i : Fin 2) : IsDomain (zmod35 i) :=
  @Fin.cases 1 (fun j ↦ @IsDomain (zmod35 j) (instCommRingZMod35 j).toSemiring)
    (zmod_isDomain 3 (by decide)) (fun _ ↦ zmod_isDomain 5 (by decide)) i

section Helpers

private lemma zmod5_poly_isDomain : IsDomain (Polynomial (ZMod 5)) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩; inferInstance

private lemma int_span_prime_isPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

private lemma int_span_prime_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_iff_prime.mpr (Nat.prime_iff_prime_int.mp hp))

private lemma int_pair_pairwise_incomp {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Pairwise (fun i j : Fin 2 ↦
      ¬ ![Ideal.span {(p : ℤ)}, Ideal.span {(q : ℤ)}] i ≤
        ![Ideal.span {(p : ℤ)}, Ideal.span {(q : ℤ)}] j) := by
  intro i j hij hle
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl))))).symm
  · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hle (Ideal.subset_span rfl)))))
  · exact hij rfl

private lemma fin2_iUnion_eq {R : Type*} [Semiring R] (P₀ P₁ : Ideal R) :
    (⋃ i : Fin 2, ((![P₀, P₁] i : Ideal R) : Set R)) = (P₀ : Set R) ∪ P₁ := by
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩

private lemma mem_span_X_zmod5_iff {f : Polynomial (ZMod 5)} :
    f ∈ Ideal.span {Polynomial.X} ↔ f.eval 0 = 0 := by
  rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]

private lemma mem_span_X_sub_one_zmod5_iff {f : Polynomial (ZMod 5)} :
    f ∈ Ideal.span {Polynomial.X - 1} ↔ f.eval 1 = 0 := by
  rw [Ideal.mem_span_singleton,
    show Polynomial.X - (1 : Polynomial (ZMod 5)) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]

private lemma zmod5_poly_span_X_isPrime :
    (Ideal.span {(Polynomial.X : Polynomial (ZMod 5))}).IsPrime :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  (show Ideal.span {(Polynomial.X : Polynomial (ZMod 5))} =
    RingHom.ker (Polynomial.evalRingHom (0 : ZMod 5)) from
      Ideal.ext fun _ ↦ mem_span_X_zmod5_iff) ▸ RingHom.ker_isPrime _

private lemma zmod5_poly_span_X_sub_one_isPrime :
    (Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) - 1}).IsPrime :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  (show Ideal.span {(Polynomial.X : Polynomial (ZMod 5)) - 1} =
    RingHom.ker (Polynomial.evalRingHom (1 : ZMod 5)) from
      Ideal.ext fun _ ↦ mem_span_X_sub_one_zmod5_iff) ▸ RingHom.ker_isPrime _

private lemma zmod5_poly_pair_incomp :
    let P₀ : Ideal (Polynomial (ZMod 5)) := Ideal.span {Polynomial.X}
    let P₁ : Ideal (Polynomial (ZMod 5)) := Ideal.span {Polynomial.X - 1}
    Pairwise (fun i j : Fin 2 ↦ ¬ ![P₀, P₁] i ≤ ![P₀, P₁] j) := by
  intro P₀ P₁ i j hij hle
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have hmem := mem_span_X_sub_one_zmod5_iff.mp (hle (Ideal.subset_span rfl))
    rw [Polynomial.eval_X] at hmem; exact (by decide : (1 : ZMod 5) ≠ 0) hmem
  · have hmem := mem_span_X_zmod5_iff.mp (hle (Ideal.subset_span rfl))
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub, neg_eq_zero] at hmem
    exact (by decide : (1 : ZMod 5) ≠ 0) hmem
  · exact hij rfl

private lemma not_connected_int_two_primes_two (p q : ℕ)
    (hp : ∀ z : ZMod p, (1 : ZMod p) ^ 2 + z ^ 2 ≠ 0)
    (hq : ∀ z : ZMod q, (1 : ZMod q) ^ 2 + z ^ 2 ≠ 0) :
    ¬ (nTotalGraph ℤ ((Ideal.span {(p : ℤ)} : Set ℤ) ∪ Ideal.span {(q : ℤ)}) 2).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 1 0
  cases w with
  | @cons _ y _ hadj _ =>
    rw [nTotalGraph_adj] at hadj
    have step : ∀ (r : ℕ) (hr : ∀ z : ZMod r, (1 : ZMod r) ^ 2 + z ^ 2 ≠ 0),
        (1 : ℤ) ^ 2 + y ^ 2 ∈ Ideal.span {(r : ℤ)} → False := fun r hr h ↦ by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr (Ideal.mem_span_singleton.mp h)
      exact hr (y : ZMod r) (by simpa using hz)
    exact hadj.2.elim (step p hp) (step q hq)

private lemma int_pair_isPrime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (i : Fin 2) :
    (![Ideal.span {(p : ℤ)}, Ideal.span {(q : ℤ)}] i).IsPrime := by
  fin_cases i <;> exact int_span_prime_isPrime (by assumption)

private lemma int_two_three_compl_mem {z : ℤ} (h2 : ¬ 2 ∣ z) (h3 : ¬ 3 ∣ z) :
    z ∈ (⋃ i : Fin 2,
      ((![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}] i : Ideal ℤ) : Set ℤ))ᶜ := by
  intro hz
  rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
  fin_cases i <;> [exact h2 (Ideal.mem_span_singleton.mp hi);
    exact h3 (Ideal.mem_span_singleton.mp hi)]

private lemma int_two_three_compl_nontriv :
    Nontrivial ↥(⋃ i : Fin 2,
      ((![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}] i : Ideal ℤ) : Set ℤ))ᶜ :=
  ⟨⟨⟨1, int_two_three_compl_mem (by omega) (by omega)⟩,
    ⟨5, int_two_three_compl_mem (by omega) (by omega)⟩, by norm_num [Subtype.ext_iff]⟩⟩

end Helpers

section CounterexamplesAndRefutations

/-- Counterexample showing that for even `n`, the union `D` of two incomparable prime ideals in a
finite product of integral domains need not be an ideal even when no edge of `n-TG(R)` crosses
between `D` and `R \ D`. -/
theorem section_1_cross_edge_literal_refutation :
    ¬ (∀ (k : ℕ), 1 ≤ k →
      ∀ (R : Fin k → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal (Π i, R i)),
      (∀ j, (P j).IsPrime) → Pairwise (fun a b ↦ ¬ P a ≤ P b) →
      (¬ ∃ I : Ideal (Π i, R i), (I : Set (Π i, R i)) = ⋃ j, (P j : Set (Π i, R i))) →
      ∀ n : ℕ, 1 ≤ n →
        ∃ x ∈ ⋃ j, (P j : Set (Π i, R i)), ∃ y ∉ ⋃ j, (P j : Set (Π i, R i)),
          (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).Adj x y) := by
  refine fun h ↦ ?_
  let P₀ : Ideal (Π i, zmod37 i) := Ideal.comap (Pi.evalRingHom zmod37 0) (⊥ : Ideal (ZMod 3))
  let P₁ : Ideal (Π i, zmod37 i) := Ideal.comap (Pi.evalRingHom zmod37 1) (⊥ : Ideal (ZMod 7))
  let P : Fin 2 → Ideal (Π i, zmod37 i) := Fin.cases P₀ (fun _ ↦ P₁)
  have hP : ∀ j, (P j).IsPrime := fun j ↦ by
    fin_cases j <;> exact (zmod_bot_isPrime _ (by decide)).comap _
  let e₀ : Π i, zmod37 i := Fin.cases (1 : ZMod 3) (fun _ ↦ (0 : ZMod 7))
  let e₁ : Π i, zmod37 i := Fin.cases (0 : ZMod 3) (fun _ ↦ (1 : ZMod 7))
  have hincomp : Pairwise (fun a b ↦ ¬ P a ≤ P b) := fun a b hab hle ↦ by
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact (by decide : (1 : ZMod 7) ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp
        (hle (show e₁ ∈ P 0 from Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)))))
    · exact (by decide : (1 : ZMod 3) ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp
        (hle (show e₀ ∈ P 1 from Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)))))
    · exact hab rfl
  have hnot : ¬ ∃ I : Ideal (Π i, zmod37 i),
      (I : Set (Π i, zmod37 i)) = ⋃ j, (P j : Set (Π i, zmod37 i)) := by
    rintro ⟨I, hI⟩
    have hsum : e₀ + e₁ ∈ ⋃ j, (P j : Set (Π i, zmod37 i)) := by
      rw [← hI, SetLike.mem_coe]
      refine I.add_mem ?_ ?_ <;> rw [← SetLike.mem_coe, hI, Set.mem_iUnion]
      · exact ⟨1, Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)⟩
      · exact ⟨0, Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)⟩
    rcases Set.mem_iUnion.mp hsum with ⟨j, hj⟩
    fin_cases j
    · exact (by decide : (1 : ZMod 3) + 0 ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp hj))
    · exact (by decide : (0 : ZMod 7) + 1 ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp hj))
  obtain ⟨x, _, y, hy, hadj⟩ := h 2 (by omega) zmod37 2 le_rfl P hP hincomp hnot 2 (by omega)
  have hy0 : (y 0 : ZMod 3) ≠ 0 := fun h0 ↦ hy (Set.mem_iUnion.mpr ⟨0, Ideal.mem_bot.mpr h0⟩)
  have hy1 : (y 1 : ZMod 7) ≠ 0 := fun h1 ↦ hy (Set.mem_iUnion.mpr ⟨1, Ideal.mem_bot.mpr h1⟩)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((nTotalGraph_adj _ _ _).mp hadj).2
  fin_cases j
  · exact (by decide : ∀ a b : ZMod 3, b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0) (x 0) (y 0) hy0 hj
  · exact (by decide : ∀ a b : ZMod 7, b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0) (x 1) (y 1) hy1 hj

/-- Literal refutation of the Section 1 cross-edge statement even over a single integral domain,
witnessed on `ℤ` with `P = ![3ℤ, 7ℤ]` and `n = 2`. -/
theorem section_1_cross_edge_domain_literal_refutation :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal R),
      (∀ j, (P j).IsPrime) → Pairwise (fun a b ↦ ¬ P a ≤ P b) →
      (¬ ∃ I : Ideal R, (I : Set R) = ⋃ j, (P j : Set R)) →
      ∀ n : ℕ, 1 ≤ n → ∃ x ∈ ⋃ j, (P j : Set R), ∃ y ∉ ⋃ j, (P j : Set R),
        (nTotalGraph R (⋃ j, (P j : Set R)) n).Adj x y) := by
  intro h
  let P : Fin 2 → Ideal ℤ := ![Ideal.span {(3 : ℤ)}, Ideal.span {(7 : ℤ)}]
  have hP := int_pair_isPrime (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
  have hincomp := int_pair_pairwise_incomp (p := 3) (q := 7) (by decide) (by decide) (by decide)
  have hnot : ¬ ∃ I : Ideal ℤ, (I : Set ℤ) = ⋃ j, (P j : Set ℤ) := by
    rintro ⟨I, hI⟩
    have h10 : (10 : ℤ) ∈ ⋃ j, (P j : Set ℤ) := by
      rw [← hI, SetLike.mem_coe, show (10 : ℤ) = 3 + 7 by norm_num]
      refine I.add_mem ?_ ?_ <;> rw [← SetLike.mem_coe, hI, Set.mem_iUnion]
      · exact ⟨0, Ideal.subset_span rfl⟩
      · exact ⟨1, Ideal.subset_span rfl⟩
    rw [fin2_iUnion_eq] at h10
    rcases h10 with h3 | h3 <;> rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h3 <;> omega
  obtain ⟨x, _, y, hy, hadj⟩ := h ℤ 2 le_rfl P hP hincomp hnot 2 (by omega)
  have hmod : ∀ {p : ℕ} (j : Fin 2), P j = Ideal.span {(p : ℤ)} →
      (∀ a b : ZMod p, b ≠ 0 → a ^ 2 + b ^ 2 ≠ 0) → x ^ 2 + y ^ 2 ∈ P j → False := by
    intro p j hj hz hmem
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Ideal.mem_span_singleton.mp (hj ▸ hmem))
    push_cast at h0
    exact hz (x : ZMod p) (y : ZMod p) (fun h0y ↦ hy (Set.mem_iUnion.mpr ⟨j, hj ▸
      Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp h0y)⟩)) h0
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ((nTotalGraph_adj _ _ _).mp hadj).2
  fin_cases j <;> [exact hmod 0 rfl (by decide) hj; exact hmod 1 rfl (by decide) hj]

/-- Sharpness over `ZMod 7`: `7` is an odd prime, yet for `n = 2`, the induced subgraph
`2-TG(ZMod 7 \ {0})` is edgeless (`⊥`) and therefore disconnected. -/
theorem example_2_7_sharpness_not_connected :
    (7 : ℕ).Prime ∧ 7 ≠ 2 ∧
      ((nTotalGraph (ZMod 7) {0} 2).induce ({0} : Set (ZMod 7))ᶜ = ⊥) ∧
      ¬ ((nTotalGraph (ZMod 7) {0} 2).induce ({0} : Set (ZMod 7))ᶜ).Connected := by
  have hntriv : Nontrivial ↥({0} : Set (ZMod 7))ᶜ := ⟨⟨⟨1, by decide⟩, ⟨2, by decide⟩,
    fun h ↦ (by decide : (1 : ZMod 7) ≠ 2) (congrArg Subtype.val h)⟩⟩
  have hodd : Odd ((Fintype.card (ZMod 7) - 1) / Nat.gcd 2 (Fintype.card (ZMod 7) - 1)) := by
    rw [ZMod.card 7]; decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ringChar.eq (ZMod 7) 7]; decide
  have hbot : (nTotalGraph (ZMod 7) {0} 2).induce ({0} : Set (ZMod 7))ᶜ = ⊥ :=
    (nTotalGraph_induce_compl_zero_eq_bot_iff (ZMod 7) hchar (by omega : 1 ≤ 2)).mpr hodd
  exact ⟨by decide, by decide, hbot, fun hc ↦ @not_connected_bot _ hntriv (hbot ▸ hc)⟩

/-- Over `ℤ` with `D = 3ℤ ∪ 7ℤ`: `ℤ` is an integral domain, `3ℤ` and `7ℤ` are incomparable prime
ideals, `7 + (-6) = 1` with `7, -6 ∈ D`, yet `2-TG(ℤ)` is disconnected. -/
theorem not_connected_nTotalGraph_int_three_seven_two :
    let P₀ : Ideal ℤ := Ideal.span {(3 : ℤ)}
    let P₁ : Ideal ℤ := Ideal.span {(7 : ℤ)}
    let D : Set ℤ := (P₀ : Set ℤ) ∪ P₁
    IsDomain ℤ ∧ P₀.IsPrime ∧ P₁.IsPrime ∧ ¬ P₀ ≤ P₁ ∧ ¬ P₁ ≤ P₀ ∧
      (7 : ℤ) ∈ D ∧ (-6 : ℤ) ∈ D ∧ (7 : ℤ) + (-6) = 1 ∧
      ¬ (nTotalGraph ℤ D 2).Connected := by
  intro P₀ P₁ D
  have hincomp := int_pair_pairwise_incomp (p := 3) (q := 7) (by decide) (by decide) (by decide)
  exact ⟨inferInstance, int_span_prime_isPrime (by decide), int_span_prime_isPrime (by decide),
    hincomp (by decide : (0 : Fin 2) ≠ 1), hincomp (by decide : (1 : Fin 2) ≠ 0),
    Or.inr (Ideal.subset_span rfl), Or.inl (Ideal.mem_span_singleton.mpr ⟨-2, by norm_num⟩),
    by norm_num, not_connected_int_two_primes_two 3 7 (by decide) (by decide)⟩

/-- Literal refutation of the unconditional equivalence between connectivity of `n-TG(R)` and
writing `1` as a finite sum from `D = ⋃ i, P i`, witnessed by `ℤ`, `D = 3ℤ ∪ 7ℤ`, and `n = 2`. -/
theorem remark_2_13_2_literal_refutation :
    ¬ (∀ (R : Type) [CommRing R] [IsDomain R] (k : ℕ), 2 ≤ k → ∀ (P : Fin k → Ideal R),
      (∀ i, (P i).IsPrime) → Pairwise (fun i j ↦ ¬ P i ≤ P j) →
      ∀ n : ℕ, 1 ≤ n →
        ((nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ↔
          ∃ m : ℕ, ∃ x : Fin m → R, (∀ r, x r ∈ ⋃ i, (P i : Set R)) ∧ ∑ r, x r = 1)) := by
  intro h
  obtain ⟨_, hP0, hP1, _, _, h7, hm6, hsum, hnconn⟩ := not_connected_nTotalGraph_int_three_seven_two
  let P : Fin 2 → Ideal ℤ := ![Ideal.span {(3 : ℤ)}, Ideal.span {(7 : ℤ)}]
  have hP : ∀ i, (P i).IsPrime := fun i ↦ by fin_cases i <;> [exact hP0; exact hP1]
  have hiff := h ℤ 2 le_rfl P hP
    (int_pair_pairwise_incomp (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) (by decide)) 2
    (by omega)
  rw [fin2_iUnion_eq (Ideal.span {(3 : ℤ)}) (Ideal.span {(7 : ℤ)})] at hiff
  exact hnconn (hiff.mpr ⟨2, ![7, -6], fun r ↦ by fin_cases r <;> [exact h7; exact hm6],
    by simp [Fin.sum_univ_two, hsum]⟩)

/-- Over `ℤ` with `D = 2ℤ ∪ 3ℤ` and `n = 2`, `2-TG(ℤ)` has `edist 0 1 = 2` while `ediam = 3`
(showing `ediam ≠ edist 0 1` in general for even `n`), and `((2-TG(ℤ)).induce Dᶜ).ediam = 1`. -/
theorem nTotalGraph_int_two_three_two_edist_ne_ediam :
    let P₀ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let P₁ : Ideal ℤ := Ideal.span {(3 : ℤ)}
    let D : Set ℤ := (P₀ : Set ℤ) ∪ P₁
    (nTotalGraph ℤ D 2).edist 0 1 = 2 ∧ (nTotalGraph ℤ D 2).ediam = 3 ∧
      (nTotalGraph ℤ D 2).ediam ≠ (nTotalGraph ℤ D 2).edist 0 1 ∧
      ((nTotalGraph ℤ D 2).induce Dᶜ).ediam = 1 := by
  intro P₀ P₁ D
  let G := nTotalGraph ℤ D 2
  have hadj0 : ∀ {u : ℤ}, u ∈ D → u ≠ 0 → G.Adj 0 u := fun {u} hu hu0 ↦
    (nTotalGraph_adj ℤ D 2).mpr ⟨Ne.symm hu0, by
      rw [zero_pow (by omega : 2 ≠ 0), zero_add]
      exact hu.elim (fun h ↦ Or.inl (Ideal.pow_mem_of_mem P₀ h 2 (by omega)))
        (fun h ↦ Or.inr (Ideal.pow_mem_of_mem P₁ h 2 (by omega)))⟩
  have hadj03 : G.Adj 0 3 := hadj0 (Or.inr (Ideal.subset_span rfl)) (by norm_num)
  have hadj31 : G.Adj 3 1 := (nTotalGraph_adj ℤ D 2).mpr
    ⟨by norm_num, Or.inl (Ideal.mem_span_singleton.mpr ⟨5, by norm_num⟩)⟩
  have hedist01 : G.edist 0 1 = 2 := by
    refine le_antisymm ((edist_le (Walk.cons hadj03 (Walk.cons hadj31 .nil))).trans_eq (by simp)) ?_
    by_contra! hlt
    refine (edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one
      (show G.edist 0 1 < 1 + 1 from hlt))).elim (fun h ↦ ?_) (by norm_num)
    rcases (nTotalGraph_adj ℤ D 2).mp h |>.2 with h2 | h2 <;>
      rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h2 <;> omega
  have hadj3_compl : ∀ {v : ℤ}, v ∈ Dᶜ → G.Adj 3 v := fun {v} hv ↦ by
    have hv3 : ¬ (3 : ℤ) ∣ v := fun hd ↦ hv (Or.inr (Ideal.mem_span_singleton.mpr hd))
    have hv2 : ¬ (2 : ℤ) ∣ v := fun hd ↦ hv (Or.inl (Ideal.mem_span_singleton.mpr hd))
    obtain ⟨q, hq⟩ : ∃ q : ℤ, v = 2 * q + 1 := ⟨v / 2, by omega⟩
    exact (nTotalGraph_adj ℤ D 2).mpr ⟨fun h ↦ hv3 (h ▸ dvd_refl 3),
      Or.inl (Ideal.mem_span_singleton.mpr ⟨2 * q ^ 2 + 2 * q + 5, by rw [hq]; ring⟩)⟩
  have hadj_compl_pair : ∀ {u v : ℤ}, u ∈ Dᶜ → v ∈ Dᶜ → u ≠ v → G.Adj u v :=
    fun {u v} hu hv hne ↦ by
      have hu2 : ¬ (2 : ℤ) ∣ u := fun hd ↦ hu (Or.inl (Ideal.mem_span_singleton.mpr hd))
      have hv2 : ¬ (2 : ℤ) ∣ v := fun hd ↦ hv (Or.inl (Ideal.mem_span_singleton.mpr hd))
      obtain ⟨a, ha⟩ : ∃ a : ℤ, u = 2 * a + 1 := ⟨u / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : ℤ, v = 2 * b + 1 := ⟨v / 2, by omega⟩
      exact (nTotalGraph_adj ℤ D 2).mpr ⟨hne, Or.inl (Ideal.mem_span_singleton.mpr
        ⟨2 * a ^ 2 + 2 * a + 2 * b ^ 2 + 2 * b + 1, by rw [ha, hb]; ring⟩)⟩
  have hed0 : ∀ {x : ℤ}, x ∈ D → G.edist x 0 ≤ 1 := fun {x} hx ↦
    if hx0 : x = 0 then by subst hx0; simp
    else (edist_eq_one_iff_adj.mpr (hadj0 hx hx0).symm).le
  have hed_compl0 : ∀ {y : ℤ}, y ∈ Dᶜ → G.edist 0 y ≤ 2 := fun {y} hy ↦
    G.edist_triangle.trans (add_le_add (edist_eq_one_iff_adj.mpr hadj03).le
      (edist_eq_one_iff_adj.mpr (hadj3_compl hy)).le)
  have hdiam_le : G.ediam ≤ 3 := ediam_le_of_edist_le fun x y ↦ by
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · exact G.edist_triangle.trans ((add_le_add (hed0 hx) (edist_comm ▸ hed0 hy)).trans (by decide))
    · exact G.edist_triangle.trans (add_le_add (hed0 hx) (hed_compl0 hy))
    · rw [edist_comm]; exact G.edist_triangle.trans (add_le_add (hed0 hy) (hed_compl0 hx))
    · exact if hxy : x = y then by subst hxy; simp
        else (edist_eq_one_iff_adj.mpr (hadj_compl_pair hx hy hxy)).le.trans (by decide)
  have hno_mid : ∀ w : ℤ, ¬ (G.Adj 2 w ∧ G.Adj w 1) := fun w ⟨h2w, hw1⟩ ↦ by
    rw [nTotalGraph_adj] at h2w hw1
    have hz3 : ∀ a : ℤ, (a ^ 2 + 1 : ℤ) ∈ P₁ → False := fun a ha ↦ by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Ideal.mem_span_singleton.mp ha)
      push_cast at h0
      exact (by decide : ∀ z : ZMod 3, (1 : ZMod 3) + z ^ 2 ≠ 0) (a : ZMod 3)
        (by simpa [add_comm] using h0)
    rcases h2w.2 with h2w2 | h2w3 <;> rcases hw1.2 with hw12 | hw13
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h2w2 hw12; omega
    · exact hz3 w hw13
    · exact hz3 w (by convert P₁.sub_mem h2w3 (Ideal.subset_span rfl) using 1; ring)
    · exact hz3 w hw13
  have h3_le : (3 : ℕ∞) ≤ G.edist 2 1 := by
    by_contra! hlt
    have hle2 : G.edist 2 1 ≤ 2 := Order.le_of_lt_add_one (show G.edist 2 1 < 2 + 1 from hlt)
    obtain ⟨p, hplen⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hle2)
    have hp_le : p.length ≤ 2 := by rw [← hplen] at hle2; exact_mod_cast hle2
    cases p with
    | @cons _ w _ hadj rest => cases rest with
      | nil => rcases (nTotalGraph_adj ℤ D 2).mp hadj |>.2 with h2 | h2 <;>
          rw [SetLike.mem_coe, Ideal.mem_span_singleton] at h2 <;> omega
      | @cons _ _ _ hadj2 rest2 => cases rest2 with
        | nil => exact hno_mid w ⟨hadj, hadj2⟩
        | cons _ _ => simp only [Walk.length_cons] at hp_le; omega
  have hdiam : G.ediam = 3 := le_antisymm hdiam_le (h3_le.trans edist_le_ediam)
  have hntriv : Nontrivial ↑Dᶜ := by
    dsimp only [D]; rw [← fin2_iUnion_eq P₀ P₁]; exact int_two_three_compl_nontriv
  have hcdiam : (G.induce Dᶜ).ediam = 1 := by
    rw [ediam_eq_one]; ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [top_adj, ne_eq, Subtype.ext_iff]
    exact ⟨fun h ↦ h.1, fun hne ↦ (nTotalGraph_adj ℤ D 2).mp (hadj_compl_pair hu hv hne)⟩
  exact ⟨hedist01, hdiam, by rw [hedist01, hdiam]; decide, hcdiam⟩

/-- Witness on `R = (ZMod 2)[X₀, X₁] × (ZMod 2)[X₀, X₁]` with three pairwise incomparable prime
ideals in the first factor: `n-TG(R)` is connected for every `n ≥ 1`, yet no two of the prime
ideals are coprime. -/
theorem exists_three_primes_pi_fst_connected_not_coprime :
    ∃ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, IsDomain (R i)) (ℓ : ℕ) (_ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
      (∀ r, (P r).IsPrime) ∧ Pairwise (fun r s ↦ ¬ P r ≤ P s) ∧
      (∀ r s, ¬ IsCoprime (P r) (P s)) ∧
      ∀ n : ℕ, 1 ≤ n →
        (nTotalGraph (Π i, R i)
          (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
          n).Connected := by
  let S := MvPolynomial (Fin 2) (ZMod 2)
  let R : Fin 2 → Type := fun _ ↦ S
  let P : Fin 3 → Ideal (R 0) := mvPolyPrimeFamily 2
  obtain ⟨hspan, _⟩ := minSpanSize_mvPolyPrimeFamily 2
  refine ⟨2, le_rfl, R, fun _ ↦ inferInstance, fun _ ↦ inferInstance, 3, by omega, P,
    isPrime_mvPolyPrimeFamily (by omega), pairwise_incomp_mvPolyPrimeFamily 2, ?_, fun n hn ↦ ?_⟩
  · intro r s hcop
    obtain ⟨t, htr, hts⟩ : ∃ t : Fin 3, r ≠ t ∧ s ≠ t := by fin_cases r <;> fin_cases s <;> decide
    obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have h1 : MvPolynomial.eval (mvPolyEvalPoint 2 t) (a + b) = 1 := by rw [hab, map_one]
    rw [map_add, eval_eq_zero_of_mem_mvPolyPrimeFamily htr ha,
      eval_eq_zero_of_mem_mvPolyPrimeFamily hts hb, add_zero] at h1
    exact zero_ne_one h1
  · have hu : ∃ u : R 0, u ^ n = -1 := ⟨1, by rw [one_pow, zmod2_neg_eq_self_mvPoly]⟩
    exact (nTotalGraph_pi_fst_connected_iff_of_pow_eq_neg_one (by omega : 1 ≤ 2) R (by omega) P
      hn hu).mpr hspan

/-- Witness on `R = ℤ × ℤ` with coprime prime ideals `3ℤ` and `7ℤ` in the first factor: the
primes are pairwise coprime, yet `2-TG(R)` is disconnected. -/
theorem exists_two_primes_pi_fst_coprime_not_connected :
    ∃ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, IsDomain (R i)) (ℓ : ℕ) (_ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
      (∀ r, (P r).IsPrime) ∧ Pairwise (fun r s ↦ ¬ P r ≤ P s) ∧
      (∀ r s, r ≠ s → IsCoprime (P r) (P s)) ∧
      ∃ n : ℕ, 1 ≤ n ∧
        ¬ (nTotalGraph (Π i, R i)
          (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
          n).Connected := by
  let R : Fin 2 → Type := fun _ ↦ ℤ
  let P : Fin 2 → Ideal (R 0) := ![Ideal.span {(3 : ℤ)}, Ideal.span {(7 : ℤ)}]
  have hP : ∀ r, (P r).IsPrime := fun r ↦ by
    fin_cases r <;> exact int_span_prime_isPrime (by decide)
  have hincomp := int_pair_pairwise_incomp (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
    (by decide)
  have hcop01 : IsCoprime (P 0) (P 1) := Ideal.isCoprime_iff_exists.mpr
    ⟨-6, Ideal.mem_span_singleton.mpr ⟨-2, by norm_num⟩, 7, Ideal.subset_span rfl, by norm_num⟩
  refine ⟨2, le_rfl, R, fun _ ↦ inferInstance, fun _ ↦ inferInstance, 2, le_rfl, P, hP, hincomp,
    fun r s hrs ↦ ?_, 2, by omega, ?_⟩
  · fin_cases r <;> fin_cases s <;> first | exact absurd rfl hrs | exact hcop01 | exact hcop01.symm
  · have hpi : (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i))) =
        {x : Π i, R i | x ⟨0, by omega⟩ ∈ ⋃ j, (P j : Set ℤ)} := by ext x; simp
    have h0 : (0 : ℤ) ∈ ⋃ j, (P j : Set ℤ) := Set.mem_iUnion.mpr ⟨0, (P 0).zero_mem⟩
    rw [hpi, nTotalGraph_pi_coord_connected_iff R ⟨0, by omega⟩ h0 (by omega : 1 ≤ 2),
      fin2_iUnion_eq (Ideal.span {(3 : ℤ)}) (Ideal.span {(7 : ℤ)})]
    exact not_connected_int_two_primes_two 3 7 (by decide) (by decide)

/-- Literal refutation of both the existential and universal coprimality readings of connectivity
over first-coordinate prime-ideal pullbacks in a product of integral domains under all standing
hypotheses. -/
theorem theorem_2_28_literal_refutation :
    (¬ ∀ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
        (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
        (∀ r, (P r).IsPrime) → Pairwise (fun r s ↦ ¬ P r ≤ P s) → ∀ n : ℕ, 1 ≤ n →
          ((nTotalGraph (Π i, R i)
            (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
            n).Connected ↔ ∃ r s, IsCoprime (P r) (P s))) ∧
    (¬ ∀ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
        (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
        (∀ r, (P r).IsPrime) → Pairwise (fun r s ↦ ¬ P r ≤ P s) → ∀ n : ℕ, 1 ≤ n →
          ((nTotalGraph (Π i, R i)
            (⋃ j, (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
            n).Connected ↔ ∀ r s, r ≠ s → IsCoprime (P r) (P s))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk, R, iC, iD, ℓ, hℓ, P, hP, hin, hnc, hc⟩ :=
      exists_three_primes_pi_fst_connected_not_coprime
    obtain ⟨r, s, hcop⟩ := (@h k hk R iC iD ℓ hℓ P hP hin 1 le_rfl).mp (hc 1 le_rfl)
    exact hnc r s hcop
  · obtain ⟨k, hk, R, iC, iD, ℓ, hℓ, P, hP, hin, hcop, n, hn, hnconn⟩ :=
      exists_two_primes_pi_fst_coprime_not_connected
    exact hnconn ((@h k hk R iC iD ℓ hℓ P hP hin n hn).mpr hcop)

/-- Literal refutation of both coprimality readings of Theorem 2.28 when `n` is restricted to
`Odd n`, witnessed at `n = 1` by `exists_three_primes_pi_fst_connected_not_coprime`. -/
theorem theorem_2_28_odd_literal_refutation :
    (¬ ∀ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
        (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
        (∀ r, (P r).IsPrime) → Pairwise (fun r s ↦ ¬ P r ≤ P s) → ∀ n : ℕ, Odd n →
          ((nTotalGraph (Π i, R i) (⋃ j,
            (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
            n).Connected ↔ ∃ r s, IsCoprime (P r) (P s))) ∧
    (¬ ∀ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
        (ℓ : ℕ), 2 ≤ ℓ → ∀ (P : Fin ℓ → Ideal (R ⟨0, by omega⟩)),
        (∀ r, (P r).IsPrime) → Pairwise (fun r s ↦ ¬ P r ≤ P s) → ∀ n : ℕ, Odd n →
          ((nTotalGraph (Π i, R i) (⋃ j,
            (Ideal.comap (Pi.evalRingHom R ⟨0, by omega⟩) (P j) : Set (Π i, R i)))
            n).Connected ↔ ∀ r s, r ≠ s → IsCoprime (P r) (P s))) := by
  obtain ⟨k, hk, R, iC, iD, ℓ, hℓ, P, hP, hin, hnc, hc⟩ :=
    exists_three_primes_pi_fst_connected_not_coprime
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, s, hcop⟩ := (@h k hk R iC iD ℓ hℓ P hP hin 1 (by decide)).mp (hc 1 le_rfl)
    exact hnc r s hcop
  · exact hnc ⟨0, by omega⟩ ⟨1, by omega⟩ (((@h k hk R iC iD ℓ hℓ P hP hin 1 (by decide)).mp
      (hc 1 le_rfl)) _ _ (by simp [Fin.ext_iff]))

end CounterexamplesAndRefutations

section NonVacuityWitnesses

/-- Unconditional non-degenerate witness for the characteristic-`2` finite-field decomposition
theorems on `GaloisField 2 2` with `n = 3`. -/
theorem witness_finiteField_char_two :
    ∃ (R : Type) (_ : Field R) (_ : Fintype R) (n : ℕ),
      2 < Fintype.card R ∧ ringChar R = 2 ∧ 1 ≤ n ∧
      Nonempty (((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ) ≃g
        sigmaSum (fun _ : Fin ((Fintype.card R - 1) /
          Nat.gcd n (Fintype.card R - 1)) ↦
          completeGraph (Fin (Nat.gcd n (Fintype.card R - 1))))) ∧
      Nonempty (nTotalGraph R {0} n ≃g
        (sigmaSum (fun _ : Fin ((Fintype.card R - 1) /
          Nat.gcd n (Fintype.card R - 1)) ↦
          completeGraph (Fin (Nat.gcd n (Fintype.card R - 1)))) ⊕g
          completeGraph (Fin 1))) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hchar : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have hcard : Fintype.card (GaloisField 2 2) = 4 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 2 (by decide))
  exact ⟨GaloisField 2 2, inferInstance, inferInstance, 3, by omega, hchar, by omega,
    nTotalGraph_induce_compl_zero_iso_of_ringChar_eq_two (GaloisField 2 2) hchar 3,
    nTotalGraph_iso_of_ringChar_eq_two (GaloisField 2 2) hchar (by omega : 1 ≤ 3)⟩

/-- Unconditional non-degenerate witness for the odd-characteristic connected finite-field
decomposition and connectivity characterization on `ZMod 7` with `n = 3`. -/
theorem witness_finiteField_char_ne_two_connected :
    ∃ (R : Type) (_ : Field R) (_ : Fintype R) (n : ℕ),
      2 < Fintype.card R ∧ ringChar R ≠ 2 ∧ 1 ≤ n ∧
      Even ((Fintype.card R - 1) / Nat.gcd n (Fintype.card R - 1)) ∧
      Nat.gcd n (Fintype.card R - 1) = (Fintype.card R - 1) / 2 ∧
      ((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ).Connected ∧
      Nonempty (((nTotalGraph R {0} n).induce ({0} : Set R)ᶜ) ≃g
        sigmaSum (fun _ : Fin ((Fintype.card R - 1) /
          Nat.gcd n (Fintype.card R - 1) / 2) ↦
          completeBipartiteGraph (Fin (Nat.gcd n (Fintype.card R - 1)))
            (Fin (Nat.gcd n (Fintype.card R - 1))))) := by
  have heven : Even ((Fintype.card (ZMod 7) - 1) / Nat.gcd 3 (Fintype.card (ZMod 7) - 1)) := by
    rw [ZMod.card 7]; decide
  have hgcd : Nat.gcd 3 (Fintype.card (ZMod 7) - 1) = (Fintype.card (ZMod 7) - 1) / 2 := by
    rw [ZMod.card 7]; decide
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchar : ringChar (ZMod 7) ≠ 2 := by rw [ringChar.eq (ZMod 7) 7]; decide
  exact ⟨ZMod 7, inferInstance, inferInstance, 3, by rw [ZMod.card 7]; omega, hchar, by omega,
    heven, hgcd,
    (nTotalGraph_induce_compl_zero_connected_iff (ZMod 7) hchar (by omega : 1 ≤ 3)).mpr hgcd,
    nTotalGraph_induce_compl_zero_iso_of_even (ZMod 7) hchar (by omega : 1 ≤ 3) heven⟩

/-- Unconditional non-degenerate witness for disconnectedness over a finite product of integral
domains with a single first-coordinate prime factor, on `ZMod 3 × ZMod 5` with `P₁ = ⊥` and
`n = 1`. -/
theorem witness_prod_prime_not_connected :
    ∃ (k : ℕ) (hk : 2 ≤ k) (R : Fin k → Type) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, IsDomain (R i)) (P₁ : Ideal (R ⟨0, by omega⟩)) (n : ℕ),
      P₁.IsPrime ∧ 1 ≤ n ∧
      ¬ (nTotalGraph (Π i, R i) {x | x ⟨0, by omega⟩ ∈ P₁} n).Connected := by
  let P₁ : Ideal (zmod35 ⟨0, by omega⟩) := (⊥ : Ideal (ZMod 3))
  have hP₁ : P₁.IsPrime := zmod_bot_isPrime 3 (by decide)
  exact ⟨2, le_rfl, zmod35, inferInstance, inferInstance, P₁, 1, hP₁, le_rfl,
    not_connected_nTotalGraph_prod_prime le_rfl zmod35 P₁ hP₁ le_rfl⟩

/-- Unconditional non-degenerate witness for connectivity and diameter `2` over a union of distinct
maximal ideals with odd `n`, on `ℤ` with `M = ![2ℤ, 3ℤ]` and `n = 3`. -/
theorem witness_maximal_union_odd :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (k : ℕ) (_ : 2 ≤ k)
      (M : Fin k → Ideal R) (n : ℕ),
      (∀ i, (M i).IsMaximal) ∧ Pairwise (fun i j ↦ M i ≠ M j) ∧ Odd n ∧
      (nTotalGraph R (⋃ i, (M i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (M i : Set R)) n).ediam = 2 := by
  let M : Fin 2 → Ideal ℤ := ![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}]
  have hM : ∀ i, (M i).IsMaximal :=
    fun i ↦ by fin_cases i <;> exact int_span_prime_isMaximal (by decide)
  have hneq : Pairwise (fun i j ↦ M i ≠ M j) := fun i j hij hEq ↦
    int_pair_pairwise_incomp (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide)
      hij (le_of_eq hEq)
  obtain ⟨hconn, hdiam⟩ := nTotalGraph_maximalUnion_connected_and_ediam_eq_two_of_odd
    le_rfl M hM hneq (by decide : Odd 3)
  exact ⟨ℤ, inferInstance, inferInstance, 2, le_rfl, M, 3, hM, hneq, by decide, hconn, hdiam⟩

/-- Unconditional non-degenerate witness for connectivity and diameter `2` over coprime prime
ideals with even `n` and `u ^ n = -1`, on `(ZMod 5)[X]` with `P = ![(X), (X - 1)]`, `n = 2`, and
`u = 2`. -/
theorem witness_domain_coprime_even_pow_neg_one :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (k : ℕ) (_ : 2 ≤ k)
      (P : Fin k → Ideal R) (n : ℕ) (u : R),
      (∀ i, (P i).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧
      (∃ i j, i ≠ j ∧ IsCoprime (P i) (P j)) ∧
      1 ≤ n ∧ Even n ∧ u ^ n = -1 ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).ediam = 2 := by
  let P : Fin 2 → Ideal (Polynomial (ZMod 5)) :=
    ![Ideal.span {Polynomial.X}, Ideal.span {Polynomial.X - 1}]
  have hP : ∀ i, (P i).IsPrime := fun i ↦ by
    fin_cases i <;> [exact zmod5_poly_span_X_isPrime; exact zmod5_poly_span_X_sub_one_isPrime]
  have hcop : IsCoprime (P 0) (P 1) := Ideal.isCoprime_iff_exists.mpr
    ⟨Polynomial.X, Ideal.subset_span rfl, -(Polynomial.X - 1),
      (P 1).neg_mem (Ideal.subset_span rfl), by ring⟩
  have hu : (Polynomial.C (2 : ZMod 5)) ^ 2 = -1 := by
    rw [← map_pow, show (2 : ZMod 5) ^ 2 = -1 from by decide, map_neg, map_one]
  obtain ⟨hconn, hdiam⟩ := nTotalGraph_idealUnion_connected_and_ediam_eq_two_of_pow_eq_neg_one
    P hP (by omega : 1 ≤ 2) ⟨Polynomial.C 2, hu⟩ ⟨0, 1, by decide, hcop⟩
  exact ⟨Polynomial (ZMod 5), inferInstance, zmod5_poly_isDomain, 2, le_rfl, P, 2,
    Polynomial.C 2, hP, zmod5_poly_pair_incomp, ⟨0, 1, by decide, hcop⟩, by omega, by decide, hu,
    hconn, hdiam⟩

/-- Unconditional non-degenerate witness for complement-to-ambient connectivity transfer with odd
`n`, on `ℤ` with `P = ![2ℤ, 3ℤ]` and `n = 3`. -/
theorem witness_induce_compl_connected_odd :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (k : ℕ) (_ : 2 ≤ k)
      (P : Fin k → Ideal R) (n : ℕ),
      (∀ i, (P i).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧ Odd n ∧
      Nontrivial ↥(⋃ i, (P i : Set R))ᶜ ∧
      ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))ᶜ).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected := by
  let P : Fin 2 → Ideal ℤ := ![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}]
  let D : Set ℤ := ⋃ i, (P i : Set ℤ)
  have hP := int_pair_isPrime (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
  have hincomp := int_pair_pairwise_incomp (p := 2) (q := 3) (by decide) (by decide) (by decide)
  have h1 : (1 : ℤ) ∈ Dᶜ := int_two_three_compl_mem (by omega) (by omega)
  have hHconn : ((nTotalGraph ℤ D 3).induce Dᶜ).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨1, h1⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    by_cases hx1 : x = 1
    · subst hx1; exact Reachable.rfl
    · have hx2 : ¬ (2 : ℤ) ∣ x :=
        fun hd ↦ hx (Set.mem_iUnion.mpr ⟨0, Ideal.mem_span_singleton.mpr hd⟩)
      obtain ⟨q, hq⟩ : ∃ q : ℤ, x = 2 * q + 1 := ⟨x / 2, by omega⟩
      refine Adj.reachable ((nTotalGraph_induce_adj).mpr ⟨fun h ↦ hx1 h.symm, Set.mem_iUnion.mpr
        ⟨0, show (1 : ℤ) ^ 3 + x ^ 3 ∈ Ideal.span {(2 : ℤ)} from
          Ideal.mem_span_singleton.mpr ⟨4 * q ^ 3 + 6 * q ^ 2 + 3 * q + 1, by rw [hq]; ring⟩⟩⟩)
  exact ⟨ℤ, inferInstance, inferInstance, 2, le_rfl, P, 3, hP, hincomp, by decide,
    int_two_three_compl_nontriv, hHconn,
    connected_of_induce_compl_connected_of_odd le_rfl P hP hincomp (by decide : Odd 3) hHconn⟩

/-- Unconditional non-degenerate witness for complement-to-ambient connectivity transfer with even
`n` and `u ^ n = -1`, on `(ZMod 5)[X]` with `P = ![(X), (X - 1)]`, `n = 2`, and `u = 2`. -/
theorem witness_induce_compl_connected_even_pow_neg_one :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (k : ℕ) (_ : 2 ≤ k)
      (P : Fin k → Ideal R) (n : ℕ) (u : R),
      (∀ i, (P i).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧
      1 ≤ n ∧ Even n ∧ u ^ n = -1 ∧
      Nontrivial ↥(⋃ i, (P i : Set R))ᶜ ∧
      ((nTotalGraph R (⋃ i, (P i : Set R)) n).induce (⋃ i, (P i : Set R))ᶜ).Connected ∧
      (nTotalGraph R (⋃ i, (P i : Set R)) n).Connected := by
  let R := Polynomial (ZMod 5)
  let P : Fin 2 → Ideal R := ![Ideal.span {Polynomial.X}, Ideal.span {Polynomial.X - 1}]
  let D : Set R := ⋃ i, (P i : Set R)
  have hP : ∀ i, (P i).IsPrime := fun i ↦ by
    fin_cases i <;> [exact zmod5_poly_span_X_isPrime; exact zmod5_poly_span_X_sub_one_isPrime]
  have hu : (Polynomial.C (2 : ZMod 5)) ^ 2 = -1 := by
    rw [← map_pow, show (2 : ZMod 5) ^ 2 = -1 from by decide, map_neg, map_one]
  have hC_mem : ∀ c : ZMod 5, c ≠ 0 → Polynomial.C c ∈ Dᶜ := fun c hc hf ↦ by
    rcases Set.mem_iUnion.mp hf with ⟨i, hi⟩
    fin_cases i
    · change Polynomial.C c ∈ Ideal.span {Polynomial.X} at hi
      rw [mem_span_X_zmod5_iff, Polynomial.eval_C] at hi; exact hc hi
    · change Polynomial.C c ∈ Ideal.span {Polynomial.X - 1} at hi
      rw [mem_span_X_sub_one_zmod5_iff, Polynomial.eval_C] at hi; exact hc hi
  have hC1 : Polynomial.C (1 : ZMod 5) ∈ Dᶜ := hC_mem 1 (by decide)
  have hC2 : Polynomial.C (2 : ZMod 5) ∈ Dᶜ := hC_mem 2 (by decide)
  have hC12_ne : (⟨Polynomial.C 1, hC1⟩ : ↑Dᶜ) ≠ ⟨Polynomial.C 2, hC2⟩ := fun h ↦
    (by decide : (1 : ZMod 5) ≠ 2) (Polynomial.C_injective (congrArg Subtype.val h))
  have hadj12 : ((nTotalGraph R D 2).induce Dᶜ).Adj ⟨Polynomial.C 1, hC1⟩ ⟨Polynomial.C 2, hC2⟩ :=
    (nTotalGraph_induce_adj).mpr ⟨fun h ↦ hC12_ne (Subtype.ext h), Set.mem_iUnion.mpr ⟨0, by
      change Polynomial.C (1 : ZMod 5) ^ 2 + Polynomial.C (2 : ZMod 5) ^ 2 ∈
        Ideal.span {Polynomial.X}
      rw [mem_span_X_zmod5_iff, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_C]; decide⟩⟩
  have hHconn : ((nTotalGraph R D 2).induce Dᶜ).Connected := by
    rw [connected_iff_exists_forall_reachable]; refine ⟨⟨Polynomial.C 1, hC1⟩, fun ⟨f, hf⟩ ↦ ?_⟩
    have hf0 : f.eval 0 ≠ 0 := fun h0 ↦ hf (Set.mem_iUnion.mpr ⟨0, mem_span_X_zmod5_iff.mpr h0⟩)
    have hsq : f.eval 0 ^ 2 + 1 ^ 2 = 0 ∨ f.eval 0 ^ 2 + 2 ^ 2 = 0 :=
      (by decide : ∀ a : ZMod 5, a ≠ 0 → a ^ 2 + 1 ^ 2 = 0 ∨ a ^ 2 + 2 ^ 2 = 0) (f.eval 0) hf0
    have hstep : ∀ c : ZMod 5, (hc : Polynomial.C c ∈ Dᶜ) → f.eval 0 ^ 2 + c ^ 2 = 0 →
        ((nTotalGraph R D 2).induce Dᶜ).Reachable ⟨Polynomial.C c, hc⟩ ⟨f, hf⟩ := fun c hc hsqc ↦
      if hfc : f = Polynomial.C c then by subst hfc; exact Reachable.rfl
      else Adj.reachable ((nTotalGraph_induce_adj).mpr ⟨Ne.symm hfc, Set.mem_iUnion.mpr ⟨0, by
        change Polynomial.C c ^ 2 + f ^ 2 ∈ Ideal.span {Polynomial.X}
        rw [mem_span_X_zmod5_iff, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_pow,
          Polynomial.eval_C, add_comm]; exact hsqc⟩⟩)
    exact hsq.elim (hstep 1 hC1) (fun h2 ↦ hadj12.reachable.trans (hstep 2 hC2 h2))
  exact ⟨R, inferInstance, zmod5_poly_isDomain, 2, le_rfl, P, 2, Polynomial.C 2, hP,
    zmod5_poly_pair_incomp, by omega, by decide, hu, ⟨⟨⟨_, hC1⟩, ⟨_, hC2⟩, hC12_ne⟩⟩, hHconn,
    connected_of_induce_compl_connected_of_pow_eq_neg_one le_rfl P hP
      zmod5_poly_pair_incomp (by omega : 1 ≤ 2) ⟨Polynomial.C 2, hu⟩ hHconn⟩

/-- Unconditional non-degenerate witness for the complement diameter lower bound
`m - 2 ≤ ediam (induce Dᶜ)` on `Fin 1 → ℤ`, `P = ![2ℤ, 3ℤ]`, `n = 2`, and `m = 3`. -/
theorem witness_sub_two_le_ediam_compl :
    ∃ (k : ℕ) (_ : 1 ≤ k) (R : Fin k → Type) (_ : ∀ i, CommRing (R i))
      (_ : ∀ i, IsDomain (R i)) (ℓ : ℕ) (_ : 2 ≤ ℓ) (P : Fin ℓ → Ideal (Π i, R i))
      (n m : ℕ),
      (∀ j, (P j).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧ 1 ≤ n ∧
      (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).ediam = m ∧
      ((m - 2 : ℕ) : ℕ∞) ≤
        ((nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) n).induce
          (⋃ j, (P j : Set (Π i, R i)))ᶜ).ediam ∧
      m = 3 := by
  let R : Fin 1 → Type := fun _ ↦ ℤ
  let P : Fin 2 → Ideal (Π i, R i) := ![Ideal.comap (Pi.evalRingHom R 0) (Ideal.span {(2 : ℤ)}),
    Ideal.comap (Pi.evalRingHom R 0) (Ideal.span {(3 : ℤ)})]
  have hP : ∀ j, (P j).IsPrime := fun j ↦ by
    fin_cases j <;> exact (int_span_prime_isPrime (by decide)).comap _
  have hincomp : Pairwise (fun i j ↦ ¬ P i ≤ P j) := fun i j hij hle ↦
    int_pair_pairwise_incomp (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide) hij
      fun x hx ↦ by
        have hm := hle (show (fun _ : Fin 1 ↦ x) ∈ P i by fin_cases i <;> exact hx)
        fin_cases j <;> exact hm
  let eEquiv : (Π i : Fin 1, R i) ≃ ℤ :=
    { toFun := (· 0), invFun := fun z _ ↦ z,
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl, right_inv := fun _ ↦ rfl }
  let gIso : nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) 2 ≃g
      nTotalGraph ℤ ((Ideal.span {(2 : ℤ)} : Set ℤ) ∪ Ideal.span {(3 : ℤ)}) 2 :=
    { toEquiv := eEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [nTotalGraph_adj, ne_eq, Set.mem_iUnion, Set.mem_union]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun h' ↦ hne (congrArg eEquiv h'),
            h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩,
          fun ⟨hne, j, hj⟩ ↦ ⟨fun h ↦ hne (eEquiv.injective h), by
            fin_cases j <;> [exact Or.inl hj; exact Or.inr hj]⟩⟩ }
  have hdiam3 : (nTotalGraph (Π i, R i) (⋃ j, (P j : Set (Π i, R i))) 2).ediam = (3 : ℕ) := by
    rw [iso_ediam_eq gIso]; exact nTotalGraph_int_two_three_two_edist_ne_ediam.2.1
  exact ⟨1, le_rfl, R, fun _ ↦ inferInstance, fun _ ↦ inferInstance, 2, le_rfl, P, 2, 3, hP,
    hincomp, by omega, hdiam3,
    sub_two_le_ediam_induce_compl_of_ediam_eq le_rfl R P hP hincomp (by omega : 1 ≤ 2) hdiam3, rfl⟩

/-- Unconditional non-degenerate witness for product connectivity and diameter `2` over distinct
coordinate pullbacks with even `n` and `u ^ n = -1`, on `Fin 2 → ZMod 5` with `n = 2` and
`u = fun _ ↦ 2`. -/
theorem witness_pi_distinct_coord_even_pow_neg_one :
    ∃ (κ : Type) (R : κ → Type) (_ : ∀ i, CommRing (R i)) (_ : ∀ i, IsDomain (R i))
      (ι : Type) (Q : ι → Ideal (Π i, R i)) (n : ℕ) (u : Π i, R i),
      Nontrivial κ ∧ (∀ a, (Q a).IsPrime) ∧ Pairwise (fun a b ↦ ¬ Q a ≤ Q b) ∧
      (∃ (a b : ι) (i j : κ) (P₁ : Ideal (R i)) (P₂ : Ideal (R j)),
        i ≠ j ∧ Q a = Ideal.comap (Pi.evalRingHom R i) P₁ ∧
        Q b = Ideal.comap (Pi.evalRingHom R j) P₂) ∧
      1 ≤ n ∧ Even n ∧ u ^ n = -1 ∧
      (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).Connected ∧
      (nTotalGraph (Π i, R i) (⋃ a, (Q a : Set (Π i, R i))) n).ediam = 2 := by
  let R : Fin 2 → Type := fun _ ↦ ZMod 5
  let Q : Fin 2 → Ideal (Π i, R i) :=
    ![Ideal.comap (Pi.evalRingHom R 0) ⊥, Ideal.comap (Pi.evalRingHom R 1) ⊥]
  have hQ : ∀ a, (Q a).IsPrime := fun a ↦ by
    fin_cases a <;> exact (zmod_bot_isPrime 5 (by decide)).comap _
  have hincomp : Pairwise (fun a b ↦ ¬ Q a ≤ Q b) := fun a b hab hle ↦ by
    fin_cases a <;> fin_cases b
    · exact hab rfl
    · exact (by decide : (1 : ZMod 5) ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp (hle
        (show (fun i : Fin 2 ↦ if i = 0 then (0 : ZMod 5) else 1) ∈ Q 0 from
          Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)))))
    · exact (by decide : (1 : ZMod 5) ≠ 0) (Ideal.mem_bot.mp (Ideal.mem_comap.mp (hle
        (show (fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 5) else 0) ∈ Q 1 from
          Ideal.mem_comap.mpr (Ideal.mem_bot.mpr rfl)))))
    · exact hab rfl
  have hcoord : ∃ (a b : Fin 2) (i j : Fin 2) (P₁ : Ideal (R i)) (P₂ : Ideal (R j)),
      i ≠ j ∧ Q a = Ideal.comap (Pi.evalRingHom R i) P₁ ∧
      Q b = Ideal.comap (Pi.evalRingHom R j) P₂ := ⟨0, 1, 0, 1, ⊥, ⊥, by decide, rfl, rfl⟩
  let u : Π i, R i := fun _ ↦ 2
  have hu : u ^ 2 = -1 := by ext i; exact show (2 : ZMod 5) ^ 2 = -1 by decide
  obtain ⟨hconn, hdiam⟩ := nTotalGraph_pi_connected_and_ediam_eq_two_of_pow_eq_neg_one
    R Q hQ hcoord (by omega : 1 ≤ 2) ⟨u, hu⟩
  exact ⟨Fin 2, R, fun _ ↦ inferInstanceAs (CommRing (ZMod 5)),
    fun _ ↦ zmod_isDomain 5 (by decide), Fin 2, Q, 2, u,
    inferInstance, hQ, hincomp, hcoord, by omega, by decide, hu, hconn, hdiam⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `nTotalGraph_induce_compl_egirth_mem`
(Theorem 2.38(2)) on `R = ℤ`, `P = ![2ℤ, 3ℤ]`, and `n = 3`. -/
theorem witness_domain_induce_compl_egirth :
    let P : Fin 2 → Ideal ℤ := ![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}]
    IsDomain ℤ ∧ (∀ i, (P i).IsPrime) ∧ Pairwise (fun i j ↦ ¬ P i ≤ P j) ∧ Odd 3 ∧
      Nontrivial ↥(⋃ i, (P i : Set ℤ))ᶜ ∧
      ((nTotalGraph ℤ (⋃ i, (P i : Set ℤ)) 3).induce (⋃ i, (P i : Set ℤ))ᶜ).egirth ∈
        ({3, 4, ⊤} : Set ℕ∞) := by
  intro P
  have hP := int_pair_isPrime (by decide : Nat.Prime 2) (by decide : Nat.Prime 3)
  have hincomp := int_pair_pairwise_incomp (p := 2) (q := 3) (by decide) (by decide) (by decide)
  exact ⟨inferInstance, hP, hincomp, by decide, int_two_three_compl_nontriv,
    nTotalGraph_induce_compl_egirth_mem le_rfl P hP hincomp 3⟩

end NonVacuityWitnesses

end Papers.arxiv_2601_10845
