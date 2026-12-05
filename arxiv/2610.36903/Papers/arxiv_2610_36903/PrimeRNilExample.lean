module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Panasenko, "The Kothe Radical
   in Novikov Algebras", arXiv:2610.36903, https://arxiv.org/abs/2610.36903. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36903.KotheRadical
public import Papers.arxiv_2610_36903.SkAlgebra

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# Properties of $\mathrm{Sk}_p$ and Strict Inclusion of Radicals (`arXiv:2610.36903`, Section 5)

Formalization of Theorem 5.3 and the final Corollary from Section 5 of Alexander S. Panasenko's
*The Köthe Radical in Novikov Algebras* (`arXiv:2610.36903`), under standard Lean axioms. Over any
field $F$ of characteristic $p > 0$, the Gel'fand–Dorfman algebra $\mathrm{Sk}_p$ satisfies:

1. **Finite generation by $p$ elements** (`skGenerators`, `skGenerators_card`,
   `t5_3_generated_by_skGenerators`, `t5_3_generated_by_p`): $\mathrm{Sk}_p$ is generated as a
   non-unital $F$-algebra by $M = \{1, x_1, \dots, x_1^{p-1}\}$.
2. **Primality** (`nontrivial_sk`, `t5_3_isPrime`): $\mathrm{Sk}_p$ is nontrivial and prime.
3. **Bounded-index r-nilpotency and sharpness** (`skDeriv_pow_char`, `t5_3_isRNilOfBoundedIndex`,
   `t5_3_isRNil`, `not_isRNilOfBoundedIndex_char`): $d(a)^p = 0$ in `SkRing F p`, hence
   $\mathrm{Sk}_p$ is r-nil of bounded index $p + 1$, and this index is sharp at $p$ (witnessed by
   $1 + x_1$).
4. **Weak solvability** (`t5_3_isWeaklySolvable`): $\mathrm{Sk}_p$ is locally (weakly) solvable
   in the sense of Shirshov.
5. **Combined statement and strict radical inclusion** (`t5_3`,
   `baerRadical_le_kothe_inf_weaklySolvable`, `baerRadical_sk`, `not_isBaerRadical_sk`,
   `kotheRadical_sk`, `weaklySolvableRadical_sk`, `baerRadical_lt_kothe_inf_weaklySolvable_sk`,
   `baer_strict_sub_kothe_inter_weaklySolvable`, `sk_zmod3_joint_witness`): $\mathrm{Sk}_p$ has
   $\mathcal{B}(\mathrm{Sk}_p) = 0$ and $\mathcal{K}(\mathrm{Sk}_p) = \mathcal{WS}(\mathrm{Sk}_p) =
   \mathrm{Sk}_p$, establishing the strict inclusion $\mathcal{B} \subsetneq \mathcal{K} \cap
   \mathcal{WS}$ over any field of characteristic $p > 0$.

## Main declarations

- `Papers.arxiv_2610_36903.skGenerators`, `Papers.arxiv_2610_36903.skGenerators_card`.
- `Papers.arxiv_2610_36903.t5_3_generated_by_skGenerators`,
  `Papers.arxiv_2610_36903.t5_3_generated_by_p`.
- `Papers.arxiv_2610_36903.nontrivial_sk`, `Papers.arxiv_2610_36903.t5_3_isPrime`.
- `Papers.arxiv_2610_36903.skDeriv_pow_char`,
  `Papers.arxiv_2610_36903.t5_3_isRNilOfBoundedIndex`,
  `Papers.arxiv_2610_36903.t5_3_isRNil`,
  `Papers.arxiv_2610_36903.not_isRNilOfBoundedIndex_char`.
- `Papers.arxiv_2610_36903.t5_3_isWeaklySolvable`, `Papers.arxiv_2610_36903.t5_3`.
- `Papers.arxiv_2610_36903.baerRadical_le_kothe_inf_weaklySolvable`,
  `Papers.arxiv_2610_36903.baerRadical_sk`,
  `Papers.arxiv_2610_36903.not_isBaerRadical_sk`,
  `Papers.arxiv_2610_36903.kotheRadical_sk`,
  `Papers.arxiv_2610_36903.weaklySolvableRadical_sk`,
  `Papers.arxiv_2610_36903.baerRadical_lt_kothe_inf_weaklySolvable_sk`,
  `Papers.arxiv_2610_36903.baer_strict_sub_kothe_inter_weaklySolvable`,
  `Papers.arxiv_2610_36903.sk_zmod3_joint_witness`.

## Source correspondence

- `main__10_.tex` (`arXiv:2610.36903`, Section 5):
  - Theorem 5.3 (`\label{t5.3}`, lines 376–396) — `t5_3_generated_by_p`, `t5_3_isPrime`,
    `t5_3_isRNilOfBoundedIndex`, `t5_3_isWeaklySolvable`, `t5_3`.
  - Corollary (lines 400–407) — `baerRadical_le_kothe_inf_weaklySolvable`, `baerRadical_sk`,
    `not_isBaerRadical_sk`, `kotheRadical_sk`, `weaklySolvableRadical_sk`,
    `baerRadical_lt_kothe_inf_weaklySolvable_sk`, `baer_strict_sub_kothe_inter_weaklySolvable`.

## Formalization Notes

None for Theorem 5.3 or the Section 5 Corollary; the index sharpness witness $1 + x_1$
(`not_isRNilOfBoundedIndex_char`) supplements Theorem 5.3(3), and `sk_zmod3_joint_witness`
instantiates the full theorem package on `Sk (ZMod 3) 3`.
-/

public section

namespace Papers.arxiv_2610_36903

open PaperLib PaperLib.NonAssocIdeal GelfandDorfman

/-! ### 1. Polynomial degree and variable-support invariants for `skPolyDeriv` -/

section PolyDerivInvariants

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → ℕ →₀ ℕ) (m : ℕ) :
    (∑ a ∈ s, g a) m = ∑ a ∈ s, g a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private def VarsLt {F : Type*} [CommRing F] (B : ℕ) (P : MvPolynomial ℕ F) : Prop :=
  ∀ d ∈ P.support, ∀ i, B ≤ i → d i = 0

private lemma varsLt_zero {F : Type*} [CommRing F] (B : ℕ) : VarsLt B (0 : MvPolynomial ℕ F) := by
  intro d hd; simp at hd

private lemma varsLt_mono {F : Type*} [CommRing F] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    {P : MvPolynomial ℕ F} (hP : VarsLt B₁ P) : VarsLt B₂ P :=
  fun d hd i hi ↦ hP d hd i (hB.trans hi)

private lemma varsLt_add {F : Type*} [CommRing F] {B : ℕ} {P Q : MvPolynomial ℕ F}
    (hP : VarsLt B P) (hQ : VarsLt B Q) : VarsLt B (P + Q) := by
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff] at hd
  have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) d
  rw [hadd] at hd
  by_cases h1 : P.coeff d = 0
  · exact hQ d (MvPolynomial.mem_support_iff.mpr (by simpa [h1] using hd)) i hi
  · exact hP d (MvPolynomial.mem_support_iff.mpr h1) i hi

private lemma varsLt_mul {F : Type*} [CommRing F] {B : ℕ} {P Q : MvPolynomial ℕ F}
    (hP : VarsLt B P) (hQ : VarsLt B Q) : VarsLt B (P * Q) := by
  intro d hd i hi
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hx
  have h1 : d₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have h2 : d₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hd_eq : d i = d₁ i + d₂ i := by rw [← hx, Finsupp.add_apply]
  rw [hd_eq, hP d₁ h1 i hi, hQ d₂ h2 i hi]

private lemma varsLt_X_pow {F : Type*} [CommRing F] {B i k : ℕ} (hi : i < B) :
    VarsLt B ((MvPolynomial.X i : MvPolynomial ℕ F) ^ k) := by
  intro d hd j hj
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_monomial] at hd
  have hde : Finsupp.single i k = d := by by_contra hne; simp [hne] at hd
  rw [← hde, Finsupp.single_apply]; split_ifs with h
  · omega
  · rfl

private lemma varsLt_prod {ι F : Type*} [CommRing F] (B : ℕ) (s : Finset ι)
    (g : ι → MvPolynomial ℕ F) (hg : ∀ a ∈ s, VarsLt B (g a)) :
    VarsLt B (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd i _
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
    have h0 : 0 = d := by by_contra hne; simp [hne] at hd
    simp [← h0]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact varsLt_mul (hg a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private def DegEq {F : Type*} [CommRing F] (k : ℕ) (P : MvPolynomial ℕ F) : Prop :=
  ∀ d ∈ P.support, d.sum (fun _ e ↦ e) = k

private lemma degEq_add {F : Type*} [CommRing F] {k : ℕ} {P Q : MvPolynomial ℕ F}
    (hP : DegEq k P) (hQ : DegEq k Q) : DegEq k (P + Q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd
  have hadd : (P + Q).coeff d = P.coeff d + Q.coeff d :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) d
  rw [hadd] at hd
  by_cases h1 : P.coeff d = 0
  · exact hQ d (MvPolynomial.mem_support_iff.mpr (by simpa [h1] using hd))
  · exact hP d (MvPolynomial.mem_support_iff.mpr h1)

private lemma degEq_mul {F : Type*} [CommRing F] {k₁ k₂ : ℕ} {P Q : MvPolynomial ℕ F}
    (hP : DegEq k₁ P) (hQ : DegEq k₂ Q) : DegEq (k₁ + k₂) (P * Q) := by
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hx
  have h1 : d₁ ∈ P.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have h2 : d₂ ∈ Q.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hP d₁ h1, hQ d₂ h2]

private lemma skPolyDeriv_monomial_invariants {F : Type*} [CommRing F] :
    ∀ (k : ℕ) (e : ℕ →₀ ℕ) (c : F), e.sum (fun _ v ↦ v) = k →
      (k = 0 → skPolyDeriv F (MvPolynomial.monomial e c) = 0) ∧
      DegEq k (skPolyDeriv F (MvPolynomial.monomial e c)) ∧
      (∀ B, (∀ i, B ≤ i → e i = 0) → VarsLt (B + 1) (skPolyDeriv F (MvPolynomial.monomial e c)))
  | 0, e, c, he => by
    have he0 : e = 0 := by
      ext i
      by_contra hi
      have hpos : 0 < e.sum (fun _ v ↦ v) := by
        rw [Finsupp.sum]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega
    have hkill : skPolyDeriv F (MvPolynomial.monomial e c) = 0 := by
      rw [he0, ← MvPolynomial.C_apply]
      exact (skPolyDeriv F).map_algebraMap c
    exact ⟨fun _ ↦ hkill, fun d hd ↦ by simp [hkill] at hd, fun B _ ↦ by
      rw [hkill]; exact varsLt_zero (B + 1)⟩
  | k + 1, e, c, he => by
    have hne : e ≠ 0 := fun h0 ↦ by simp [h0] at he
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hj_pos : 0 < e j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    let e' : ℕ →₀ ℕ := e - Finsupp.single j 1
    have he_eq : e = e' + Finsupp.single j 1 := by
      ext i; simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; exact (Nat.sub_add_cancel hj_pos).symm
      · simp
    have he'_sum : e'.sum (fun _ v ↦ v) = k := by
      have hadd : e.sum (fun _ v ↦ v) =
          e'.sum (fun _ v ↦ v) + (Finsupp.single j 1).sum (fun _ v ↦ v) := by
        rw [he_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rw [Finsupp.sum_single_index rfl] at hadd; omega
    have hmul_eq : MvPolynomial.monomial e c =
        MvPolynomial.monomial e' c * (MvPolynomial.X j : MvPolynomial ℕ F) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← he_eq]
    have hderiv : skPolyDeriv F (MvPolynomial.monomial e c) =
        MvPolynomial.monomial e' c * MvPolynomial.X (j + 1) +
          MvPolynomial.X j * skPolyDeriv F (MvPolynomial.monomial e' c) := by
      rw [hmul_eq, (skPolyDeriv F).leibniz, skPolyDeriv_X, smul_eq_mul, smul_eq_mul,
        mul_comm (MvPolynomial.X j)]
    have ih := skPolyDeriv_monomial_invariants k e' c he'_sum
    have hterm1_deg : DegEq (k + 1) (MvPolynomial.monomial e' c * MvPolynomial.X (j + 1)) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
      have hde : e' + Finsupp.single (j + 1) 1 = d := by by_contra hneq; simp [hneq] at hd
      rw [← hde, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), he'_sum,
        Finsupp.sum_single_index rfl]
    have hterm2_deg : DegEq (k + 1)
        (MvPolynomial.X j * skPolyDeriv F (MvPolynomial.monomial e' c)) := by
      rw [Nat.add_comm k 1]
      refine degEq_mul ?_ ih.2.1
      intro d hd
      rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
      have hde : Finsupp.single j 1 = d := by by_contra hneq; simp [hneq] at hd
      rw [← hde, Finsupp.sum_single_index rfl]
    refine ⟨fun h ↦ by omega, ?_, fun B hB ↦ ?_⟩
    · rw [hderiv]; exact degEq_add hterm1_deg hterm2_deg
    · have hjB : j < B := by
        by_contra hge; push Not at hge; exact hj_pos.ne' (hB j hge)
      have he'B : ∀ i, B ≤ i → e' i = 0 := fun i hi ↦ by
        simp only [e', Finsupp.tsub_apply, hB i hi, Nat.zero_sub]
      have hterm1_lt : VarsLt (B + 1) (MvPolynomial.monomial e' c * MvPolynomial.X (j + 1)) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        intro d hd i hi
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
        have hde : e' + Finsupp.single (j + 1) 1 = d := by by_contra hneq; simp [hneq] at hd
        rw [← hde, Finsupp.add_apply, Finsupp.single_apply, he'B i (by omega)]
        split_ifs with h
        · omega
        · rfl
      have hterm2_lt : VarsLt (B + 1)
          (MvPolynomial.X j * skPolyDeriv F (MvPolynomial.monomial e' c)) :=
        varsLt_mul (by simpa using varsLt_X_pow (F := F) (k := 1) (by omega : j < B + 1))
          (ih.2.2 B he'B)
      rw [hderiv]; exact varsLt_add hterm1_lt hterm2_lt

private lemma skPolyDeriv_support_exists {F : Type*} [CommRing F] (P : MvPolynomial ℕ F)
    {d : ℕ →₀ ℕ} (hd : d ∈ (skPolyDeriv F P).support) :
    ∃ e ∈ P.support, 1 ≤ e.sum (fun _ v ↦ v) ∧
      d.sum (fun _ v ↦ v) = e.sum (fun _ v ↦ v) ∧
      (∀ B, (∀ i, B ≤ i → e i = 0) → ∀ i, B + 1 ≤ i → d i = 0) := by
  have hsum : skPolyDeriv F P =
      ∑ e ∈ P.support, skPolyDeriv F (MvPolynomial.monomial e (P.coeff e)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [hsum, MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hde : d ∈ (skPolyDeriv F (MvPolynomial.monomial e (P.coeff e))).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hinv := skPolyDeriv_monomial_invariants (e.sum fun _ v ↦ v) e (P.coeff e) rfl
  have he_pos : 1 ≤ e.sum (fun _ v ↦ v) := by
    by_contra h0; have hz : e.sum (fun _ v ↦ v) = 0 := by omega
    rw [hinv.1 hz] at hde; simp at hde
  exact ⟨e, he, he_pos, hinv.2.1 d hde, fun B hB ↦ hinv.2.2 B hB d hde⟩

private lemma skPolyDeriv_coeff_zero {F : Type*} [CommRing F] (P : MvPolynomial ℕ F) :
    (skPolyDeriv F P).coeff 0 = 0 := by
  by_contra hne
  obtain ⟨_, _, hpos, hdeg, _⟩ :=
    skPolyDeriv_support_exists P (MvPolynomial.mem_support_iff.mpr hne)
  simp at hdeg; omega

private lemma varsLt_skPolyDeriv {F : Type*} [CommRing F] {B : ℕ} {P : MvPolynomial ℕ F}
    (hP : VarsLt B P) : VarsLt (B + 1) (skPolyDeriv F P) := by
  intro d hd
  obtain ⟨e, he, _, _, hlt⟩ := skPolyDeriv_support_exists P hd
  exact hlt B (hP e he)

end PolyDerivInvariants

/-! ### 2. Finite generation by $p$ elements (Theorem 5.3(1)) -/

section Generation

/-- Canonical generating finset $M = \{1, x_1, \dots, x_1^{p-1}\}$ of $\mathrm{Sk}_p$. -/
noncomputable def skGenerators (F : Type*) [CommRing F] (p : ℕ) [CharP F p] : Finset (Sk F p) :=
  @Finset.image ℕ (Sk F p) (Classical.decEq _)
    (fun k ↦ ofGelfandDorfman (skRingVar F p 0 ^ k)) (Finset.range p)

/-- Membership characterization for `skGenerators`. -/
@[simp, grind =] theorem mem_skGenerators {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    {x : Sk F p} :
    x ∈ skGenerators F p ↔ ∃ k < p, (ofGelfandDorfman (skRingVar F p 0 ^ k) : Sk F p) = x := by
  classical
  change x ∈ @Finset.image ℕ (Sk F p) (Classical.decEq _)
    (fun k ↦ ofGelfandDorfman (skRingVar F p 0 ^ k)) (Finset.range p) ↔ _
  simp only [Finset.mem_image, Finset.mem_range]

/-- Set-level characterization of `skGenerators`. -/
theorem coe_skGenerators (F : Type*) [CommRing F] (p : ℕ) [CharP F p] :
    (skGenerators F p : Set (Sk F p)) =
      (fun k : ℕ ↦ (ofGelfandDorfman (skRingVar F p 0 ^ k) : Sk F p)) '' {k | k < p} := by
  ext x; simp

/-- The generating finset `skGenerators F p` has cardinality `p` over any nontrivial ring. -/
theorem skGenerators_card {F : Type*} [CommRing F] [Nontrivial F] {p : ℕ} [CharP F p] :
    (skGenerators F p).card = p := by
  classical
  change (@Finset.image ℕ (Sk F p) (Classical.decEq _)
    (fun k ↦ ofGelfandDorfman (skRingVar F p 0 ^ k)) (Finset.range p)).card = p
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range p
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have heq := ofGelfandDorfman.injective h
    rw [← skMonomial_single, ← skMonomial_single] at heq
    let d : ℕ →₀ ℕ := Finsupp.single 0 k₁
    have hd : ∀ i, d i < p := fun i ↦ by
      simp only [d, Finsupp.single_apply]; split_ifs <;> omega
    have hc := congrArg (skCoeff F p d hd) heq
    simp only [skCoeff_skMonomial, show Finsupp.single 0 k₁ = d from rfl, ↓reduceIte] at hc
    have hd_eq : Finsupp.single 0 k₂ = d := by
      by_contra hneq; simp [hneq] at hc
    simpa [d] using (congrArg (fun g : ℕ →₀ ℕ ↦ g 0) hd_eq).symm

/-- Over a field of characteristic `p > 0`, `Sk F p` is generated as a non-unital `F`-algebra by
`skGenerators F p`. -/
theorem t5_3_generated_by_skGenerators {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    IsGeneratedBy F (skGenerators F p) := by
  have hp2 : 2 ≤ p := ((CharP.char_is_prime_or_zero F p).resolve_right hp.ne').two_le
  rw [isGeneratedBy_iff, eq_top_iff]
  let N := NonUnitalAlgebra.adjoin F (skGenerators F p : Set (Sk F p))
  have hmem_pow0 : ∀ k < p, (ofGelfandDorfman (skRingVar F p 0 ^ k) : Sk F p) ∈ N :=
    fun k hk ↦ NonUnitalAlgebra.subset_adjoin F (mem_skGenerators.mpr ⟨k, hk, rfl⟩)
  have h1 : (ofGelfandDorfman (1 : SkRing F p) : Sk F p) ∈ N := by
    simpa using hmem_pow0 0 hp
  have hvar : ∀ i : ℕ, (ofGelfandDorfman (skRingVar F p i) : Sk F p) ∈ N := by
    intro i; induction i with
    | zero => simpa using hmem_pow0 1 (by omega)
    | succ i ih =>
      have hmul : (ofGelfandDorfman (skRingVar F p (i + 1)) : Sk F p) =
          ofGelfandDorfman 1 * ofGelfandDorfman (skRingVar F p i) := by
        rw [sk_mul_skRingVar, one_mul]
      rw [hmul]; exact N.mul_mem h1 ih
  have hmono : ∀ (K : ℕ) (d : ℕ →₀ ℕ),
      (d.erase 0).sum (fun _ e ↦ e) = K → d 0 < p →
      (ofGelfandDorfman (skMonomial F p d) : Sk F p) ∈ N := by
    intro K
    induction K with
    | zero =>
      intro d hsum hd0
      have hd_zero : ∀ i, i ≠ 0 → d i = 0 := fun i hi ↦ by
        by_contra hdi
        have hpos : 0 < (d.erase 0).sum (fun _ e ↦ e) := by
          rw [Finsupp.sum]
          refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, ?_, ?_⟩
          · simp only [Finsupp.mem_support_iff, ne_eq, Finsupp.erase_ne hi]
            exact hdi
          · simp only [Finsupp.erase_ne hi]
            exact Nat.pos_of_ne_zero hdi
        omega
      have hd_eq : d = Finsupp.single 0 (d 0) := by
        ext i; by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, hd_zero i hi]
      rw [hd_eq, skMonomial_single]
      exact hmem_pow0 (d 0) hd0
    | succ K ih =>
      intro d hsum hd0
      have hne : d.erase 0 ≠ 0 := fun h0 ↦ by simp [h0] at hsum
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hj0 : j ≠ 0 := by
        intro h0; subst h0; simp only [Finsupp.mem_support_iff, Finsupp.erase_same] at hj
        exact hj rfl
      have hdj : 0 < d j := by
        rw [Finsupp.mem_support_iff, Finsupp.erase_ne hj0] at hj
        exact Nat.pos_of_ne_zero hj
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      let d' : ℕ →₀ ℕ := d - Finsupp.single (m + 1) 1
      have hd_eq : d = d' + Finsupp.single (m + 1) 1 := by
        ext i; simp only [d', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h
        · subst h; exact (Nat.sub_add_cancel hdj).symm
        · simp
      have herase_eq : d.erase 0 = d'.erase 0 + Finsupp.single (m + 1) 1 := by
        ext i; by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, hd_eq]
      have hsum' : (d'.erase 0).sum (fun _ e ↦ e) = K := by
        have hadd : (d.erase 0).sum (fun _ e ↦ e) =
            (d'.erase 0).sum (fun _ e ↦ e) + (Finsupp.single (m + 1) 1).sum (fun _ e ↦ e) := by
          rw [herase_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        rw [Finsupp.sum_single_index rfl] at hadd; omega
      have hd'0 : d' 0 < p := by simp [d', hd0]
      have hprod : (ofGelfandDorfman (skMonomial F p d) : Sk F p) =
          ofGelfandDorfman (skMonomial F p d') * ofGelfandDorfman (skRingVar F p m) := by
        rw [sk_mul_skRingVar, ← pow_one (skRingVar F p (m + 1)), ← skMonomial_single,
          ← skMonomial_add, ← hd_eq]
      rw [hprod]
      exact N.mul_mem (ih d' hsum' hd'0) (hvar m)
  intro x _
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (toGelfandDorfman x)
  have hx_eq : x = ∑ d ∈ f.support with ∀ i ∈ d.support, d i < p,
      f.coeff d • (ofGelfandDorfman (skMonomial F p d) : Sk F p) := by
    have hsum := congrArg (ofGelfandDorfman (D := skDeriv F p) (c := 0))
      (hf.symm.trans (mk_eq_sum_reduced_skMonomial p f))
    simpa only [ofGelfandDorfman_toGelfandDorfman, map_sum, map_smul] using hsum
  rw [hx_eq]
  refine sum_mem fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  have hd0 : d 0 < p := by
    by_cases h0 : 0 ∈ d.support
    · exact hd.2 0 h0
    · rw [Finsupp.notMem_support_iff.mp h0]; exact hp
  exact N.smul_mem (f.coeff d) (hmono ((d.erase 0).sum (fun _ e ↦ e)) d rfl hd0)

/-- Theorem 5.3(1): $\mathrm{Sk}_p$ is generated by $p$ elements. -/
theorem t5_3_generated_by_p {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    ∃ M : Finset (Sk F p), M.card = p ∧ IsGeneratedBy F M :=
  ⟨skGenerators F p, skGenerators_card, t5_3_generated_by_skGenerators hp⟩

end Generation

/-! ### 3. Primality of $\mathrm{Sk}_p$ (Theorem 5.3(2)) -/

section Primality

/-- Over any nontrivial commutative ring of characteristic `p > 0`, `Sk F p` is nontrivial. -/
theorem nontrivial_sk {F : Type*} [CommRing F] [Nontrivial F] {p : ℕ} [CharP F p]
    (hp : 0 < p) : Nontrivial (Sk F p) :=
  ⟨⟨ofGelfandDorfman 1, 0, fun h ↦
    skMonomial_ne_zero_of_lt (F := F) (p := p) (d := 0) (fun _ ↦ hp) <| by
      simpa using ofGelfandDorfman.injective h⟩⟩

/-- Theorem 5.3(2): $\mathrm{Sk}_p$ is a prime non-associative $F$-algebra. -/
theorem t5_3_isPrime {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    NonAssocAlg.IsPrime F (Sk F p) := by
  classical
  have hp2 : 2 ≤ p := ((CharP.char_is_prime_or_zero F p).resolve_right hp.ne').two_le
  rw [NonAssocAlg.isPrime_iff]
  refine ⟨nontrivial_sk hp, fun I J hIJ ↦ ?_⟩
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨hI, hJ⟩ := hboth
  have hu0_ex : ∃ u₀ ∈ I, u₀ ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hI ((NonAssocIdeal.eq_bot_iff I).mpr hcon)
  have hv0_ex : ∃ v₀ ∈ J, v₀ ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hJ ((NonAssocIdeal.eq_bot_iff J).mpr hcon)
  obtain ⟨u₀, hu₀I, hu₀⟩ := hu0_ex
  obtain ⟨v₀, hv₀J, hv₀⟩ := hv0_ex
  obtain ⟨k, hk, hu_mem⟩ := lem5_25 hp I hu₀I hu₀
  obtain ⟨m, hm, hv_mem⟩ := lem5_25 hp J hv₀J hv₀
  have hv_mem' :
      (ofGelfandDorfman (∏ j : Fin m, skRingVar F p j.1 ^ (p - 1)) : Sk F p) ∈ J := by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ skRingVar F p j ^ (p - 1)) m]
    exact hv_mem
  have hv_ne : (ofGelfandDorfman (∏ j : Fin m, skRingVar F p j.1 ^ (p - 1)) : Sk F p) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ ofGelfandDorfman.injective]
    exact prod_skRingVar_pow_ne_zero hp (fun _ _ _ _ h ↦ Fin.ext h) (fun _ _ ↦ by omega)
  obtain ⟨q, hkq, e, he_le, he_q, ht_mem⟩ :=
    lem5_2 hp J (fun _ : Fin m ↦ p - 1) hv_mem' hv_ne (Nat.succ_pos k)
  let U : SkRing F p := ∏ j ∈ Finset.range k, skRingVar F p j ^ (p - 1)
  let T : SkRing F p := ∏ j ∈ Finset.Icc (k + 1) q, skRingVar F p (j - 1) ^ e j
  have hut_bot :
      (ofGelfandDorfman U : Sk F p) * ofGelfandDorfman T ∈ (⊥ : NonAssocIdeal F (Sk F p)) :=
    hIJ ▸ NonAssocIdeal.mul_mem_mul hu_mem ht_mem
  rw [NonAssocIdeal.mem_bot, sk_ofGelfandDorfman_mul,
    map_eq_zero_iff _ ofGelfandDorfman.injective] at hut_bot
  let P₁ : SkRing F p := ∏ j ∈ Finset.Icc (k + 1) (q - 1), skRingVar F p (j - 1) ^ e j
  have hIcc : Finset.Icc (k + 1) q = insert q (Finset.Icc (k + 1) (q - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hT_split : T = P₁ * skRingVar F p (q - 1) ^ e q := by
    dsimp only [T, P₁]
    rw [hIcc, Finset.prod_insert (fun h ↦ by rw [Finset.mem_Icc] at h; omega), mul_comm]
  have hut_split : U * skDeriv F p T =
      (e q : F) • (U * P₁ * skRingVar F p (q - 1) ^ (e q - 1) * skRingVar F p q) +
        U * (skRingVar F p (q - 1) ^ e q * skDeriv F p P₁) := by
    rw [hT_split, (skDeriv F p).leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      skDeriv_skRingVar_pow, show q - 1 + 1 = q by omega, mul_smul_comm, mul_smul_comm]
    rw [mul_assoc (U * P₁), mul_assoc U P₁]
  let d_U : ℕ →₀ ℕ := ∑ j ∈ Finset.range k, Finsupp.single j (p - 1)
  let d_P₁ : ℕ →₀ ℕ := ∑ j ∈ Finset.Icc (k + 1) (q - 1), Finsupp.single (j - 1) (e j)
  let dStar : ℕ →₀ ℕ := d_U + d_P₁ + Finsupp.single (q - 1) (e q - 1) + Finsupp.single q 1
  have hd_U_eval : ∀ i, d_U i = if i < k then p - 1 else 0 := fun i ↦ by
    dsimp only [d_U]; rw [finsupp_sum_apply]
    split_ifs with hi
    · rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [hne])
        (fun h ↦ absurd (Finset.mem_range.mpr hi) h), Finsupp.single_eq_same]
    · exact Finset.sum_eq_zero fun j hj ↦ by rw [Finset.mem_range] at hj; simp [show j ≠ i by omega]
  have hd_P₁_eval : ∀ i, d_P₁ i = if k ≤ i ∧ i ≤ q - 2 then e (i + 1) else 0 := fun i ↦ by
    dsimp only [d_P₁]; rw [finsupp_sum_apply]
    split_ifs with hi
    · rw [Finset.sum_eq_single (i + 1)
        (fun j hj hne ↦ by rw [Finset.mem_Icc] at hj; simp [show j - 1 ≠ i by omega])
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h),
        show i + 1 - 1 = i by omega, Finsupp.single_eq_same]
    · exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; simp [show j - 1 ≠ i by omega]
  have hdStar_q : dStar q = 1 := by
    simp only [dStar, Finsupp.add_apply, hd_U_eval, hd_P₁_eval, Finsupp.single_apply]
    split_ifs <;> omega
  have hdStar_lt : ∀ i, dStar i < p := fun i ↦ by
    simp only [dStar, Finsupp.add_apply, hd_U_eval, hd_P₁_eval, Finsupp.single_apply]
    have he_qq : e q ≤ p - 1 := he_le q hkq (le_refl q)
    split_ifs with h1 h2 h3 h4
    all_goals try omega
    have he_i : e (i + 1) ≤ p - 1 := he_le (i + 1) (by omega) (by omega)
    omega
  have hterm1_eq : U * P₁ * skRingVar F p (q - 1) ^ (e q - 1) * skRingVar F p q =
      skMonomial F p dStar := by
    have hU : U = skMonomial F p d_U := prod_skRingVar_pow_eq_skMonomial p _ _ _
    have hP₁ : P₁ = skMonomial F p d_P₁ := prod_skRingVar_pow_eq_skMonomial p _ _ _
    rw [hU, hP₁, ← skMonomial_single F p (q - 1) (e q - 1),
      ← pow_one (skRingVar F p q), ← skMonomial_single F p q 1,
      ← skMonomial_add, ← skMonomial_add, ← skMonomial_add]
  let u_poly : MvPolynomial ℕ F := ∏ j ∈ Finset.range k, MvPolynomial.X j ^ (p - 1)
  let p₁ : MvPolynomial ℕ F := ∏ j ∈ Finset.Icc (k + 1) (q - 1), MvPolynomial.X (j - 1) ^ e j
  have hU_mk : U = Ideal.Quotient.mk (skIdeal F p) u_poly := by
    simp [U, u_poly, skRingVar_def, map_prod, map_pow]
  have hP₁_mk : P₁ = Ideal.Quotient.mk (skIdeal F p) p₁ := by
    simp [P₁, p₁, skRingVar_def, map_prod, map_pow]
  have hterm2_mk : U * (skRingVar F p (q - 1) ^ e q * skDeriv F p P₁) =
      Ideal.Quotient.mk (skIdeal F p)
        (u_poly * (MvPolynomial.X (q - 1) ^ e q * skPolyDeriv F p₁)) := by
    rw [hU_mk, hP₁_mk, skDeriv_mk, skRingVar_def, ← map_pow, ← map_mul, ← map_mul]
  have hterm2_varsLt : VarsLt q (u_poly * (MvPolynomial.X (q - 1) ^ e q * skPolyDeriv F p₁)) := by
    refine varsLt_mul ?_ (varsLt_mul ?_ (varsLt_mono (by omega : q - 1 + 1 ≤ q)
      (varsLt_skPolyDeriv ?_)))
    · exact varsLt_prod q _ _ fun j hj ↦ varsLt_X_pow (by rw [Finset.mem_range] at hj; omega)
    · exact varsLt_X_pow (by omega)
    · exact varsLt_prod (q - 1) _ _ fun j hj ↦ varsLt_X_pow (by rw [Finset.mem_Icc] at hj; omega)
  have hterm2_coeff :
      (u_poly * (MvPolynomial.X (q - 1) ^ e q * skPolyDeriv F p₁)).coeff dStar = 0 := by
    by_contra hne
    have hq0 := hterm2_varsLt dStar (MvPolynomial.mem_support_iff.mpr hne) q (le_refl q)
    omega
  have hcoeff := congrArg (skCoeff F p dStar hdStar_lt) hut_bot
  simp only [hut_split, map_add, map_smul, hterm1_eq, skCoeff_skMonomial, ↓reduceIte,
    hterm2_mk, skCoeff_mk, hterm2_coeff, map_zero, add_zero, smul_eq_mul, mul_one] at hcoeff
  have heq_lt : e q < p := by have := he_le q hkq (le_refl q); omega
  exact Nat.not_dvd_of_pos_of_lt he_q heq_lt ((CharP.cast_eq_zero_iff F p (e q)).mp hcoeff)

end Primality

/-! ### 4. Bounded-index r-nilpotency and sharpness (Theorem 5.3(3)) -/

section RNilBoundedIndex

/-- Positive right powers in any zero-translation Gel'fand–Dorfman algebra `GelfandDorfman D 0`
satisfy `rpow (ofGelfandDorfman a) n = ofGelfandDorfman (a * D a ^ (n - 1))`. -/
private lemma rpow_ofGelfandDorfman_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (a : A) :
    ∀ {n : ℕ}, 1 ≤ n →
      rpow (ofGelfandDorfman (D := D) (c := 0) a) n = ofGelfandDorfman (a * D a ^ (n - 1))
  | 0, hn => absurd hn (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
    rw [rpow_succ_of_pos _ (Nat.succ_pos n),
      rpow_ofGelfandDorfman_zero D a (Nat.succ_le_succ (Nat.zero_le n)),
      ofGelfandDorfman_mul, zero_mul, zero_mul, add_zero, mul_assoc, ← pow_succ]
    rfl

/-- Every derivation image in `SkRing F p` has `p`-th power `0` over a field of characteristic
`p > 0`. -/
theorem skDeriv_pow_char {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p)
    (a : SkRing F p) : skDeriv F p a ^ p = 0 := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP (MvPolynomial ℕ F) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (σ := ℕ) (R := F)) p
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [skDeriv_mk, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  let g := skPolyDeriv F f
  have hg_pow : g ^ p = ∑ d ∈ g.support, MvPolynomial.monomial (p • d) (g.coeff d ^ p) := by
    conv_lhs => rw [g.as_sum]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun d _ ↦ MvPolynomial.monomial_pow
  rw [hg_pow]
  refine sum_mem fun d hd ↦ ?_
  have hd_ne : d ≠ 0 := by
    intro h0; subst h0
    exact (MvPolynomial.mem_support_iff.mp hd) (skPolyDeriv_coeff_zero f)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
  have hi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hmem : MvPolynomial.monomial (p • d) (1 : F) ∈ skIdeal F p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← skMonomial_def]
    exact skMonomial_eq_zero_of_ge (i := i)
      (by simp only [Finsupp.smul_apply, smul_eq_mul]; nlinarith)
  have hsmul : MvPolynomial.monomial (p • d) (g.coeff d ^ p) =
      MvPolynomial.C (g.coeff d ^ p) * MvPolynomial.monomial (p • d) (1 : F) := by
    rw [MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
  rw [hsmul]
  exact (skIdeal F p).mul_mem_left _ hmem

/-- Theorem 5.3(3): $\mathrm{Sk}_p$ is r-nil of bounded index `p + 1`. -/
theorem t5_3_isRNilOfBoundedIndex {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    IsRNilOfBoundedIndex (Sk F p) (p + 1) := by
  rw [isRNilOfBoundedIndex_iff]
  refine ⟨Nat.succ_pos p, fun x ↦ ?_⟩
  rw [← ofGelfandDorfman_toGelfandDorfman x,
    rpow_ofGelfandDorfman_zero (skDeriv F p) (toGelfandDorfman x) (Nat.le_add_left 1 p),
    Nat.add_sub_cancel, skDeriv_pow_char hp, mul_zero, map_zero]

/-- Corollary of Theorem 5.3(3): $\mathrm{Sk}_p$ is an r-nil algebra. -/
theorem t5_3_isRNil {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    IsRNil (Sk F p) :=
  (t5_3_isRNilOfBoundedIndex hp).isRNil

/-- Sharpness of the r-nil bounded index `p + 1`: `Sk F p` is not r-nil of bounded index `p`,
witnessed by `1 + x₁`. -/
theorem not_isRNilOfBoundedIndex_char {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    ¬ IsRNilOfBoundedIndex (Sk F p) p := by
  rw [isRNilOfBoundedIndex_iff]
  intro ⟨_, hall⟩
  let a : SkRing F p := 1 + skRingVar F p 0
  have hpow := hall (ofGelfandDorfman a)
  rw [rpow_ofGelfandDorfman_zero (skDeriv F p) a hp] at hpow
  have ha_deriv : skDeriv F p a = skRingVar F p 1 := by
    dsimp only [a]; rw [map_add, (skDeriv F p).map_one_eq_zero, zero_add, skDeriv_skRingVar]
  have ha_eq : a * skDeriv F p a ^ (p - 1) = 0 := by
    simpa only [map_zero] using ofGelfandDorfman.injective hpow
  rw [ha_deriv] at ha_eq
  let d : ℕ →₀ ℕ := Finsupp.single 1 (p - 1)
  have hd : ∀ i, d i < p := fun i ↦ by
    simp only [d, Finsupp.single_apply]; split_ifs <;> omega
  have hcoeff := congrArg (skCoeff F p d hd) ha_eq
  have hsum : a * skRingVar F p 1 ^ (p - 1) =
      skMonomial F p d + skMonomial F p (Finsupp.single 0 1 + d) := by
    dsimp only [a, d]
    rw [add_mul, one_mul, skMonomial_single, ← pow_one (skRingVar F p 0), ← skMonomial_single,
      ← skMonomial_single, ← skMonomial_add]
  have hne : Finsupp.single 0 1 + d ≠ d := fun h ↦ by
    have h0 := congrArg (fun g : ℕ →₀ ℕ ↦ g 0) h
    simp [d] at h0
  simp only [hsum, map_add, skCoeff_skMonomial, ↓reduceIte,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero, map_zero] at hcoeff
  exact one_ne_zero hcoeff

end RNilBoundedIndex

/-! ### 5. Weak solvability and combined Theorem 5.3 (Theorem 5.3(4)) -/

section WeakSolvability

private lemma solvableEval_poly_bounds {F : Type*} [CommRing F] (m : ℕ) :
    ∀ (n : ℕ) (φ : Fin (2 ^ n) → GelfandDorfman (skPolyDeriv F) 0),
      (∀ j, VarsLt m (toGelfandDorfman (φ j))) →
      VarsLt (m + n) (toGelfandDorfman (solvableEval n φ)) ∧
        (1 ≤ n → ∀ d ∈ (toGelfandDorfman (solvableEval n φ)).support,
          2 ^ (n - 1) ≤ d.sum (fun _ e ↦ e))
  | 0, φ, hφ => ⟨by simpa using hφ ⟨0, by simp⟩, fun h1 ↦ absurd h1 (by omega)⟩
  | n + 1, φ, hφ => by
    let φL : Fin (2 ^ n) → GelfandDorfman (skPolyDeriv F) 0 := fun i ↦
      φ ⟨i.1, Nat.lt_of_lt_of_le i.2 (by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by decide))⟩
    let φR : Fin (2 ^ n) → GelfandDorfman (skPolyDeriv F) 0 := fun i ↦
      φ ⟨2 ^ n + i.1, by rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_lt_add_left i.2 _⟩
    have ihL := solvableEval_poly_bounds m n φL fun i ↦ hφ _
    have ihR := solvableEval_poly_bounds m n φR fun i ↦ hφ _
    have heval : toGelfandDorfman (solvableEval (n + 1) φ) =
        toGelfandDorfman (solvableEval n φL) *
          skPolyDeriv F (toGelfandDorfman (solvableEval n φR)) := by
      rw [solvableEval_succ, toGelfandDorfman_mul, zero_mul, zero_mul, add_zero]
    refine ⟨?_, fun _ d hd ↦ ?_⟩
    · rw [heval, ← Nat.add_assoc]
      exact varsLt_mul (varsLt_mono (Nat.le_succ _) ihL.1) (varsLt_skPolyDeriv ihR.1)
    · rw [heval, MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
      obtain ⟨⟨d₁, d₂⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [Finset.mem_antidiagonal] at hx
      have h1 : d₁ ∈ (toGelfandDorfman (solvableEval n φL)).support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)
      have h2 : d₂ ∈ (skPolyDeriv F (toGelfandDorfman (solvableEval n φR))).support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
      obtain ⟨e, he, he_pos, hdeg, _⟩ := skPolyDeriv_support_exists _ h2
      have hsum : d.sum (fun _ v ↦ v) = d₁.sum (fun _ v ↦ v) + d₂.sum (fun _ v ↦ v) := by
        rw [← hx, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      rcases n with _ | k
      · simp only [Nat.zero_add, Nat.sub_self, pow_zero]
        rw [hsum, hdeg]; omega
      · have hk1 := ihL.2 (Nat.succ_pos k) d₁ h1
        have hk2 := ihR.2 (Nat.succ_pos k) e he
        rw [hsum, hdeg, Nat.add_sub_cancel, show k + 1 = (k + 1 - 1) + 1 by omega, pow_succ']
        omega

/-- Theorem 5.3(4): $\mathrm{Sk}_p$ is a weakly solvable algebra. -/
theorem t5_3_isWeaklySolvable {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    IsWeaklySolvable (Sk F p) := by
  classical
  rw [isWeaklySolvable_iff]
  intro S
  have hD : ∀ P : MvPolynomial ℕ F,
      Ideal.Quotient.mkₐ F (skIdeal F p) (skPolyDeriv F P) =
        skDeriv F p (Ideal.Quotient.mkₐ F (skIdeal F p) P) := fun P ↦ by
    simp only [Ideal.Quotient.mkₐ_eq_mk, skDeriv_mk]
  have hc : Ideal.Quotient.mkₐ F (skIdeal F p) 0 = 0 := map_zero _
  let skQuotHom : GelfandDorfman (skPolyDeriv F) 0 →ₙₐ[F] Sk F p :=
    GelfandDorfman.map (Ideal.Quotient.mkₐ F (skIdeal F p)) hD hc
  choose liftPoly hlift using fun x : Sk F p ↦
    Ideal.Quotient.mk_surjective (toGelfandDorfman x)
  let m : ℕ := S.sup fun x ↦ (liftPoly x).support.sup fun d ↦ d.support.sup (· + 1)
  have hm_lt : ∀ x ∈ S, VarsLt m (liftPoly x) := fun x hx d hd i hi ↦ by
    by_contra hdi
    have h1 : i + 1 ≤ d.support.sup (· + 1) := Finset.le_sup (Finsupp.mem_support_iff.mpr hdi)
    have h2 : d.support.sup (· + 1) ≤ (liftPoly x).support.sup fun e ↦ e.support.sup (· + 1) :=
      Finset.le_sup (f := fun e : ℕ →₀ ℕ ↦ e.support.sup (· + 1)) hd
    have h3 : (liftPoly x).support.sup (fun e ↦ e.support.sup (· + 1)) ≤ m :=
      Finset.le_sup (f := fun y : Sk F p ↦ (liftPoly y).support.sup fun e ↦ e.support.sup (· + 1))
        hx
    omega
  let t : ℕ := p * (m + 1) + 2 * p + 1
  let n : ℕ := 2 * t + 1
  have hn_pos : 1 ≤ n := by omega
  have hpow_gt : p * (m + n) < 2 ^ (n - 1) := by
    have ht_lt : t < 2 ^ t := Nat.lt_two_pow_self
    have hpow_mul : 2 ^ (n - 1) = 2 ^ t * 2 ^ t := by
      rw [show n - 1 = t + t by omega, pow_add]
    have h1 : t + 1 ≤ 2 ^ t := ht_lt
    have h2 : p * (m + 1) + 2 * p + 2 ≤ 2 ^ t := by omega
    have hmul : (p * (m + 1) + 2 * p + 2) * (t + 1) ≤ 2 ^ (n - 1) := by
      rw [hpow_mul]; exact Nat.mul_le_mul h2 h1
    have hlin : p * (m + n) < (p * (m + 1) + 2 * p + 2) * (t + 1) := by
      calc
        p * (m + n) = p * (m + 1) + 2 * p * t := by
          rw [show m + n = (m + 1) + 2 * t by omega]; ring
        _ < (p * (m + 1) + 2 * p + 2) * 1 + (p * (m + 1) + 2 * p + 2) * t := by
          have hle : 2 * p * t ≤ (p * (m + 1) + 2 * p + 2) * t := Nat.mul_le_mul_right t (by omega)
          omega
        _ = (p * (m + 1) + 2 * p + 2) * (t + 1) := by ring
    exact lt_of_lt_of_le hlin hmul
  refine ⟨n, (isSolvableWrt_iff S n).mpr fun ψ hψ ↦ ?_⟩
  let φ : Fin (2 ^ n) → GelfandDorfman (skPolyDeriv F) 0 := fun j ↦
    ofGelfandDorfman (liftPoly (ψ j))
  have hφ_lift : ∀ j, skQuotHom (φ j) = ψ j := fun j ↦ by
    dsimp only [skQuotHom, φ]
    rw [GelfandDorfman.map_apply (Ideal.Quotient.mkₐ F (skIdeal F p)) hD hc
      (ofGelfandDorfman (liftPoly (ψ j))),
      toGelfandDorfman_ofGelfandDorfman, Ideal.Quotient.mkₐ_eq_mk, hlift,
      ofGelfandDorfman_toGelfandDorfman]
  have hφ_lt : ∀ j, VarsLt m (toGelfandDorfman (φ j)) := fun j ↦ by
    simpa [φ] using hm_lt (ψ j) (hψ j)
  obtain ⟨hP_lt, hP_deg⟩ := solvableEval_poly_bounds m n φ hφ_lt
  let P : MvPolynomial ℕ F := toGelfandDorfman (solvableEval n φ)
  have hP_zero : Ideal.Quotient.mk (skIdeal F p) P = 0 := by
    rw [mk_eq_sum_reduced_skMonomial]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    exfalso
    rw [Finset.mem_filter] at hd
    have hdeg_le : 2 ^ (n - 1) ≤ d.sum (fun _ e ↦ e) := hP_deg hn_pos d hd.1
    have hsupp_sub : d.support ⊆ Finset.range (m + n) := fun i hi ↦ by
      rw [Finset.mem_range]; by_contra hge; push Not at hge
      exact (Finsupp.mem_support_iff.mp hi) (hP_lt d hd.1 i hge)
    have hdeg_ub : d.sum (fun _ e ↦ e) ≤ p * (m + n) := by
      rw [Finsupp.sum]
      calc
        ∑ i ∈ d.support, d i ≤ ∑ _ ∈ d.support, p :=
          Finset.sum_le_sum fun i hi ↦ le_of_lt (hd.2 i hi)
        _ ≤ ∑ _ ∈ Finset.range (m + n), p :=
          Finset.sum_le_sum_of_subset hsupp_sub
        _ = (m + n) * p := by simp
        _ = p * (m + n) := Nat.mul_comm _ _
    omega
  have hsol : solvableEval n ψ = skQuotHom (solvableEval n φ) := by
    rw [map_solvableEval]
    exact congrArg (solvableEval n) (funext fun j ↦ (hφ_lift j).symm)
  rw [hsol]
  dsimp only [skQuotHom]
  rw [GelfandDorfman.map_apply (Ideal.Quotient.mkₐ F (skIdeal F p)) hD hc (solvableEval n φ),
    Ideal.Quotient.mkₐ_eq_mk, hP_zero, map_zero]

/-- Theorem 5.3: Over a field of characteristic `p > 0`, the Novikov algebra `Sk F p` is
generated by `p` elements, prime, r-nil of bounded index `p + 1`, and weakly solvable. -/
theorem t5_3 {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    (∃ M : Finset (Sk F p), M.card = p ∧ IsGeneratedBy F M) ∧
      NonAssocAlg.IsPrime F (Sk F p) ∧
      IsRNilOfBoundedIndex (Sk F p) (p + 1) ∧
      IsWeaklySolvable (Sk F p) :=
  ⟨t5_3_generated_by_p hp, t5_3_isPrime hp, t5_3_isRNilOfBoundedIndex hp, t5_3_isWeaklySolvable hp⟩

end WeakSolvability

/-! ### 6. Strict inclusion of radicals (Section 5, Corollary) -/

section StrictInclusion

/-- For any left Novikov `R`-algebra `A`, the Baer radical is contained in the meet of the Köthe
radical and the weakly solvable radical:
$\mathcal{B}(A) \subseteq \mathcal{K}(A) \cap \mathcal{WS}(A)$. -/
theorem baerRadical_le_kothe_inf_weaklySolvable (R A : Type*) [CommRing R] [LeftNovikovRing A]
    [LeftNovikovAlgebra R A] :
    baerRadical R A ≤ kotheRadical R A ⊓ weaklySolvableRadical R A :=
  le_inf (baerRadical_le_kotheRadical R A) (baerRadical_le_weaklySolvableRadical R A)

/-- Because $\mathrm{Sk}_p$ is prime (Theorem 5.3(2)), its Baer radical vanishes:
$\mathcal{B}(\mathrm{Sk}_p) = 0$. -/
theorem baerRadical_sk {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    baerRadical F (Sk F p) = ⊥ :=
  (baerRadical_eq_bot_iff_isSemiprime F (Sk F p)).mpr (t5_3_isPrime hp).isSemiprime

private lemma nontrivial_nonAssocIdeal_sk {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) : Nontrivial (NonAssocIdeal F (Sk F p)) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  obtain ⟨x, y, hxy⟩ := nontrivial_sk (F := F) hp
  have hx0 : x = 0 := NonAssocIdeal.mem_bot.mp (by rw [h]; exact NonAssocIdeal.mem_top)
  have hy0 : y = 0 := NonAssocIdeal.mem_bot.mp (by rw [h]; exact NonAssocIdeal.mem_top)
  exact hxy (hx0.trans hy0.symm)

/-- Consequently, $\mathrm{Sk}_p$ does not belong to the Baer radical class $\mathcal{B}$. -/
theorem not_isBaerRadical_sk {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    ¬IsBaerRadical F (Sk F p) := by
  rw [isBaerRadical_iff, baerRadical_sk hp]
  have hnt : Nontrivial (NonAssocIdeal F (Sk F p)) := nontrivial_nonAssocIdeal_sk (F := F) hp
  exact bot_ne_top

/-- Because $\mathrm{Sk}_p$ is r-nil (Theorem 5.3(3)), its Köthe radical equals the whole algebra:
$\mathcal{K}(\mathrm{Sk}_p) = \mathrm{Sk}_p$. -/
theorem kotheRadical_sk {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    kotheRadical F (Sk F p) = ⊤ :=
  top_unique (le_kotheRadical ((t5_3_isRNil hp).of_injective
    (⊤ : NonAssocIdeal F (Sk F p)).subtype_injective))

/-- Because $\mathrm{Sk}_p$ is weakly solvable (Theorem 5.3(4)), its weakly solvable radical equals
the whole algebra: $\mathcal{WS}(\mathrm{Sk}_p) = \mathrm{Sk}_p$. -/
theorem weaklySolvableRadical_sk {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : 0 < p) :
    weaklySolvableRadical F (Sk F p) = ⊤ :=
  top_unique (le_weaklySolvableRadical ((t5_3_isWeaklySolvable hp).of_injective
    (⊤ : NonAssocIdeal F (Sk F p)).subtype_injective))

/-- Ideal-level strict inclusion on $\mathrm{Sk}_p$:
$\mathcal{B}(\mathrm{Sk}_p) < \mathcal{K}(\mathrm{Sk}_p) \cap \mathcal{WS}(\mathrm{Sk}_p)$. -/
theorem baerRadical_lt_kothe_inf_weaklySolvable_sk {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) :
    baerRadical F (Sk F p) < kotheRadical F (Sk F p) ⊓ weaklySolvableRadical F (Sk F p) := by
  rw [baerRadical_sk hp, kotheRadical_sk hp, weaklySolvableRadical_sk hp, inf_idem]
  have hnt : Nontrivial (NonAssocIdeal F (Sk F p)) := nontrivial_nonAssocIdeal_sk (F := F) hp
  exact bot_lt_top

universe u in
/-- **Section 5 Corollary**: In the variety of Novikov algebras over a field `F` of characteristic
`p > 0`, the Baer radical class $\mathcal{B}$ is strictly contained in
$\mathcal{K} \cap \mathcal{WS}$. -/
theorem baer_strict_sub_kothe_inter_weaklySolvable (F : Type u) [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) :
    (∀ (A : Type u) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
      IsBaerRadical F A → IsRNil A ∧ IsWeaklySolvable A) ∧
    ∃ (A : Type u) (_ : LeftNovikovRing A) (_ : LeftNovikovAlgebra F A),
      IsRNil A ∧ IsWeaklySolvable A ∧ ¬IsBaerRadical F A := by
  refine ⟨fun A _ _ hB ↦ ?_, Sk F p, inferInstance, inferInstance,
    t5_3_isRNil hp, t5_3_isWeaklySolvable hp, not_isBaerRadical_sk hp⟩
  have hB_top : baerRadical F A = ⊤ := (isBaerRadical_iff F A).mp hB
  have hK_top : kotheRadical F A = ⊤ :=
    top_unique (hB_top ▸ baerRadical_le_kotheRadical F A)
  have hWS_top : weaklySolvableRadical F A = ⊤ :=
    top_unique (hB_top ▸ baerRadical_le_weaklySolvableRadical F A)
  have heK_surj : Function.Surjective (kotheRadical F A).subtype :=
    fun x ↦ ⟨⟨x, by rw [hK_top]; exact NonAssocIdeal.mem_top⟩, rfl⟩
  have heWS_surj : Function.Surjective (weaklySolvableRadical F A).subtype :=
    fun x ↦ ⟨⟨x, by rw [hWS_top]; exact NonAssocIdeal.mem_top⟩, rfl⟩
  exact ⟨(isRNil_kotheRadical F A).map_of_surjective heK_surj,
    (isWeaklySolvable_weaklySolvableRadical F A).map_of_surjective heWS_surj⟩

/-- Concrete intended-domain joint non-vacuity check on `Sk (ZMod 3) 3`: all hypotheses of
Theorem 5.3 and the Section 5 Corollary hold jointly on a non-commutative, non-associative prime
r-nil Novikov algebra over `ZMod 3`. -/
theorem sk_zmod3_joint_witness :
    Nontrivial (Sk (ZMod 3) 3) ∧
      (∃ M : Finset (Sk (ZMod 3) 3), M.card = 3 ∧ IsGeneratedBy (ZMod 3) M) ∧
      NonAssocAlg.IsPrime (ZMod 3) (Sk (ZMod 3) 3) ∧
      IsRNilOfBoundedIndex (Sk (ZMod 3) 3) 4 ∧
      ¬IsRNilOfBoundedIndex (Sk (ZMod 3) 3) 3 ∧
      IsWeaklySolvable (Sk (ZMod 3) 3) ∧
      ¬IsBaerRadical (ZMod 3) (Sk (ZMod 3) 3) ∧
      baerRadical (ZMod 3) (Sk (ZMod 3) 3) <
        kotheRadical (ZMod 3) (Sk (ZMod 3) 3) ⊓
          weaklySolvableRadical (ZMod 3) (Sk (ZMod 3) 3) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : 0 < 3 := by decide
  exact ⟨nontrivial_sk hp, t5_3_generated_by_p hp, t5_3_isPrime hp,
    t5_3_isRNilOfBoundedIndex hp, not_isRNilOfBoundedIndex_char hp,
    t5_3_isWeaklySolvable hp, not_isBaerRadical_sk hp,
    baerRadical_lt_kothe_inf_weaklySolvable_sk hp⟩

end StrictInclusion

end Papers.arxiv_2610_36903
