module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendry M. Lim, "Normal-ordered equivalent
   of the Weyl ordering of $\hat{q}^j \hat{p}^k$", arXiv:2602.21538 (v1),
   https://arxiv.org/abs/2602.21538v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21538.AlternativeMethods
public import Papers.arxiv_2602_21538.Defs
public import Papers.arxiv_2602_21538.MainTheorem
public import Papers.arxiv_2602_21538.WeylModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consistency of Alternative Normal-Ordering Methods with the Main Theorem

This module proves that both alternative methods discussed in Section 3 ("Concluding Remarks",
`preprint_1.tex:222-254`) of Hendry M. Lim, *Normal-ordered equivalent of the Weyl ordering of
$\hat{q}^j \hat{p}^k$* (`arXiv:2602.21538v1`) reproduce the Main Theorem coefficients
`hCoeff ℏ j k u v` exactly:

- **Cahill–Glauber consistency (`preprint_1.tex:226-230`)**: substituting
  `cahill_glauber_weylOrder` into `weylOrderDistinct_eq_sum_weylOrderDistinct_ladder` yields
  `cahillGlauberWeylNormalOrder`, which under the explicit bijection `(d, l) ↔ (u, v)`
  (`u = l`, `v = d - l`) matches the Main Theorem term-by-term (`cahillGlauberWeylCoeff_eq_hCoeff`,
  `cahillGlauberNormalOrder_eq_mainTheorem`).
- **Blasiak boson-string consistency (`preprint_1.tex:232-254`)**: applying
  `bosonString_eq_normalOrder_nonneg` and `bosonString_eq_normalOrder_neg` to every word in
  `weylOrderDistinct_eq_sum_bosonString_ladder` produces `blasiakWeylNormalOrder` with explicit
  normal-ordered coefficients `blasiakWeylCoeff ℏ j k u v`, which by PBW uniqueness in
  `WeylAlgebra ℂ Unit` (`weylOrderDistinct_normalOrder_coeff_unique`) equal `hCoeff ℏ j k u v`
  for every `2 * u + v ≤ j + k` (`blasiakWeylCoeff_eq_hCoeff`,
  `blasiakWeylNormalOrder_eq_mainTheorem`).

## Main declarations

- `Papers.arxiv_2602_21538.cahillGlauberWeylNormalOrder`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_eq_cahillGlauberNormalOrder`,
  `Papers.arxiv_2602_21538.cahillGlauberWeylCoeff_eq_hCoeff`,
  `Papers.arxiv_2602_21538.cahillGlauberNormalOrder_eq_mainTheorem`: Cahill–Glauber consistency.
- `Papers.arxiv_2602_21538.blasiakWordCoeff`,
  `Papers.arxiv_2602_21538.blasiakWeylCoeff`,
  `Papers.arxiv_2602_21538.blasiakWeylNormalOrder`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_eq_blasiakWeylNormalOrder`,
  `Papers.arxiv_2602_21538.blasiakWeylCoeff_eq_hCoeff`,
  `Papers.arxiv_2602_21538.blasiakWeylNormalOrder_eq_mainTheorem`: Blasiak boson-string
  consistency.

## Source correspondence

- `preprint_1.tex:226-230` — `cahillGlauberWeylNormalOrder`,
  `weylOrderDistinct_eq_cahillGlauberNormalOrder`, `cahillGlauberNormalOrder_eq_mainTheorem`.
- `preprint_1.tex:232-254` — `blasiakWeylCoeff`, `blasiakWeylNormalOrder`,
  `weylOrderDistinct_eq_blasiakWeylNormalOrder`, `blasiakWeylCoeff_eq_hCoeff`,
  `blasiakWeylNormalOrder_eq_mainTheorem`.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. Cahill–Glauber Consistency with the Main Theorem (`preprint_1.tex:226-230`) -/

section CahillGlauberConsistency

/-- Normal-ordered expression for `weylOrderDistinct q p j k` obtained by applying Cahill–Glauber
(`cahill_glauber_weylOrder`) to each term of `weylOrderDistinct_eq_sum_weylOrderDistinct_ladder`
(`preprint_1.tex:228-230`). -/
noncomputable def cahillGlauberWeylNormalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) : A :=
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  ∑ d ∈ Finset.range (j + k + 1),
    ∑ l ∈ Finset.range (min d (j + k - d) + 1),
      (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
        ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
          (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) *
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (d.choose l : ℂ) *
          ((j + k - d).choose l : ℂ))) •
        (aDag ^ (j + k - d - l) * a ^ (d - l))

/-- Definitional unfolding lemma for `cahillGlauberWeylNormalOrder`. -/
theorem cahillGlauberWeylNormalOrder_def {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) :
    cahillGlauberWeylNormalOrder ℏ q p j k =
      ∑ d ∈ Finset.range (j + k + 1),
        ∑ l ∈ Finset.range (min d (j + k - d) + 1),
          (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
            ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
              (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) *
            (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (d.choose l : ℂ) *
              ((j + k - d).choose l : ℂ))) •
            (creationOfQP ℏ q p ^ (j + k - d - l) * annihilationOfQP ℏ q p ^ (d - l)) := by
  rfl

/-- Scalar `(u, v)` coefficient arising from Cahill–Glauber via `(d, l) = (u + v, u)`. -/
noncomputable def cahillGlauberWeylCoeff (ℏ : ℝ) (j k u v : ℕ) : ℂ :=
  ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
    ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
      (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ) *
    (((u.factorial : ℂ) / (2 : ℂ) ^ u) * ((u + v).choose u : ℂ) *
      ((j + k - (u + v)).choose u : ℂ))

/-- Definitional unfolding lemma for `cahillGlauberWeylCoeff`. -/
theorem cahillGlauberWeylCoeff_def (ℏ : ℝ) (j k u v : ℕ) :
    cahillGlauberWeylCoeff ℏ j k u v =
      ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
        ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
          (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ) *
        (((u.factorial : ℂ) / (2 : ℂ) ^ u) * ((u + v).choose u : ℂ) *
          ((j + k - (u + v)).choose u : ℂ)) := by
  rfl

/-- Term-by-term equality between `cahillGlauberWeylCoeff` and `hCoeff`. -/
theorem cahillGlauberWeylCoeff_eq_hCoeff (ℏ : ℝ) (j k u v : ℕ) :
    cahillGlauberWeylCoeff ℏ j k u v = hCoeff ℏ j k u v := by
  rw [cahillGlauberWeylCoeff_def, hCoeff_def, hCoeffUnit_def]
  ring

/-- Every canonical pair `[q, p] = i\hbar` (`0 < \hbar`) evaluates `weylOrderDistinct q p j k` to
`cahillGlauberWeylNormalOrder ℏ q p j k` (`preprint_1.tex:228-230`). -/
theorem weylOrderDistinct_eq_cahillGlauberNormalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (j k : ℕ) :
    weylOrderDistinct q p j k = cahillGlauberWeylNormalOrder ℏ q p j k := by
  rw [weylOrderDistinct_eq_sum_weylOrderDistinct_ladder hℏ q p j k,
    cahillGlauberWeylNormalOrder_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [cahill_glauber_weylOrder (ccr_ladder_of_qp hℏ hqp) d (j + k - d), Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul]

/-- Natural-units (`ℏ = 1`) specialization of `weylOrderDistinct_eq_cahillGlauberNormalOrder`. -/
theorem weylOrderDistinct_eq_cahillGlauberNormalOrder_unit {A : Type*} [Ring A] [Algebra ℂ A]
    {q p : A} (hqp : q * p - p * q = Complex.I • 1) (j k : ℕ) :
    weylOrderDistinct q p j k = cahillGlauberWeylNormalOrder 1 q p j k := by
  have hqp1 : q * p - p * q = (Complex.I * ((1 : ℝ) : ℂ)) • 1 := by simpa using hqp
  exact weylOrderDistinct_eq_cahillGlauberNormalOrder (show (0 : ℝ) < 1 by norm_num) hqp1 j k

/-- **Consistency of Cahill–Glauber with the Main Theorem (`preprint_1.tex:228-230`)**:
reindexing `(d, l) ↦ (u, v) = (l, d - l)` identifies `cahillGlauberWeylNormalOrder ℏ q p j k`
with the Main Theorem normal-ordered expansion for arbitrary `A`, `ℏ`, `q`, `p`. -/
theorem cahillGlauberNormalOrder_eq_mainTheorem {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) :
    cahillGlauberWeylNormalOrder ℏ q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeff ℏ j k u v •
            (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  let sDL : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (j + k + 1)).sigma fun d ↦ Finset.range (min d (j + k - d) + 1)
  let sUV : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range ((j + k) / 2 + 1)).sigma fun u ↦ Finset.range (j + k - 2 * u + 1)
  rw [cahillGlauberWeylNormalOrder_def]
  rw [Finset.sum_sigma' (Finset.range (j + k + 1))
    (fun d ↦ Finset.range (min d (j + k - d) + 1))
    (fun d l ↦ (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
      ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
        (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) *
      (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (d.choose l : ℂ) *
        ((j + k - d).choose l : ℂ))) •
      (creationOfQP ℏ q p ^ (j + k - d - l) * annihilationOfQP ℏ q p ^ (d - l)))]
  symm
  rw [Finset.sum_sigma' (Finset.range ((j + k) / 2 + 1))
    (fun u ↦ Finset.range (j + k - 2 * u + 1))
    (fun u v ↦ hCoeff ℏ j k u v •
      (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v))]
  symm
  refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p hp q hq hpq
    simp only [Finset.mem_sigma, Finset.mem_range] at hp hq
    have h1 : p.2 = q.2 := congrArg Sigma.fst hpq
    have h2 : p.1 - p.2 = q.1 - q.2 :=
      congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.2) hpq
    have hp1 : p.1 = q.1 := by omega
    cases p
    cases q
    simp only at h1 hp1
    subst h1
    subst hp1
    rfl
  · intro r hr
    simp only [Finset.mem_sigma, Finset.mem_range] at hr ⊢
    refine ⟨⟨r.1 + r.2, r.1⟩, ?_, ?_⟩
    · dsimp only
      omega
    · cases r
      simp only [Nat.add_sub_cancel_left]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    have hexp : j + k - p.1 - p.2 = j + k - 2 * p.2 - (p.1 - p.2) := by omega
    rw [← cahillGlauberWeylCoeff_eq_hCoeff ℏ j k p.2 (p.1 - p.2), cahillGlauberWeylCoeff_def,
      hadd, hexp]

end CahillGlauberConsistency

/-! ### 2. Blasiak Consistency with the Main Theorem (`preprint_1.tex:232-254`) -/

section BlasiakConsistency

private lemma sum_s_word {n : ℕ} (T : Finset (Fin n)) :
    (∑ m : Fin n, (if Fin.rev m ∈ T then 1 else 0 : ℕ)) = T.card := by
  rw [← Equiv.sum_comp Fin.revPerm]
  have hrev : ∀ x : Fin n, Fin.rev (Fin.revPerm x) = x := fun x ↦ Fin.rev_involutive x
  simp_rw [hrev]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, add_zero, smul_eq_mul,
    mul_one]
  congr 1
  ext x
  simp

private lemma sum_r_word {n : ℕ} (T : Finset (Fin n)) :
    (∑ m : Fin n, (if Fin.rev m ∈ T then 0 else 1 : ℕ)) = n - T.card := by
  rw [← Equiv.sum_comp Fin.revPerm]
  have hrev : ∀ x : Fin n, Fin.rev (Fin.revPerm x) = x := fun x ↦ Fin.rev_involutive x
  simp_rw [hrev]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_zero, zero_add, smul_eq_mul,
    mul_one]
  rw [show Finset.univ.filter (fun x : Fin n ↦ x ∉ T) = Tᶜ from by ext; simp,
    Finset.card_compl, Fintype.card_fin]

/-- Single-word Blasiak normal-ordering contribution at `(u, v)` from `T : Finset (Fin n)`. -/
noncomputable def blasiakWordCoeff {n : ℕ} (T : Finset (Fin n)) (u v : ℕ) : ℚ :=
  let r : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 0 else 1
  let s : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 1 else 0
  if hn : 0 < n then
    if 2 * T.card ≤ n then
      if v ∈ Finset.Icc (s ⟨0, hn⟩) (∑ m : Fin n, s m) ∧ u + v = T.card then
        blasiakCoeff r s v
      else 0
    else
      if n - 2 * u - v ∈ Finset.Icc (r ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
          (∑ m : Fin n, r m) ∧ u + v = T.card then
        blasiakCoeff (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) (n - 2 * u - v)
      else 0
  else if u = 0 ∧ v = 0 then 1 else 0

/-- Definitional unfolding lemma for `blasiakWordCoeff`. -/
theorem blasiakWordCoeff_def {n : ℕ} (T : Finset (Fin n)) (u v : ℕ) :
    blasiakWordCoeff T u v =
      let r : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 0 else 1
      let s : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 1 else 0
      if hn : 0 < n then
        if 2 * T.card ≤ n then
          if v ∈ Finset.Icc (s ⟨0, hn⟩) (∑ m : Fin n, s m) ∧ u + v = T.card then
            blasiakCoeff r s v
          else 0
        else
          if n - 2 * u - v ∈ Finset.Icc (r ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
              (∑ m : Fin n, r m) ∧ u + v = T.card then
            blasiakCoeff (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) (n - 2 * u - v)
          else 0
      else if u = 0 ∧ v = 0 then 1 else 0 := by
  rfl

private lemma blasiakWordCoeff_eq_zero_of_ne {n : ℕ} (T : Finset (Fin n)) {u v : ℕ}
    (hne : u + v ≠ T.card) : blasiakWordCoeff T u v = 0 := by
  rw [blasiakWordCoeff_def]
  by_cases hn : 0 < n
  · by_cases hle : 2 * T.card ≤ n
    · simp only [hn, ↓reduceDIte, hle, ↓reduceIte]
      exact ite_eq_right (fun h ↦ hne h.2)
    · simp only [hn, ↓reduceDIte, hle, ↓reduceIte]
      exact ite_eq_right (fun h ↦ hne h.2)
  · have hn0 : n = 0 := by omega
    subst hn0
    have hT0 : T.card = 0 := by simp [Finset.eq_empty_of_isEmpty T]
    simp only [lt_self_iff_false, ↓reduceDIte]
    exact ite_eq_right (by omega)

private lemma bosonString_word_eq_normalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {a aDag : A} (hccr : a * aDag - aDag * a = 1) (n : ℕ) (T : Finset (Fin n)) :
    bosonString a aDag (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
        (fun m ↦ if Fin.rev m ∈ T then 1 else 0) =
      ∑ u ∈ Finset.range (n / 2 + 1),
        ∑ v ∈ Finset.range (n - 2 * u + 1),
          (blasiakWordCoeff T u v : ℂ) • (aDag ^ (n - 2 * u - v) * a ^ v) := by
  let r : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 0 else 1
  let s : Fin n → ℕ := fun m ↦ if Fin.rev m ∈ T then 1 else 0
  by_cases hn : 0 < n
  · let sUV : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (n / 2 + 1)).sigma fun u ↦ Finset.range (n - 2 * u + 1)
    have hT_le : T.card ≤ n := le_trans (Finset.card_le_univ T) (by simp)
    have hrhs :
        (∑ u ∈ Finset.range (n / 2 + 1),
            ∑ v ∈ Finset.range (n - 2 * u + 1),
              (blasiakWordCoeff T u v : ℂ) • (aDag ^ (n - 2 * u - v) * a ^ v)) =
          ∑ p ∈ sUV, (blasiakWordCoeff T p.1 p.2 : ℂ) • (aDag ^ (n - 2 * p.1 - p.2) * a ^ p.2) :=
      Finset.sum_sigma' (Finset.range (n / 2 + 1)) (fun u ↦ Finset.range (n - 2 * u + 1))
        (fun u v ↦ (blasiakWordCoeff T u v : ℂ) • (aDag ^ (n - 2 * u - v) * a ^ v))
    rw [hrhs]
    by_cases hle : 2 * T.card ≤ n
    · have hd : 0 ≤ bosonNetShift r s n := by
        rw [bosonNetShift_word_eq T]
        omega
      rw [bosonString_eq_normalOrder_nonneg hccr hn r s hd]
      let P : (Σ _ : ℕ, ℕ) → Prop :=
        fun p ↦ p.2 ∈ Finset.Icc (s ⟨0, hn⟩) (∑ m : Fin n, s m) ∧ p.1 + p.2 = T.card
      classical
      have hfilt :
          (∑ p ∈ sUV,
              (blasiakWordCoeff T p.1 p.2 : ℂ) • (aDag ^ (n - 2 * p.1 - p.2) * a ^ p.2)) =
            ∑ p ∈ sUV.filter P,
              (blasiakWordCoeff T p.1 p.2 : ℂ) • (aDag ^ (n - 2 * p.1 - p.2) * a ^ p.2) := by
        refine (Finset.sum_filter_of_ne fun p _ hne ↦ ?_).symm
        by_contra hp
        apply hne
        rw [blasiakWordCoeff_def]
        simp only [hn, ↓reduceDIte, hle, ↓reduceIte]
        rw [ite_eq_right hp]
        simp
      rw [hfilt]
      refine Finset.sum_bij (fun v _ ↦ (⟨T.card - v, v⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_Icc] at hv
        have hv_le : v ≤ T.card := by simpa [s, sum_s_word T] using hv.2
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, sUV, P]
        refine ⟨⟨by omega, by omega⟩, Finset.mem_Icc.mpr hv, by omega⟩
      · intro v₁ _ v₂ _ h
        exact congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.2) h
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, sUV, P] at hp
        refine ⟨v, hp.2.1, ?_⟩
        have hfst : T.card - v = u := by omega
        rw [hfst]
      · intro v hv
        rw [Finset.mem_Icc] at hv
        have hv_le : v ≤ T.card := by simpa [s, sum_s_word T] using hv.2
        have hc : blasiakWordCoeff T (T.card - v) v = blasiakCoeff r s v := by
          rw [blasiakWordCoeff_def]
          simp only [hn, ↓reduceDIte, hle, ↓reduceIte]
          exact ite_eq_left ⟨Finset.mem_Icc.mpr hv, Nat.sub_add_cancel hv_le⟩
        have hexp : n - 2 * (T.card - v) - v = (bosonNetShift r s n + v).toNat := by
          rw [bosonNetShift_word_eq T]
          omega
        rw [hc, hexp]
    · have hd : bosonNetShift r s n < 0 := by
        rw [bosonNetShift_word_eq T]
        omega
      rw [bosonString_eq_normalOrder_neg hccr hn r s hd]
      let P : (Σ _ : ℕ, ℕ) → Prop :=
        fun p ↦ n - 2 * p.1 - p.2 ∈
            Finset.Icc (r ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) (∑ m : Fin n, r m) ∧
          p.1 + p.2 = T.card
      classical
      have hfilt :
          (∑ p ∈ sUV,
              (blasiakWordCoeff T p.1 p.2 : ℂ) • (aDag ^ (n - 2 * p.1 - p.2) * a ^ p.2)) =
            ∑ p ∈ sUV.filter P,
              (blasiakWordCoeff T p.1 p.2 : ℂ) • (aDag ^ (n - 2 * p.1 - p.2) * a ^ p.2) := by
        refine (Finset.sum_filter_of_ne fun p _ hne ↦ ?_).symm
        by_contra hp
        apply hne
        rw [blasiakWordCoeff_def]
        simp only [hn, ↓reduceDIte, hle, ↓reduceIte]
        rw [ite_eq_right hp]
        simp
      rw [hfilt]
      refine Finset.sum_bij
        (fun w _ ↦ (⟨n - T.card - w, 2 * T.card - n + w⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_Icc] at hw
        have hw_le : w ≤ n - T.card := by simpa [r, sum_r_word T] using hw.2
        have hexp : n - 2 * (n - T.card - w) - (2 * T.card - n + w) = w := by omega
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, sUV, P]
        refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
        rw [hexp]
        exact Finset.mem_Icc.mpr hw
      · intro w₁ _ w₂ _ h
        have h2 : 2 * T.card - n + w₁ = 2 * T.card - n + w₂ :=
          congrArg (fun x : Σ _ : ℕ, ℕ ↦ x.2) h
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, sUV, P] at hp
        refine ⟨n - 2 * p.1 - p.2, hp.2.1, ?_⟩
        have h1 : n - T.card - (n - 2 * p.1 - p.2) = p.1 := by omega
        have h2 : 2 * T.card - n + (n - 2 * p.1 - p.2) = p.2 := by omega
        cases p
        simp only at h1 h2
        rw [h1, h2]
      · intro w hw
        rw [Finset.mem_Icc] at hw
        have hw_le : w ≤ n - T.card := by simpa [r, sum_r_word T] using hw.2
        have hexp1 : n - 2 * (n - T.card - w) - (2 * T.card - n + w) = w := by omega
        have hexp2 : (-bosonNetShift r s n + w).toNat = 2 * T.card - n + w := by
          rw [bosonNetShift_word_eq T]
          omega
        have hc :
            blasiakWordCoeff T (n - T.card - w) (2 * T.card - n + w) =
              blasiakCoeff (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) w := by
          rw [blasiakWordCoeff_def]
          simp only [hn, ↓reduceDIte, hle, ↓reduceIte, hexp1]
          exact ite_eq_left ⟨Finset.mem_Icc.mpr hw, by omega⟩
        rw [hc, hexp1, hexp2]
  · have hn0 : n = 0 := by omega
    subst hn0
    have hT0 : T = ∅ := Finset.eq_empty_of_isEmpty T
    subst hT0
    simp [bosonString_def, blasiakWordCoeff_def]

/-- Total Blasiak normal-ordering coefficient for `(u, v)` in the Weyl ordering of `q^j p^k`
(`preprint_1.tex:254`). -/
noncomputable def blasiakWeylCoeff (ℏ : ℝ) (j k u v : ℕ) : ℂ :=
  ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
    ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
      (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ) *
    (((j + k).choose (u + v) : ℂ)⁻¹) *
    ∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard (u + v),
      (blasiakWordCoeff T u v : ℂ)

/-- Definitional unfolding lemma for `blasiakWeylCoeff`. -/
theorem blasiakWeylCoeff_def (ℏ : ℝ) (j k u v : ℕ) :
    blasiakWeylCoeff ℏ j k u v =
      ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
        ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
          (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff (u + v) : ℤ) : ℂ) *
        (((j + k).choose (u + v) : ℂ)⁻¹) *
        ∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard (u + v),
          (blasiakWordCoeff T u v : ℂ) := by
  rfl

/-- Normal-ordered Weyl ordering of `q^j p^k` via Blasiak's boson-string formula
(`preprint_1.tex:238-254`). -/
noncomputable def blasiakWeylNormalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) : A :=
  ∑ u ∈ Finset.range ((j + k) / 2 + 1),
    ∑ v ∈ Finset.range (j + k - 2 * u + 1),
      blasiakWeylCoeff ℏ j k u v •
        (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v)

/-- Definitional unfolding lemma for `blasiakWeylNormalOrder`. -/
theorem blasiakWeylNormalOrder_def {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) :
    blasiakWeylNormalOrder ℏ q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          blasiakWeylCoeff ℏ j k u v •
            (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  rfl

/-- Every canonical pair `[q, p] = i\hbar` (`0 < \hbar`) evaluates `weylOrderDistinct q p j k` to
`blasiakWeylNormalOrder ℏ q p j k` (`preprint_1.tex:238-254`). -/
theorem weylOrderDistinct_eq_blasiakWeylNormalOrder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) {q p : A} (hqp : q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1)
    (j k : ℕ) :
    weylOrderDistinct q p j k = blasiakWeylNormalOrder ℏ q p j k := by
  have hccr := ccr_ladder_of_qp hℏ hqp
  rw [weylOrderDistinct_eq_sum_bosonString_ladder hℏ q p j k, blasiakWeylNormalOrder_def]
  have hword :
      ∀ T : Finset (Fin (j + k)),
        bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)
            (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
            (fun m ↦ if Fin.rev m ∈ T then 1 else 0) =
          ∑ u ∈ Finset.range ((j + k) / 2 + 1),
            ∑ v ∈ Finset.range (j + k - 2 * u + 1),
              (blasiakWordCoeff T u v : ℂ) •
                (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) :=
    fun T ↦ bosonString_word_eq_normalOrder hccr (j + k) T
  simp_rw [hword]
  have hswapT :
      ∀ d : ℕ,
        (∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
            ∑ u ∈ Finset.range ((j + k) / 2 + 1),
              ∑ v ∈ Finset.range (j + k - 2 * u + 1),
                (blasiakWordCoeff T u v : ℂ) •
                  (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v)) =
          ∑ u ∈ Finset.range ((j + k) / 2 + 1),
            ∑ v ∈ Finset.range (j + k - 2 * u + 1),
              (∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
                (blasiakWordCoeff T u v : ℂ)) •
                (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_smul).symm
  simp_rw [hswapT, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hu_le : u ≤ (j + k) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hv_le : v ≤ j + k - 2 * u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have huv : u + v ≤ j + k := by omega
  rw [Finset.sum_eq_single (u + v)]
  · rw [smul_smul, blasiakWeylCoeff_def]
  · intro d _ hdne
    have hzero :
        (∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
            (blasiakWordCoeff T u v : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hcard := (Finset.mem_powersetCard.mp hT).2
      rw [blasiakWordCoeff_eq_zero_of_ne T (by omega : u + v ≠ T.card), Rat.cast_zero]
    rw [hzero, zero_smul, smul_zero]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le huv))).elim

/-- Natural-units (`ℏ = 1`) Blasiak coefficients equal `hCoeffUnit j k u v` for `2 * u + v ≤ j + k`,
proved via PBW linear independence in `WeylAlgebra ℂ Unit`. -/
theorem blasiakWeylCoeff_one_eq_hCoeffUnit (j k : ℕ) :
    ∀ u v, 2 * u + v ≤ j + k → blasiakWeylCoeff 1 j k u v = hCoeffUnit j k u v := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hbl := weylOrderDistinct_eq_blasiakWeylNormalOrder h1 (weylQ_mul_weylP_sub h1) j k
  rw [blasiakWeylNormalOrder_def, annihilationOfQP_weylQP h1, creationOfQP_weylQP h1] at hbl
  have huniq := weylOrderDistinct_normalOrder_coeff_unique h1 j k (blasiakWeylCoeff 1 j k) hbl
  intro u v huv
  simpa [hCoeff_one] using huniq u v huv

/-- **Coefficient-wise consistency of Blasiak's formula with `hCoeff`** (`preprint_1.tex:254`):
for every `ℏ : ℝ`, `j k u v : ℕ` with `2 * u + v ≤ j + k`,
`blasiakWeylCoeff ℏ j k u v = hCoeff ℏ j k u v`. -/
theorem blasiakWeylCoeff_eq_hCoeff (ℏ : ℝ) (j k : ℕ) :
    ∀ u v, 2 * u + v ≤ j + k → blasiakWeylCoeff ℏ j k u v = hCoeff ℏ j k u v := by
  intro u v huv
  have hscale :
      blasiakWeylCoeff ℏ j k u v = (Real.sqrt ℏ : ℂ) ^ (j + k) * blasiakWeylCoeff 1 j k u v := by
    rw [blasiakWeylCoeff_def, blasiakWeylCoeff_def]
    simp only [Real.sqrt_one, Complex.ofReal_one, one_pow, one_mul]
    ring
  rw [hscale, hCoeff_def, blasiakWeylCoeff_one_eq_hCoeffUnit j k u v huv]

/-- **Consistency of Blasiak's boson-string expansion with the Main Theorem
(`preprint_1.tex:238-254`)**: `blasiakWeylNormalOrder ℏ q p j k` agrees term-by-term with the
Main Theorem normal-ordered expansion for arbitrary `A`, `ℏ`, `q`, `p`. -/
theorem blasiakWeylNormalOrder_eq_mainTheorem {A : Type*} [Ring A] [Algebra ℂ A]
    (ℏ : ℝ) (q p : A) (j k : ℕ) :
    blasiakWeylNormalOrder ℏ q p j k =
      ∑ u ∈ Finset.range ((j + k) / 2 + 1),
        ∑ v ∈ Finset.range (j + k - 2 * u + 1),
          hCoeff ℏ j k u v •
            (creationOfQP ℏ q p ^ (j + k - 2 * u - v) * annihilationOfQP ℏ q p ^ v) := by
  rw [blasiakWeylNormalOrder_def]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu_le : u ≤ (j + k) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  have hv_le : v ≤ j + k - 2 * u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  rw [blasiakWeylCoeff_eq_hCoeff ℏ j k u v (by omega)]

end BlasiakConsistency

end Papers.arxiv_2602_21538

end
