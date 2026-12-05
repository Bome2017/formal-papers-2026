module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Hui Yang and Lilu Zhao, "Products of
   Two Integers Avoiding Perfect Powers", arXiv:2608.11921 (2026-08-12 source),
   https://arxiv.org/abs/2608.11921. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SquarefreeBox
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_11921.Defs

/-!
# Kernel Factorization, Box-Sieve Specialization, and Dyadic Bounds

Formalization of equations `(2.9)`–`(2.10)`, Section 3 (`lem:boxsieve`, `lem:dyadicH`,
`lem:dyadic`), and the dyadic exponent-vector counting bounds used in `lem:coordinateboundary`
of Quan-Hui Yang and Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*
(`arXiv:2608.11921`).

## Main declarations
- **Unique $d$-free kernel factorization**: `dfreeTupleProd`, `dfreeTupleProd_def`,
  `dfreeTupleCompProd`, `dfreeTupleCompProd_def`, `dfreeTupleProd_pos`,
  `dfreeTupleCompProd_pos`, `factorization_dfreeTupleProd`, `factorization_dfreeTupleCompProd`,
  `isDFree_dfreeTupleProd`, `compKernel_dfreeTupleProd`, `dfreeKernelTupleEquiv`,
  `dfreeKernelTupleEquiv_apply`, `dfreeKernelTupleEquiv_symm_apply`,
  `compKernel_eq_dfreeTupleCompProd`, `boundedPairKernelCount_eq_natCard_twoHeightRegion`,
  `boundedPairKernelCount_eq_card_twoHeightRegion`.
- **Box-sieve specialization**: `boxSieve_twoHeight`.
- **Dyadic exponent-vector counting & bounds**: `dyadicExponentFinset`,
  `mem_dyadicExponentFinset`, `mem_dyadicExponentFinset_zero_iff`, `card_dyadicVectors_sum_eq`,
  `card_dyadicVectors_sum_eq_coord_lt`, `dyadicTailSeries`, `dyadicTailSeries_def`,
  `summable_dyadicTailSeries_base`, `summable_dyadicTailSeries`, `dyadicTailSeries_pos`,
  `dyadicTailSeries_eq_tsum_ite`, `tendsto_dyadicTailSeries`, `sum_dyadicExponentFinset_le_H`,
  `sum_dyadicExponentFinset_le`.
- **Concrete witnesses**: `dfreeTupleProd_three_two_three`, `compKernel_three_eighteen`,
  `boundedPairKernelCount_three_eight`, `boundedPairKernelCount_three_sixteen`,
  `sum_dyadicExponentFinset_three_eight_zero`, `sum_dyadicExponentFinset_three_eight_one`,
  `sum_dyadicExponentFinset_three_sixteen_zero`.

## Source correspondence & errata
- Section 2 (`lines 357–369`): `\eqref{eq:factorization}`, `\eqref{eq:oppositefactorization}`
  (`dfreeTupleProd`, `dfreeTupleCompProd`, `dfreeKernelTupleEquiv`,
  `compKernel_eq_dfreeTupleCompProd`, `boundedPairKernelCount_eq_card_twoHeightRegion`).
- Section 3 (`lines 371–479`): `\label{lem:boxsieve}` (`boxSieve_twoHeight`),
  `\label{lem:dyadicH}` (`dyadicTailSeries`, `sum_dyadicExponentFinset_le_H`),
  `\label{lem:dyadic}` (`sum_dyadicExponentFinset_le`).
- Section 4 (`lines 609–624`): dyadic vector counting bounds (`card_dyadicVectors_sum_eq`,
  `card_dyadicVectors_sum_eq_coord_lt` for `\label{lem:coordinateboundary}`).
- Source discrepancies: none.
-/

@[expose] public section

namespace Papers.arxiv_2608_11921

open Filter
open scoped Topology

section KernelFactorization

/-- Forward kernel product $r(u) = \prod_{j=1}^{d-1} u_j^j$. -/
def dfreeTupleProd (d : ℕ) (u : Fin (d - 1) → ℕ) : ℕ :=
  ∏ j : Fin (d - 1), u j ^ (j.1 + 1)

theorem dfreeTupleProd_def (d : ℕ) (u : Fin (d - 1) → ℕ) :
    dfreeTupleProd d u = ∏ j : Fin (d - 1), u j ^ (j.1 + 1) := rfl

/-- Complementary kernel product $r^*(u) = \prod_{j=1}^{d-1} u_j^{d - j}$. -/
def dfreeTupleCompProd (d : ℕ) (u : Fin (d - 1) → ℕ) : ℕ :=
  ∏ j : Fin (d - 1), u j ^ (d - (j.1 + 1))

theorem dfreeTupleCompProd_def (d : ℕ) (u : Fin (d - 1) → ℕ) :
    dfreeTupleCompProd d u = ∏ j : Fin (d - 1), u j ^ (d - (j.1 + 1)) := rfl

/-- Positivity of `dfreeTupleProd d u` when every coordinate `u j` is positive. -/
theorem dfreeTupleProd_pos {d : ℕ} {u : Fin (d - 1) → ℕ} (hu : ∀ j, 0 < u j) :
    0 < dfreeTupleProd d u :=
  Finset.prod_pos fun j _ ↦ pow_pos (hu j) _

/-- Positivity of `dfreeTupleCompProd d u` when every coordinate `u j` is positive. -/
theorem dfreeTupleCompProd_pos {d : ℕ} {u : Fin (d - 1) → ℕ} (hu : ∀ j, 0 < u j) :
    0 < dfreeTupleCompProd d u :=
  Finset.prod_pos fun j _ ↦ pow_pos (hu j) _

/-- Prime factorization of `dfreeTupleProd d u` for positive coordinates `u`. -/
theorem factorization_dfreeTupleProd {d : ℕ} {u : Fin (d - 1) → ℕ} (hu : ∀ j, 0 < u j) (p : ℕ) :
    (dfreeTupleProd d u).factorization p =
      ∑ j : Fin (d - 1), (j.1 + 1) * (u j).factorization p := by
  rw [dfreeTupleProd_def, Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hu j).ne']
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Prime factorization of `dfreeTupleCompProd d u` for positive coordinates `u`. -/
theorem factorization_dfreeTupleCompProd {d : ℕ} {u : Fin (d - 1) → ℕ} (hu : ∀ j, 0 < u j)
    (p : ℕ) :
    (dfreeTupleCompProd d u).factorization p =
      ∑ j : Fin (d - 1), (d - (j.1 + 1)) * (u j).factorization p := by
  rw [dfreeTupleCompProd_def, Nat.factorization_prod_apply fun j _ ↦ pow_ne_zero _ (hu j).ne']
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma factorization_prod_prime_filter {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod_apply fun q hq ↦ (hS q hq).ne_zero,
    Finset.sum_congr rfl fun q hq ↦ by rw [(hS q hq).factorization, Finsupp.single_apply]]
  split_ifs with hp
  · rw [Finset.sum_eq_single p (fun _ _ hqp ↦ by simp [hqp]) (fun h ↦ absurd hp h)]; simp
  · exact Finset.sum_eq_zero fun q hq ↦ by simp [show q ≠ p from fun hEq ↦ hp (hEq ▸ hq)]

private lemma exists_unique_factorization_pos_of_squarefree_prod {q : ℕ} {u : Fin q → ℕ}
    (hsq : Squarefree (∏ j, u j)) {p : ℕ} (hp : p.Prime) :
    (∀ j, (u j).factorization p = 0) ∨
      ∃ j₀ : Fin q, (u j₀).factorization p = 1 ∧ ∀ j ≠ j₀, (u j).factorization p = 0 := by
  have hinfo := Nat.squarefree_prod_iff_pairwise_coprime.mp hsq
  by_cases hex : ∃ j₀ : Fin q, (u j₀).factorization p ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    have hu0 : ∀ j, u j ≠ 0 := fun j ↦ (hinfo.1 j).ne_zero
    have hle1 := (Nat.squarefree_iff_factorization_le_one (hu0 j₀)).mp (hinfo.1 j₀) p
    have hpdvd₀ := (hp.dvd_iff_one_le_factorization (hu0 j₀)).mpr (by omega)
    refine Or.inr ⟨j₀, by omega, fun j hj ↦ ?_⟩
    by_contra hnz
    exact hp.not_dvd_one ((hinfo.2 hj).gcd_eq_one ▸ Nat.dvd_gcd
      ((hp.dvd_iff_one_le_factorization (hu0 j)).mpr (Nat.pos_of_ne_zero hnz)) hpdvd₀)
  · push Not at hex; exact Or.inl hex

/-- For `2 ≤ d`, `dfreeTupleProd d u` is `d`-free when `u` is positive with squarefree product. -/
theorem isDFree_dfreeTupleProd {d : ℕ} (hd : 2 ≤ d) {u : Fin (d - 1) → ℕ}
    (hu : ∀ j, 0 < u j) (hsq : Squarefree (∏ j, u j)) : IsDFree d (dfreeTupleProd d u) := by
  refine ⟨dfreeTupleProd_pos hu, fun p hp ↦ ?_⟩
  rw [factorization_dfreeTupleProd hu p]
  rcases exists_unique_factorization_pos_of_squarefree_prod hsq hp with hall | ⟨j₀, hj₀, hrest⟩
  · simp [hall]; omega
  · rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hrest j hj])
      (fun h ↦ absurd (Finset.mem_univ j₀) h), hj₀, mul_one]
    exact Nat.lt_of_le_of_lt (Nat.succ_le_of_lt j₀.2) (by omega)

/-- `compKernel d (dfreeTupleProd d u) = dfreeTupleCompProd d u` when `u` is
positive with squarefree product. -/
theorem compKernel_dfreeTupleProd {d : ℕ} {u : Fin (d - 1) → ℕ}
    (hu : ∀ j, 0 < u j) (hsq : Squarefree (∏ j, u j)) :
    compKernel d (dfreeTupleProd d u) = dfreeTupleCompProd d u := by
  refine Nat.eq_of_factorization_eq (compKernel_ne_zero d _) (dfreeTupleCompProd_pos hu).ne'
    fun p ↦ ?_
  rw [factorization_compKernel, factorization_dfreeTupleCompProd hu p]
  by_cases hp : p.Prime
  · rcases exists_unique_factorization_pos_of_squarefree_prod hsq hp with hall | ⟨j₀, hj₀, hrest⟩
    · have hnmem : p ∉ (dfreeTupleProd d u).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_dfreeTupleProd hu p]
        simp [hall]
      rw [ite_eq_right hnmem]; simp [hall]
    · have hfac : (dfreeTupleProd d u).factorization p = j₀.1 + 1 := by
        rw [factorization_dfreeTupleProd hu p, Finset.sum_eq_single j₀
          (fun j _ hj ↦ by simp [hrest j hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h),
          hj₀, mul_one]
      have hmem : p ∈ (dfreeTupleProd d u).primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
      rw [ite_eq_left hmem, hfac, Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [hrest j hj]) (fun h ↦ absurd (Finset.mem_univ j₀) h),
        hj₀, mul_one]
  · rw [ite_eq_right (fun h ↦ hp (Nat.prime_of_mem_primeFactors h))]
    simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Canonical equivalence between `d`-free positive integers and positive `(d - 1)`-tuples with
squarefree product. -/
def dfreeKernelTupleEquiv {d : ℕ} (hd : 2 ≤ d) :
    {r : ℕ // IsDFree d r} ≃
      {u : Fin (d - 1) → ℕ // (∀ j, 0 < u j) ∧ Squarefree (∏ j, u j)} where
  toFun r :=
    ⟨fun j ↦ ∏ p ∈ r.1.primeFactors with r.1.factorization p = j.1 + 1, p,
      fun _ ↦ Finset.prod_pos fun _ hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos,
      by
        let g : ℕ → Fin (d - 1) := fun p ↦ ⟨(r.1.factorization p - 1) % (d - 1),
          Nat.mod_lt _ (by omega)⟩
        have hpart : ∏ j : Fin (d - 1),
            (∏ p ∈ r.1.primeFactors with r.1.factorization p = j.1 + 1, p) =
            ∏ p ∈ r.1.primeFactors, p := by
          refine (Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr (Finset.ext fun p ↦ ?_)
            fun _ _ ↦ rfl).trans (Finset.prod_fiberwise r.1.primeFactors g (fun p : ℕ ↦ p))
          simp only [Finset.mem_filter]; constructor
          · rintro ⟨hp, hfac⟩
            exact ⟨hp, Fin.ext (by dsimp only [g]; rw [hfac, Nat.add_sub_cancel,
              Nat.mod_eq_of_lt j.2])⟩
          · rintro ⟨hp, hEq⟩
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpos := hpp.factorization_pos_of_dvd r.2.ne_zero (Nat.dvd_of_mem_primeFactors hp)
            have hlt := r.2.factorization_lt hpp
            have hval := congrArg Fin.val hEq
            dsimp only [g] at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval
            exact ⟨hp, by omega⟩
        rw [hpart]; exact Nat.squarefree_prod_primeFactors r.1⟩
  invFun u := ⟨dfreeTupleProd d u.1, isDFree_dfreeTupleProd hd u.2.1 u.2.2⟩
  left_inv r := by
    ext
    have hu_pos : ∀ j : Fin (d - 1),
        0 < ∏ p ∈ r.1.primeFactors with r.1.factorization p = j.1 + 1, p := fun _ ↦
      Finset.prod_pos fun _ hq ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
    refine Nat.eq_of_factorization_eq (dfreeTupleProd_pos hu_pos).ne' r.2.ne_zero fun p ↦ ?_
    rw [factorization_dfreeTupleProd hu_pos]
    have hfac_j : ∀ j : Fin (d - 1),
        (∏ q ∈ r.1.primeFactors with r.1.factorization q = j.1 + 1, q).factorization p =
          if p ∈ r.1.primeFactors ∧ r.1.factorization p = j.1 + 1 then 1 else 0 := fun j ↦ by
      rw [factorization_prod_prime_filter fun _ hq ↦
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
      simp [Finset.mem_filter]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hfac_j j]]
    by_cases hp : p ∈ r.1.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      have hpos := hpp.factorization_pos_of_dvd r.2.ne_zero (Nat.dvd_of_mem_primeFactors hp)
      have hlt := r.2.factorization_lt hpp
      let j₀ : Fin (d - 1) := ⟨r.1.factorization p - 1, by omega⟩
      have hj₀ : r.1.factorization p = j₀.1 + 1 := by dsimp [j₀]; omega
      rw [Finset.sum_eq_single j₀
        (fun j _ hj ↦ by simp [hp, show r.1.factorization p ≠ j.1 + 1 from
          fun heq ↦ hj (Fin.ext (by dsimp [j₀]; omega))])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp [hp, hj₀]
    · have h0 : r.1.factorization p = 0 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp; push Not at hp; exact hp
      simp [hp, h0]
  right_inv u := by
    ext j
    have hsq := Nat.squarefree_prod_iff_pairwise_coprime.mp u.2.2
    have hpos : ∀ k, 0 < u.1 k := u.2.1
    have hmem_pf : ∀ q, q ∈ (dfreeTupleProd d u.1).primeFactors ∧
        (dfreeTupleProd d u.1).factorization q = j.1 + 1 ↔ q ∈ (u.1 j).primeFactors := by
      intro q; constructor
      · rintro ⟨hq, hfac⟩
        have hqp := Nat.prime_of_mem_primeFactors hq
        rw [factorization_dfreeTupleProd hpos] at hfac
        rcases exists_unique_factorization_pos_of_squarefree_prod u.2.2 hqp with hall |
            ⟨j₀, hj₀, hrest⟩
        · simp [hall] at hfac
        · rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hrest k hk])
            (fun h ↦ absurd (Finset.mem_univ j₀) h), hj₀, mul_one] at hfac
          have heqj : j₀ = j := Fin.ext (by omega)
          subst heqj; rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
      · intro hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hq1 : (u.1 j).factorization q = 1 := by
          have hle := (Nat.squarefree_iff_factorization_le_one (hpos j).ne').mp (hsq.1 j) q
          have hposq := hqp.factorization_pos_of_dvd (hpos j).ne' (Nat.dvd_of_mem_primeFactors hq)
          omega
        have hrest : ∀ k ≠ j, (u.1 k).factorization q = 0 := fun k hk ↦ by
          by_contra hnz
          have hpk := hqp.dvd_iff_one_le_factorization (hpos k).ne' |>.mpr (Nat.pos_of_ne_zero hnz)
          exact hqp.not_dvd_one
            ((hsq.2 hk).gcd_eq_one ▸ Nat.dvd_gcd hpk (Nat.dvd_of_mem_primeFactors hq))
        have hfac : (dfreeTupleProd d u.1).factorization q = j.1 + 1 := by
          rw [factorization_dfreeTupleProd hpos,
            Finset.sum_eq_single j (fun k _ hk ↦ by simp [hrest k hk])
              (fun h ↦ absurd (Finset.mem_univ j) h), hq1, mul_one]
        exact ⟨by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega, hfac⟩
    dsimp only
    rw [Finset.prod_congr (Finset.ext fun q ↦ by
      simpa only [Finset.mem_filter] using hmem_pf q) fun _ _ ↦ rfl]
    exact Nat.prod_primeFactors_of_squarefree (hsq.1 j)

@[simp] theorem dfreeKernelTupleEquiv_apply {d : ℕ} (hd : 2 ≤ d) (r : {r : ℕ // IsDFree d r})
    (j : Fin (d - 1)) :
    (dfreeKernelTupleEquiv hd r).1 j =
      ∏ p ∈ r.1.primeFactors with r.1.factorization p = j.1 + 1, p := rfl

@[simp] theorem dfreeKernelTupleEquiv_symm_apply {d : ℕ} (hd : 2 ≤ d)
    (u : {u : Fin (d - 1) → ℕ // (∀ j, 0 < u j) ∧ Squarefree (∏ j, u j)}) :
    ((dfreeKernelTupleEquiv hd).symm u).1 = dfreeTupleProd d u.1 := rfl

/-- Complementary kernel expressed as `dfreeTupleCompProd` under `dfreeKernelTupleEquiv`. -/
theorem compKernel_eq_dfreeTupleCompProd {d r : ℕ} (hd : 2 ≤ d) (hr : IsDFree d r) :
    compKernel d r = dfreeTupleCompProd d (dfreeKernelTupleEquiv hd ⟨r, hr⟩).1 := by
  let u := dfreeKernelTupleEquiv hd ⟨r, hr⟩
  have hsymm : dfreeTupleProd d u.1 = r :=
    congrArg Subtype.val ((dfreeKernelTupleEquiv hd).symm_apply_apply ⟨r, hr⟩)
  conv_lhs => rw [← hsymm]
  exact compKernel_dfreeTupleProd u.2.1 u.2.2

private lemma mem_twoHeightRegion_iff {d : ℕ} {X : ℝ} {x : EuclideanSpace ℝ (Fin (d - 1))} :
    x ∈ twoHeightRegion d X ↔
      (∀ j, 1 ≤ x j) ∧ (∏ j : Fin (d - 1), x j ^ (j.1 + 1) ≤ X) ∧
        (∏ j : Fin (d - 1), x j ^ (d - (j.1 + 1)) ≤ X) := Iff.rfl
private lemma boundedPairKernelCount_eq_filter_card {d : ℕ} (X : ℝ) :
    boundedPairKernelCount d X =
      by classical exact
        ((Finset.Icc 1 ⌊X⌋₊).filter fun r ↦ IsDFree d r ∧ (compKernel d r : ℝ) ≤ X).card := rfl
private lemma dfreeTupleProd_cast_eq_prod {d : ℕ} (u : Fin (d - 1) → ℕ) :
    (dfreeTupleProd d u : ℝ) = ∏ j : Fin (d - 1), (u j : ℝ) ^ (j.1 + 1) := by
  rw [dfreeTupleProd_def, Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl
private lemma dfreeTupleCompProd_cast_eq_prod {d : ℕ} (u : Fin (d - 1) → ℕ) :
    (dfreeTupleCompProd d u : ℝ) = ∏ j : Fin (d - 1), (u j : ℝ) ^ (d - (j.1 + 1)) := by
  rw [dfreeTupleCompProd_def, Nat.cast_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by push_cast; rfl

private lemma mem_twoHeightRegion_toLp_iff {d : ℕ} {X : ℝ} {u : Fin (d - 1) → ℕ} :
    WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j) ↔
      ((∀ j, 0 < u j) ∧ Squarefree (∏ j, u j)) ∧
        (dfreeTupleProd d u : ℝ) ≤ X ∧ (dfreeTupleCompProd d u : ℝ) ≤ X := by
  rw [mem_twoHeightRegion_iff]; dsimp only [WithLp.ofLp_toLp]
  simp only [Nat.one_le_cast, dfreeTupleProd_cast_eq_prod, dfreeTupleCompProd_cast_eq_prod]
  tauto

private noncomputable def boundedPairKernelTwoHeightEquiv {d : ℕ} (hd : 3 ≤ d) {X : ℝ}
    (hX : 0 ≤ X) :
    {r : ℕ // r ∈ (Finset.Icc 1 ⌊X⌋₊).filter fun r ↦ IsDFree d r ∧ (compKernel d r : ℝ) ≤ X} ≃
      {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j)} :=
  let hd2 : 2 ≤ d := by omega
  let e := dfreeKernelTupleEquiv hd2
  { toFun := fun r ↦
      have hr := Finset.mem_filter.mp r.2; let u := e ⟨r.1, hr.2.1⟩
      ⟨u.1, mem_twoHeightRegion_toLp_iff.mpr ⟨u.2, by
        have hsymm : dfreeTupleProd d u.1 = r.1 :=
          congrArg Subtype.val (e.symm_apply_apply ⟨r.1, hr.2.1⟩)
        rw [hsymm]
        exact (Nat.le_floor_iff hX).mp (Finset.mem_Icc.mp hr.1).2, by
        rw [← compKernel_eq_dfreeTupleCompProd hd2 hr.2.1]; exact hr.2.2⟩⟩
    invFun := fun u ↦
      have hu := mem_twoHeightRegion_toLp_iff.mp u.2; let r := e.symm ⟨u.1, hu.1⟩
      ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r.2.pos, (Nat.le_floor_iff hX).mpr <| by
        rw [show r.1 = dfreeTupleProd d u.1 from dfreeKernelTupleEquiv_symm_apply hd2 ⟨u.1, hu.1⟩]
        exact hu.2.1⟩, r.2, by
        rw [show r.1 = dfreeTupleProd d u.1 from dfreeKernelTupleEquiv_symm_apply hd2 ⟨u.1, hu.1⟩,
          compKernel_dfreeTupleProd hu.1.1 hu.1.2]; exact hu.2.2⟩⟩
    left_inv := fun r ↦ Subtype.ext <| by
      dsimp only
      exact congrArg Subtype.val (e.symm_apply_apply ⟨r.1, (Finset.mem_filter.mp r.2).2.1⟩)
    right_inv := fun u ↦ Subtype.ext <| by
      dsimp only; exact congrArg Subtype.val
        (e.apply_symm_apply ⟨u.1, (mem_twoHeightRegion_toLp_iff.mp u.2).1⟩) }

/-- `Nat.card` form of `boundedPairKernelCount` in terms of `twoHeightRegion d X`. -/
theorem boundedPairKernelCount_eq_natCard_twoHeightRegion {d : ℕ} (hd : 3 ≤ d) {X : ℝ}
    (hX : 0 ≤ X) :
    boundedPairKernelCount d X =
      Nat.card {u : Fin (d - 1) → ℕ //
        WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j)} := by
  classical
  rw [boundedPairKernelCount_eq_filter_card, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (boundedPairKernelTwoHeightEquiv hd hX)

/-- Filtered-box `Finset.card` form of `boundedPairKernelCount` in terms of `twoHeightRegion`. -/
theorem boundedPairKernelCount_eq_card_twoHeightRegion {d : ℕ} (hd : 3 ≤ d) {X : ℝ} (hX : 0 ≤ X)
    [DecidablePred fun u : Fin (d - 1) → ℕ ↦
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j)] :
    boundedPairKernelCount d X =
      ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
        fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧
          Squarefree (∏ j, u j)).card := by
  rw [boundedPairKernelCount_eq_natCard_twoHeightRegion hd hX]
  let S := (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 1 ⌊X⌋₊).filter
    fun u ↦ WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j)
  let e : {u : Fin (d - 1) → ℕ //
      WithLp.toLp 2 (fun j ↦ (u j : ℝ)) ∈ twoHeightRegion d X ∧ Squarefree (∏ j, u j)} ≃
      {u : Fin (d - 1) → ℕ // u ∈ S} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j₀ ↦ by
        have hu := mem_twoHeightRegion_toLp_iff.mp u.2
        have hle_pow := Nat.le_self_pow (Nat.succ_ne_zero j₀.1) (u.1 j₀)
        have hle_prod : u.1 j₀ ^ (j₀.1 + 1) ≤ dfreeTupleProd d u.1 := by
          rw [dfreeTupleProd_def]
          exact Finset.single_le_prod (f := fun j : Fin (d - 1) ↦ u.1 j ^ (j.1 + 1))
            (fun j _ ↦ one_le_pow₀ (Nat.succ_le_of_lt (hu.1.1 j))) (Finset.mem_univ j₀)
        exact Finset.mem_Icc.mpr ⟨hu.1.1 j₀, (Nat.le_floor_iff hX).mpr
          ((Nat.cast_le.mpr (hle_pow.trans hle_prod)).trans hu.2.1)⟩, u.2⟩⟩
      invFun := fun u ↦ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end KernelFactorization

section BoxSieve

/-- Specialization of the uniform squarefree box sieve at `q = d - 1` for `3 ≤ d` and `1 < lam`. -/
theorem boxSieve_twoHeight {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} (hlam : 1 < lam) :
    ∀ ε > 0, ∃ M > 0, ∀ A : Fin (d - 1) → ℝ, (∀ i, M ≤ A i) →
      |(Nat.squarefreeTupleBoxCount (d - 1) A lam : ℝ) -
        EulerProduct.squarefreeBoxDelta (d - 1) *
          ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ)| ≤
        ε * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ) :=
  Nat.tendsto_squarefreeTupleBoxCount_div (by omega) hlam

end BoxSieve

section DyadicCounting

/-- Finset of dyadic exponent vectors `a : Fin (d - 1) → ℕ` satisfying the two height
constraints with base-2 logarithm `logb 2 X` and sum slack `H` below `⌊2 * logb 2 X / d⌋₊`. -/
noncomputable def dyadicExponentFinset (d : ℕ) (X : ℝ) (H : ℕ) :
    Finset (Fin (d - 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 ⌊Real.logb 2 X⌋₊).filter
    fun a ↦
      (∑ j : Fin (d - 1), ((j.1 + 1 : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) ∧
        (∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) ∧
        (∑ j : Fin (d - 1), a j) + H ≤ ⌊2 * Real.logb 2 X / d⌋₊

/-- Membership characterization of `dyadicExponentFinset`. -/
@[simp, grind =] theorem mem_dyadicExponentFinset {d : ℕ} {X : ℝ} {H : ℕ}
    {a : Fin (d - 1) → ℕ} :
    a ∈ dyadicExponentFinset d X H ↔
      (∀ j : Fin (d - 1), a j ≤ ⌊Real.logb 2 X⌋₊) ∧
        (∑ j : Fin (d - 1), ((j.1 + 1 : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) ∧
        (∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) ∧
        (∑ j : Fin (d - 1), a j) + H ≤ ⌊2 * Real.logb 2 X / d⌋₊ := by
  classical
  rw [dyadicExponentFinset, Finset.mem_filter, Fintype.mem_piFinset]
  simp [Finset.mem_Icc]

/-- For `2 ≤ d` and `1 ≤ X`, `dyadicExponentFinset d X 0` simplifies to the two height
inequalities. -/
theorem mem_dyadicExponentFinset_zero_iff {d : ℕ} (hd : 2 ≤ d) {X : ℝ} (hX : 1 ≤ X)
    {a : Fin (d - 1) → ℕ} :
    a ∈ dyadicExponentFinset d X 0 ↔
      (∑ j : Fin (d - 1), ((j.1 + 1 : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) ∧
        (∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ) ≤ Real.logb 2 X) := by
  rw [mem_dyadicExponentFinset]
  refine ⟨fun ⟨_, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hlog : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  refine ⟨fun j ↦ (Nat.le_floor_iff hlog).mpr ?_, h1, h2, ?_⟩
  · have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (d - 1))))
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg (α := ℝ) (k.1 + 1)) (Nat.cast_nonneg (α := ℝ) (a k)))
      (Finset.mem_univ j)
    have hge1 : (a j : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) * (a j : ℝ) := by
      have : (1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos j.1)
      nlinarith [Nat.cast_nonneg (α := ℝ) (a j)]
    exact hge1.trans (hsingle.trans h1)
  · have hsum_add : (d : ℝ) * ((∑ j : Fin (d - 1), a j : ℕ) : ℝ) ≤ 2 * Real.logb 2 X := by
      rw [Nat.cast_sum, Finset.mul_sum]
      calc ∑ j : Fin (d - 1), (d : ℝ) * (a j : ℝ)
          = ∑ j : Fin (d - 1), (((j.1 + 1 : ℕ) : ℝ) * (a j : ℝ) +
              ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ)) := Finset.sum_congr rfl fun j _ ↦ by
            have hc : ((j.1 + 1 : ℕ) : ℝ) + ((d - (j.1 + 1) : ℕ) : ℝ) = (d : ℝ) := by
              exact_mod_cast Nat.add_sub_of_le (by omega : j.1 + 1 ≤ d)
            rw [← add_mul, hc]
        _ ≤ Real.logb 2 X + Real.logb 2 X := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
        _ = 2 * Real.logb 2 X := by ring
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    rw [add_zero, Nat.le_floor_iff (by positivity)]
    exact (le_div_iff₀ hd_pos).mpr (by rw [mul_comm]; exact hsum_add)

private lemma eq_of_sum_eq_of_weighted_sum_eq {q : ℕ} {i₀ i₁ : Fin q} (hi : i₀ < i₁)
    {a b : Fin q → ℕ}
    (hs : ∑ j, a j = ∑ j, b j)
    (hw : ∑ j, (j.1 + 1) * a j = ∑ j, (j.1 + 1) * b j)
    (hrem : ∀ j, j ≠ i₀ → j ≠ i₁ → a j = b j) : a = b := by
  have hne : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₁⟩
  have split_sum : ∀ f : Fin q → ℕ,
      ∑ j, f j = f i₀ + f i₁ + ∑ j ∈ (Finset.univ.erase i₀).erase i₁, f j := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) f hne, add_assoc]
  have htail_s : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, a j =
      ∑ j ∈ (Finset.univ.erase i₀).erase i₁, b j := Finset.sum_congr rfl fun j hj ↦
    hrem j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1
  have htail_w : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, (j.1 + 1) * a j =
      ∑ j ∈ (Finset.univ.erase i₀).erase i₁, (j.1 + 1) * b j := Finset.sum_congr rfl fun j hj ↦
    by rw [hrem j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1]
  rw [split_sum a, split_sum b, htail_s] at hs
  rw [split_sum (fun j ↦ (j.1 + 1) * a j), split_sum (fun j ↦ (j.1 + 1) * b j), htail_w] at hw
  have hs2 : a i₀ + a i₁ = b i₀ + b i₁ := by omega
  have hw2 : (i₀.1 + 1) * a i₀ + (i₁.1 + 1) * a i₁ =
      (i₀.1 + 1) * b i₀ + (i₁.1 + 1) * b i₁ := by omega
  have ha1 : a i₁ = b i₁ := by
    have hZ : ((i₁.1 : ℤ) - i₀.1) * ((a i₁ : ℤ) - b i₁) = 0 := by
      have hsZ : (a i₀ : ℤ) + a i₁ = b i₀ + b i₁ := by exact_mod_cast hs2
      have hwZ : ((i₀.1 : ℤ) + 1) * a i₀ + ((i₁.1 : ℤ) + 1) * a i₁ =
          ((i₀.1 : ℤ) + 1) * b i₀ + ((i₁.1 : ℤ) + 1) * b i₁ := by exact_mod_cast hw2
      nlinarith
    rcases mul_eq_zero.mp hZ with h0 | h1
    · exact absurd h0 (by have : i₀.1 < i₁.1 := hi; omega)
    · omega
  have ha0 : a i₀ = b i₀ := by omega
  ext j
  by_cases hj0 : j = i₀
  · subst hj0; exact ha0
  · by_cases hj1 : j = i₁
    · subst hj1; exact ha1
    · exact hrem j hj0 hj1

/-- For `3 ≤ d` and fixed `s, W : ℕ`, at most `(s + 1) ^ (d - 3)` vectors in `[0, s] ^ (d - 1)`
have `∑ a_j = s` and `∑ (j + 1) a_j = W`. -/
theorem card_dyadicVectors_sum_eq {d : ℕ} (hd : 3 ≤ d) (s W : ℕ) :
    ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 s).filter
      fun a ↦ ∑ j : Fin (d - 1), a j = s ∧ ∑ j : Fin (d - 1), (j.1 + 1) * a j = W).card ≤
      (s + 1) ^ (d - 3) := by
  let i₀ : Fin (d - 1) := ⟨0, by omega⟩; let i₁ : Fin (d - 1) := ⟨1, by omega⟩
  let R : Finset (Fin (d - 1)) := (Finset.univ.erase i₀).erase i₁
  have hi : i₀ < i₁ := Nat.zero_lt_one
  have hR_card : R.card = d - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
  rw [← show (Fintype.piFinset fun _ : ↥R ↦ Finset.Icc 0 s).card = (s + 1) ^ (d - 3) by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hR_card]
    simp]
  refine Finset.card_le_card_of_injOn (fun a j ↦ a j.1) (fun a ha ↦ Fintype.mem_piFinset.mpr fun j ↦
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 j.1) fun a ha b hb hEq ↦ ?_
  have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
  refine eq_of_sum_eq_of_weighted_sum_eq hi (ha'.1.trans hb'.1.symm)
    (ha'.2.trans hb'.2.symm) fun j hj0 hj1 ↦ congrFun hEq ⟨j, Finset.mem_erase.mpr
      ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩⟩

/-- For `4 ≤ d` and fixed `s, W, B : ℕ`, at most `(d - 1) * B * (s + 1) ^ (d - 4)` vectors in
`[0, s] ^ (d - 1)` satisfy `∑ a_j = s`, `∑ (j + 1) a_j = W`, and `∃ j₀, a j₀ < B`. -/
theorem card_dyadicVectors_sum_eq_coord_lt {d : ℕ} (hd : 4 ≤ d) (s W B : ℕ) :
    ((Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 s).filter
      fun a ↦ ∑ j : Fin (d - 1), a j = s ∧ ∑ j : Fin (d - 1), (j.1 + 1) * a j = W ∧
        ∃ j₀ : Fin (d - 1), a j₀ < B).card ≤
      (d - 1) * B * (s + 1) ^ (d - 4) := by
  let Box := Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 s
  let S_coord : Fin (d - 1) → Finset (Fin (d - 1) → ℕ) := fun j₀ ↦ Box.filter fun a ↦
    ∑ j : Fin (d - 1), a j = s ∧ ∑ j : Fin (d - 1), (j.1 + 1) * a j = W ∧ a j₀ < B
  have hsub : Box.filter (fun a ↦ ∑ j, a j = s ∧ ∑ j, (j.1 + 1) * a j = W ∧ ∃ j₀, a j₀ < B) ⊆
      Finset.univ.biUnion S_coord := fun a ha ↦ by
    rcases Finset.mem_filter.mp ha with ⟨ha_box, hs, hw, j₀, hj₀⟩
    exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀,
      Finset.mem_filter.mpr ⟨ha_box, hs, hw, hj₀⟩⟩
  have hcoord_le : ∀ j₀ : Fin (d - 1), (S_coord j₀).card ≤ B * (s + 1) ^ (d - 4) := fun j₀ ↦ by
    let p0 : Fin (d - 1) := ⟨0, by omega⟩; let p1 : Fin (d - 1) := ⟨1, by omega⟩
    let p2 : Fin (d - 1) := ⟨2, by omega⟩
    let i₀ : Fin (d - 1) := if j₀ = p0 then p1 else p0
    let i₁ : Fin (d - 1) := if j₀ = p0 ∨ j₀ = p1 then p2 else p1
    have hi : i₀ < i₁ := by
      dsimp only [i₀, i₁, p0, p1, p2]; split_ifs with h1 h2 <;> simp_all [Fin.lt_def]
    have hj₀_ne₀ : j₀ ≠ i₀ := by
      dsimp only [i₀, p0, p1]; split_ifs with h
      · subst h; exact Fin.ne_of_val_ne (by simp)
      · exact h
    have hj₀_ne₁ : j₀ ≠ i₁ := by
      dsimp only [i₁, p0, p1, p2]; split_ifs with h
      · rcases h with rfl | rfl <;> exact Fin.ne_of_val_ne (by simp)
      · push Not at h; exact h.2
    let R : Finset (Fin (d - 1)) := (Finset.univ.erase i₀).erase i₁
    let R' : Finset (Fin (d - 1)) := R.erase j₀
    have hR'_card : R'.card = d - 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj₀_ne₁,
        Finset.mem_erase.mpr ⟨hj₀_ne₀, Finset.mem_univ j₀⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi.ne', Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]; omega
    rw [← show ((Finset.range B) ×ˢ (Fintype.piFinset fun _ : ↥R' ↦ Finset.Icc 0 s)).card =
        B * (s + 1) ^ (d - 4) by
      rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hR'_card]; simp]
    refine Finset.card_le_card_of_injOn (fun a ↦ (a j₀, fun j ↦ a j.1))
      (fun a ha ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.2.2,
        Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 j.1⟩)
      fun a ha b hb hEq ↦ ?_
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    refine eq_of_sum_eq_of_weighted_sum_eq hi (ha'.1.trans hb'.1.symm)
      (ha'.2.1.trans hb'.2.1.symm) fun j hj0 hj1 ↦ ?_
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact congrArg Prod.fst hEq
    · exact congrFun (congrArg Prod.snd hEq) ⟨j, Finset.mem_erase.mpr ⟨hjj₀,
        Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩⟩⟩
  calc _ ≤ (Finset.univ.biUnion S_coord).card := Finset.card_le_card hsub
    _ ≤ ∑ j₀ : Fin (d - 1), (S_coord j₀).card := Finset.card_biUnion_le
    _ ≤ ∑ _j₀ : Fin (d - 1), B * (s + 1) ^ (d - 4) := Finset.sum_le_sum fun j₀ _ ↦ hcoord_le j₀
    _ = (d - 1) * B * (s + 1) ^ (d - 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- Tail series $\sum_{h \ge H} 2^{-h}(h + 1) = \sum_{k = 0}^\infty 2^{-(H + k)} (H + k + 1)$. -/
noncomputable def dyadicTailSeries (H : ℕ) : ℝ :=
  ∑' h : ℕ, (2 : ℝ) ^ (-(((H + h : ℕ) : ℤ))) * ((H + h : ℝ) + 1)

theorem dyadicTailSeries_def (H : ℕ) :
    dyadicTailSeries H = ∑' h : ℕ, (2 : ℝ) ^ (-(((H + h : ℕ) : ℤ))) * ((H + h : ℝ) + 1) := rfl

private lemma dyadicTailTerm_nonneg (k : ℕ) :
    0 ≤ (2 : ℝ) ^ (-(k : ℤ)) * ((k : ℝ) + 1) := by positivity

private lemma nat_cast_add_one_le_two_mul_rpow (k : ℕ) :
    (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos k)
      calc (((k + 1 + 1 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) + 1 + 1 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by linarith
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (k + 1)) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (3 / 2 : ℝ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- Summability of the unshifted dyadic tail series $\sum_{h=0}^\infty 2^{-h}(h+1)$. -/
theorem summable_dyadicTailSeries_base :
    Summable (fun h : ℕ ↦ (2 : ℝ) ^ (-(h : ℤ)) * ((h : ℝ) + 1)) := by
  refine ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (3 / 4 : ℝ) < 1)).mul_left 2).of_nonneg_of_le dyadicTailTerm_nonneg fun h ↦ ?_
  have hzpow : (2 : ℝ) ^ (-(h : ℤ)) = (1 / 2 : ℝ) ^ h := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
  calc (2 : ℝ) ^ (-(h : ℤ)) * ((h : ℝ) + 1)
      ≤ (1 / 2 : ℝ) ^ h * (2 * (3 / 2 : ℝ) ^ h) := by
        rw [hzpow]
        exact mul_le_mul_of_nonneg_left (nat_cast_add_one_le_two_mul_rpow h) (by positivity)
    _ = 2 * (3 / 4 : ℝ) ^ h := by rw [mul_left_comm, ← mul_pow]; norm_num

/-- Summability of the shifted dyadic tail series defining `dyadicTailSeries H`. -/
theorem summable_dyadicTailSeries (H : ℕ) :
    Summable (fun h : ℕ ↦ (2 : ℝ) ^ (-(((H + h : ℕ) : ℤ))) * ((H + h : ℝ) + 1)) :=
  ((summable_nat_add_iff H).mpr summable_dyadicTailSeries_base).congr fun h ↦ by
    simp only [Nat.cast_add, add_comm h H]

/-- Strict positivity of `dyadicTailSeries H`. -/
theorem dyadicTailSeries_pos (H : ℕ) : 0 < dyadicTailSeries H := by
  rw [dyadicTailSeries_def]
  exact lt_of_lt_of_le (by positivity)
    ((summable_dyadicTailSeries H).le_tsum 0 fun _ _ ↦ by positivity)

/-- Indicator-sum equivalence for `dyadicTailSeries H`. -/
theorem dyadicTailSeries_eq_tsum_ite (H : ℕ) :
    dyadicTailSeries H =
      ∑' h : ℕ, if H ≤ h then (2 : ℝ) ^ (-(h : ℤ)) * ((h : ℝ) + 1) else 0 := by
  let f : ℕ → ℝ := fun h ↦ (2 : ℝ) ^ (-(h : ℤ)) * ((h : ℝ) + 1)
  let g : ℕ → ℝ := fun h ↦ if H ≤ h then f h else 0
  let g₀ : ℕ → ℝ := fun h ↦ if h ∈ Finset.range H then f h else 0
  have hg_summ : Summable g :=
    summable_dyadicTailSeries_base.of_nonneg_of_le (fun h ↦ by dsimp [g]; split_ifs <;> positivity)
      fun h ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact dyadicTailTerm_nonneg h]
  have hg₀_summ : Summable g₀ :=
    summable_of_ne_finset_zero (s := Finset.range H) fun h hh ↦ ite_eq_right hh
  have hsplit : ∑' h : ℕ, g h + ∑' h : ℕ, g₀ h = ∑' h : ℕ, f h := by
    rw [← hg_summ.tsum_add hg₀_summ]; refine tsum_congr fun h ↦ ?_
    by_cases hh : H ≤ h
    · have : h ∉ Finset.range H := by rw [Finset.mem_range]; omega
      simp [g, g₀, hh]
    · have : h ∈ Finset.range H := by rw [Finset.mem_range]; omega
      simp [g, g₀, hh]
  have hg₀_eq : ∑' h : ℕ, g₀ h = ∑ h ∈ Finset.range H, f h :=
    (tsum_eq_sum (s := Finset.range H) fun h hh ↦ ite_eq_right hh).trans
      (Finset.sum_congr rfl fun h hh ↦ ite_eq_left hh)
  have hnat := summable_dyadicTailSeries_base.sum_add_tsum_nat_add H
  have hshift_eq : dyadicTailSeries H = ∑' h : ℕ, f (h + H) := by
    rw [dyadicTailSeries_def]; exact tsum_congr fun h ↦ by simp only [f, Nat.cast_add]; ring_nf
  rw [hshift_eq]; change ∑' h : ℕ, f (h + H) = ∑' h : ℕ, g h; linarith

/-- `dyadicTailSeries H` tends to `0` as `H → ∞`. -/
theorem tendsto_dyadicTailSeries : Tendsto dyadicTailSeries atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun h ↦ (2 : ℝ) ^ (-(h : ℤ)) * ((h : ℝ) + 1)
  have heq : dyadicTailSeries = fun H : ℕ ↦ ∑' h : ℕ, f (h + H) := funext fun H ↦ by
    rw [dyadicTailSeries_def]; exact tsum_congr fun h ↦ by simp only [f, Nat.cast_add]; ring_nf
  rw [heq]; exact tendsto_sum_nat_add f

private lemma card_dyadicWInterval_le {d : ℕ} (hd : 1 ≤ d) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    {s : ℕ} (hs : s ≤ ⌊2 * L₀ / d⌋₊) :
    (Finset.Icc ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ⌊L₀⌋₊).card ≤ d * (⌊2 * L₀ / d⌋₊ - s + 1) := by
  let M : ℕ := ⌊2 * L₀ / d⌋₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Nat.card_Icc]
  have hM_lt : 2 * L₀ / d < (M : ℝ) + 1 := Nat.lt_floor_add_one (2 * L₀ / d)
  have h2L₀_lt : 2 * L₀ < (d : ℝ) * ((M : ℝ) + 1) := by
    simpa [mul_comm] using (div_lt_iff₀ hd_pos).mp hM_lt
  have hk_lt : ((⌊L₀⌋₊ + 1 - ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ : ℕ) : ℝ) <
      ((d * (M - s + 1) + 1 : ℕ) : ℝ) := by
    by_cases hle : ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ≤ ⌊L₀⌋₊ + 1
    · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      have hfl : (⌊L₀⌋₊ : ℝ) ≤ L₀ := Nat.floor_le hL₀
      have hcl : (d : ℝ) * (s : ℝ) - L₀ ≤ (⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ : ℝ) := Nat.le_ceil _
      have hMs : ((M - s + 1 : ℕ) : ℝ) = (M : ℝ) + 1 - (s : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one]; ring
      rw [Nat.cast_add, Nat.cast_mul, hMs, Nat.cast_one]; linarith
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; positivity
  exact Nat.le_of_lt_succ (by exact_mod_cast hk_lt)

private lemma dyadic_M_pow_le {d : ℕ} (hd : 3 ≤ d) {X : ℝ} (hX : 1 ≤ X) :
    let M : ℕ := ⌊2 * Real.logb 2 X / d⌋₊
    (2 : ℝ) ^ M ≤ X ^ ((2 : ℝ) / d) ∧
      ((M : ℝ) + 1) ^ (d - 3) ≤ (2 / Real.log 2 + 1) ^ (d - 3) * (1 + Real.log X) ^ (d - 3) := by
  intro M
  have hL₀_nn : 0 ≤ Real.logb 2 X := Real.logb_nonneg (by norm_num) hX
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hM_le : (M : ℝ) ≤ 2 * Real.logb 2 X / d := Nat.floor_le (by positivity)
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ M = (2 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast 2 M).symm
      _ ≤ (2 : ℝ) ^ (2 * Real.logb 2 X / d) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
      _ = ((2 : ℝ) ^ Real.logb 2 X) ^ ((2 : ℝ) / d) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      _ = X ^ ((2 : ℝ) / d) := by rw [Real.rpow_logb (by norm_num) (by norm_num) hX_pos]
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
    have hM_le' : (M : ℝ) ≤ (2 / (d * Real.log 2)) * Real.log X := by
      have heq : 2 * Real.logb 2 X / d = (2 / (d * Real.log 2)) * Real.log X := by
        simp [Real.logb]; ring
      linarith
    have hcoef : 2 / (d * Real.log 2) ≤ 2 / Real.log 2 + 1 := by
      have h1 : 2 / (d * Real.log 2) ≤ 2 / Real.log 2 :=
        div_le_div_of_nonneg_left (by norm_num) hlog2
          (le_mul_of_one_le_left hlog2.le (by exact_mod_cast (by omega : 1 ≤ d)))
      linarith
    have hM1 : (M : ℝ) + 1 ≤ (2 / Real.log 2 + 1) * (1 + Real.log X) := by
      have h1 : (2 / (d * Real.log 2)) * Real.log X ≤ (2 / Real.log 2 + 1) * Real.log X :=
        mul_le_mul_of_nonneg_right hcoef hlogX
      have h2 : 0 ≤ 2 / Real.log 2 := by positivity
      linarith
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hM1 _

private lemma sum_dyadicExponentFinset_le_H_of_one_le {d : ℕ} (hd : 3 ≤ d) {X : ℝ}
    (hX : 1 ≤ X) (H : ℕ) :
    (∑ a ∈ dyadicExponentFinset d X H, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
      ((d : ℝ) * (2 / Real.log 2 + 1) ^ (d - 3)) *
        X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) * dyadicTailSeries H := by
  let L₀ : ℝ := Real.logb 2 X; let M : ℕ := ⌊2 * L₀ / d⌋₊
  have hL₀_nn : 0 ≤ L₀ := Real.logb_nonneg (by norm_num) hX
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  by_cases hHM : M < H
  · have hemp : dyadicExponentFinset d X H = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        have h := (mem_dyadicExponentFinset.mp ha).2.2.2
        change (∑ j : Fin (d - 1), a j) + H ≤ M at h; omega
    rw [hemp, Finset.sum_empty]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log X := Real.log_nonneg hX
    have := (dyadicTailSeries_pos H).le
    have : 0 < X := lt_of_lt_of_le zero_lt_one hX
    positivity
  · have hH_le_M : H ≤ M := Nat.le_of_not_lt hHM
    let S_all := dyadicExponentFinset d X H; let I_s := Finset.Icc 0 (M - H)
    let I_W : ℕ → Finset ℕ := fun s ↦ Finset.Icc ⌈(d : ℝ) * (s : ℝ) - L₀⌉₊ ⌊L₀⌋₊
    let B : ℕ → ℕ → Finset (Fin (d - 1) → ℕ) := fun s W ↦
      (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.Icc 0 s).filter
        fun a ↦ ∑ j : Fin (d - 1), a j = s ∧ ∑ j : Fin (d - 1), (j.1 + 1) * a j = W
    have hcover : S_all ⊆ I_s.biUnion fun s ↦ (I_W s).biUnion fun W ↦ B s W := fun a ha ↦ by
      obtain ⟨_, h1, h2, h3⟩ := mem_dyadicExponentFinset.mp ha
      let s := ∑ j : Fin (d - 1), a j; let W := ∑ j : Fin (d - 1), (j.1 + 1) * a j
      have hW_lo : (d : ℝ) * (s : ℝ) - L₀ ≤ (W : ℝ) := by
        have hsum_d : (d : ℝ) * (s : ℝ) - (W : ℝ) =
            ∑ j : Fin (d - 1), ((d - (j.1 + 1) : ℕ) : ℝ) * (a j : ℝ) := by
          simp only [s, W, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.mul_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hc : ((d - (j.1 + 1) : ℕ) : ℝ) = (d : ℝ) - ((j.1 : ℝ) + 1) := by
            have := Nat.cast_sub (R := ℝ) (by omega : j.1 + 1 ≤ d); push_cast at this; exact this
          rw [hc]; ring
        linarith
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
        change s + H ≤ M at h3; omega⟩, Finset.mem_biUnion.mpr ⟨W, Finset.mem_Icc.mpr
        ⟨Nat.ceil_le.mpr hW_lo, (Nat.le_floor_iff hL₀_nn).mpr (by simpa [W] using h1)⟩,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)⟩, rfl, rfl⟩⟩⟩
    have hdisj_s : (I_s : Set ℕ).PairwiseDisjoint fun s ↦ (I_W s).biUnion fun W ↦ B s W := by
      intro s₁ _ s₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
      rcases Finset.mem_biUnion.mp ha₁ with ⟨_, _, hb₁⟩
      rcases Finset.mem_biUnion.mp ha₂ with ⟨_, _, hb₂⟩
      exact hne ((Finset.mem_filter.mp hb₁).2.1.symm.trans (Finset.mem_filter.mp hb₂).2.1)
    have hdisj_W : ∀ s : ℕ, (I_W s : Set ℕ).PairwiseDisjoint (B s) := fun s W₁ _ W₂ _ hne ↦ by
      simp only [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.2.symm.trans (Finset.mem_filter.mp ha₂).2.2)
    have hsum_le1 : (∑ a ∈ S_all, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
        ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s := by
      calc (∑ a ∈ S_all, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j))
          ≤ ∑ a ∈ I_s.biUnion (fun s ↦ (I_W s).biUnion fun W ↦ B s W),
              (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity
        _ = ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ a ∈ B s W, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j) := by
            rw [Finset.sum_biUnion hdisj_s]
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_biUnion (hdisj_W s)
        _ = ∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun W _ ↦
              Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2.1]
    have hsum_le2 : (∑ s ∈ I_s, ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s) ≤
        ∑ s ∈ I_s, (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s * ((M : ℝ) + 1) ^ (d - 3) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_le : s ≤ M := le_trans (Finset.mem_Icc.mp hs).2 (Nat.sub_le M H)
      have hinner : ∑ W ∈ I_W s, ∑ _a ∈ B s W, (2 : ℝ) ^ s ≤
          ∑ _W ∈ I_W s, ((s + 1 : ℝ) ^ (d - 3) * (2 : ℝ) ^ s) := by
        refine Finset.sum_le_sum fun W _ ↦ ?_; rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_dyadicVectors_sum_eq hd s W) (by positivity)
      refine hinner.trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_nat : (I_W s).card ≤ d * (M - s + 1) :=
        card_dyadicWInterval_le (by omega) hL₀_nn hs_le
      have hcard_R : ((I_W s).card : ℝ) ≤ (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) := by
        exact_mod_cast hcard_nat
      have hpow_R : ((s + 1 : ℝ) ^ (d - 3)) ≤ ((M : ℝ) + 1) ^ (d - 3) :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hs_le) _
      calc ((I_W s).card : ℝ) * ((s + 1 : ℝ) ^ (d - 3) * (2 : ℝ) ^ s)
          ≤ ((d : ℝ) * ((M - s : ℕ) + 1 : ℝ)) * (((M : ℝ) + 1) ^ (d - 3) * (2 : ℝ) ^ s) :=
            mul_le_mul hcard_R (mul_le_mul_of_nonneg_right hpow_R (by positivity))
              (by positivity) (by positivity)
        _ = (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s * ((M : ℝ) + 1) ^ (d - 3) := by ring
    have hsum_le3 : (∑ s ∈ I_s, (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s *
          ((M : ℝ) + 1) ^ (d - 3)) ≤
        (d : ℝ) * (2 : ℝ) ^ M * ((M : ℝ) + 1) ^ (d - 3) * dyadicTailSeries H := by
      have hfactor : ∀ s ∈ I_s,
          (d : ℝ) * ((M - s : ℕ) + 1 : ℝ) * (2 : ℝ) ^ s * ((M : ℝ) + 1) ^ (d - 3) =
            ((d : ℝ) * (2 : ℝ) ^ M * ((M : ℝ) + 1) ^ (d - 3)) *
              ((2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ)) := fun s hs ↦ by
        have hs_le : s ≤ M := le_trans (Finset.mem_Icc.mp hs).2 (Nat.sub_le M H)
        have hpow_eq : (2 : ℝ) ^ M * (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) = (2 : ℝ) ^ s := by
          rw [zpow_neg, zpow_natCast, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add,
            Nat.add_sub_of_le hs_le]
        rw [← hpow_eq]; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hreindex : ∑ s ∈ I_s, (2 : ℝ) ^ (-(((M - s : ℕ) : ℤ))) * ((M - s : ℕ) + 1 : ℝ) =
          ∑ k ∈ Finset.range (M - H + 1),
            (2 : ℝ) ^ (-(((H + k : ℕ) : ℤ))) * ((H + k : ℝ) + 1) := by
        refine Finset.sum_bij (fun s _ ↦ M - H - s) (fun s hs ↦ Finset.mem_range.mpr ?_)
          (fun s₁ hs₁ s₂ hs₂ hEq ↦ ?_) (fun k hk ↦ ?_) (fun s hs ↦ ?_)
        · have hs2 := (Finset.mem_Icc.mp hs).2; omega
        · have hs1 := (Finset.mem_Icc.mp hs₁).2; have hs2 := (Finset.mem_Icc.mp hs₂).2; omega
        · rw [Finset.mem_range] at hk
          refine ⟨M - H - k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
        · have hs2 := (Finset.mem_Icc.mp hs).2
          have hidx : H + (M - H - s) = M - s := by omega
          have hcast_eq : (H : ℝ) + ((M - H - s : ℕ) : ℝ) = ((M - s : ℕ) : ℝ) := by
            exact_mod_cast hidx
          rw [hidx, hcast_eq]
      rw [hreindex, dyadicTailSeries_def]
      exact (summable_dyadicTailSeries H).sum_le_tsum (Finset.range (M - H + 1))
        fun _ _ ↦ by positivity
    obtain ⟨h2M_le, hpow_M1⟩ := dyadic_M_pow_le hd hX
    calc (∑ a ∈ S_all, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j))
        ≤ (d : ℝ) * (2 : ℝ) ^ M * ((M : ℝ) + 1) ^ (d - 3) * dyadicTailSeries H :=
          hsum_le1.trans (hsum_le2.trans hsum_le3)
      _ ≤ (d : ℝ) * X ^ ((2 : ℝ) / d) *
            ((2 / Real.log 2 + 1) ^ (d - 3) * (1 + Real.log X) ^ (d - 3)) *
            dyadicTailSeries H := by
          refine mul_le_mul_of_nonneg_right ?_ (dyadicTailSeries_pos H).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2M_le hd_pos.le) hpow_M1
            (by positivity) (by positivity)
      _ = ((d : ℝ) * (2 / Real.log 2 + 1) ^ (d - 3)) *
            X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) * dyadicTailSeries H := by ring

/-- Uniform dyadic exponent-sum upper bound for `3 ≤ d`, `2 ≤ X`, and slack parameter `H`. -/
theorem sum_dyadicExponentFinset_le_H {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (X : ℝ), 2 ≤ X → ∀ H : ℕ,
      (∑ a ∈ dyadicExponentFinset d X H, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
        C * X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) * dyadicTailSeries H :=
  ⟨(d : ℝ) * (2 / Real.log 2 + 1) ^ (d - 3),
    by have : 0 < Real.log 2 := Real.log_pos (by norm_num)
       have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity,
    fun _ hX H ↦ sum_dyadicExponentFinset_le_H_of_one_le hd (by linarith) H⟩

/-- Uniform dyadic exponent-sum upper bound for `3 ≤ d` and `1 ≤ X` (`H = 0`). -/
theorem sum_dyadicExponentFinset_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ C > 0, ∀ (X : ℝ), 1 ≤ X →
      (∑ a ∈ dyadicExponentFinset d X 0, (2 : ℝ) ^ (∑ j : Fin (d - 1), a j)) ≤
        C * X ^ ((2 : ℝ) / d) * (1 + Real.log X) ^ (d - 3) :=
  ⟨(d : ℝ) * (2 / Real.log 2 + 1) ^ (d - 3) * dyadicTailSeries 0,
    by have : 0 < Real.log 2 := Real.log_pos (by norm_num)
       have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
       have := dyadicTailSeries_pos 0; positivity,
    fun X hX ↦ (sum_dyadicExponentFinset_le_H_of_one_le hd hX 0).trans_eq (by ring)⟩

end DyadicCounting

section Witnesses

private lemma prod_fin31_nat (f : Fin (3 - 1) → ℕ) : ∏ j, f j = f 0 * f 1 := Fin.prod_univ_two f
private lemma sum_fin31_real (f : Fin (3 - 1) → ℝ) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f
private lemma sum_fin31_nat (f : Fin (3 - 1) → ℕ) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f

private lemma fin31_ext {α : Type*} {u v : Fin (3 - 1) → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

/-- Concrete witness at `d = 3`, `u = ![2, 3]`: `dfreeTupleProd 3 ![2, 3] = 18`. -/
theorem dfreeTupleProd_three_two_three : dfreeTupleProd 3 ![2, 3] = 18 := by
  rw [dfreeTupleProd_def, prod_fin31_nat]; norm_num

/-- Concrete witness at `d = 3`, `r = 18`: `compKernel 3 18 = 12`. -/
theorem compKernel_three_eighteen : compKernel 3 18 = 12 := by
  have hu_pos : ∀ j : Fin (3 - 1), 0 < (![2, 3] : Fin 2 → ℕ) j := fun j ↦ by
    fin_cases j <;> norm_num
  have hsq : Squarefree (∏ j : Fin (3 - 1), (![2, 3] : Fin 2 → ℕ) j) := by
    rw [prod_fin31_nat]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  have hprod : dfreeTupleProd 3 ![2, 3] = 18 := dfreeTupleProd_three_two_three
  have hcprod : dfreeTupleCompProd 3 ![2, 3] = 12 := by
    rw [dfreeTupleCompProd_def, prod_fin31_nat]; norm_num
  rw [← hprod, compKernel_dfreeTupleProd hu_pos hsq, hcprod]

private lemma boundedPairKernelCount_three_eq_card_pair (N : ℕ) :
    boundedPairKernelCount 3 (N : ℝ) =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 * p.2 ^ 2 ≤ N ∧ p.1 ^ 2 * p.2 ≤ N ∧ Squarefree (p.1 * p.2)).card := by
  classical
  rw [boundedPairKernelCount_eq_card_twoHeightRegion (by omega) (Nat.cast_nonneg N),
    Nat.floor_natCast]
  refine Finset.card_bij (fun u _ ↦ (u 0, u 1)) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ fin31_ext (congrArg Prod.fst h) (congrArg Prod.snd h)) fun p hp ↦ ?_
  · rw [Finset.mem_filter, Fintype.mem_piFinset, mem_twoHeightRegion_toLp_iff] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu.1 0, hu.1 1⟩, ?_, ?_, ?_⟩
    · have h := Nat.cast_le.mp hu.2.2.1
      rw [dfreeTupleProd_def, prod_fin31_nat] at h; simpa using h
    · have h := Nat.cast_le.mp hu.2.2.2
      rw [dfreeTupleCompProd_def, prod_fin31_nat] at h; simpa using h
    · rw [prod_fin31_nat] at hu; exact hu.2.1.2
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine ⟨![p.1, p.2], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ by
      fin_cases i <;> [exact Finset.mem_Icc.mpr hp.1.1; exact Finset.mem_Icc.mpr hp.1.2], ?_⟩, rfl⟩
    rw [mem_twoHeightRegion_toLp_iff]
    refine ⟨⟨fun i ↦ by fin_cases i <;> [exact hp.1.1.1; exact hp.1.2.1], ?_⟩, ?_, ?_⟩
    · rw [prod_fin31_nat]; exact hp.2.2.2
    · exact Nat.cast_le.mpr (by rw [dfreeTupleProd_def, prod_fin31_nat]; simpa using hp.2.1)
    · exact Nat.cast_le.mpr (by rw [dfreeTupleCompProd_def, prod_fin31_nat]; simpa using hp.2.2.1)

private lemma squarefree_iff_not_four_nine_dvd {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) :
    Squarefree m ↔ ¬ 4 ∣ m ∧ ¬ 9 ∣ m := by
  refine ⟨fun h ↦ ⟨fun hd ↦ (by decide : ¬ IsUnit 2) (h 2 (by omega)),
    fun hd ↦ (by decide : ¬ IsUnit 3) (h 3 (by omega))⟩, fun ⟨h4, h9⟩ d hd ↦ ?_⟩
  rw [Nat.isUnit_iff]
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_left d d |>.trans hd) hm1
  have hd_le : d ≤ 4 := by
    by_contra hgt; have : 25 ≤ d * d := by nlinarith
    exact absurd (Nat.le_of_dvd hm1 hd) (by omega)
  interval_cases d <;> omega

private lemma boundedPairKernelCount_three_eq_decidable {N : ℕ} (hN : N ≤ 16) :
    boundedPairKernelCount 3 (N : ℝ) =
      ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
        p.1 * p.2 ^ 2 ≤ N ∧ p.1 ^ 2 * p.2 ≤ N ∧ ¬ 4 ∣ p.1 * p.2 ∧ ¬ 9 ∣ p.1 * p.2).card := by
  classical
  rw [boundedPairKernelCount_three_eq_card_pair N]
  exact congrArg Finset.card (Finset.filter_congr fun ⟨a, b⟩ hab ↦ by
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    have ha1 := (Finset.mem_Icc.mp ha).1; have hb1 := (Finset.mem_Icc.mp hb).1
    exact and_congr_right fun h1 ↦ and_congr_right fun _ ↦
      squarefree_iff_not_four_nine_dvd (by nlinarith) (by nlinarith))

/-- Concrete witness for `boundedPairKernelCount` at `d = 3`, `X = 8`. -/
theorem boundedPairKernelCount_three_eight : boundedPairKernelCount 3 8 = 3 := by
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
    boundedPairKernelCount_three_eq_decidable (by omega)]; decide

/-- Concrete witness for `boundedPairKernelCount` at `d = 3`, `X = 16`. -/
theorem boundedPairKernelCount_three_sixteen : boundedPairKernelCount 3 16 = 5 := by
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
    boundedPairKernelCount_three_eq_decidable (by omega)]; decide

private lemma logb_two_eight : Real.logb 2 8 = 3 := by
  rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; norm_num

private lemma logb_two_sixteen : Real.logb 2 16 = 4 := by
  rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]; norm_num

private lemma sum_dyadicExponentFinset_three_eq {X : ℝ} {L H : ℕ} (hX : Real.logb 2 X = L) :
    (∑ a ∈ dyadicExponentFinset 3 X H, (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) =
      ((∑ p ∈ (Finset.Icc 0 L ×ˢ Finset.Icc 0 L).filter (fun p : ℕ × ℕ ↦
        p.1 + 2 * p.2 ≤ L ∧ 2 * p.1 + p.2 ≤ L ∧ p.1 + p.2 + H ≤ 2 * L / 3),
        2 ^ (p.1 + p.2) : ℕ) : ℝ) := by
  have hflL : ⌊Real.logb 2 X⌋₊ = L := by rw [hX, Nat.floor_natCast]
  have hflM : ⌊2 * Real.logb 2 X / ((3 : ℕ) : ℝ)⌋₊ = 2 * L / 3 := by
    rw [hX, Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ) / ((3 : ℕ) : ℝ))]
    refine ⟨(le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_,
      (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_⟩
    · exact_mod_cast (by omega : 2 * L / 3 * 3 ≤ 2 * L)
    · exact_mod_cast (by omega : 2 * L < (2 * L / 3 + 1) * 3)
  rw [Nat.cast_sum]; push_cast
  refine Finset.sum_bij (fun a _ ↦ (a 0, a 1)) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ fin31_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun p hp ↦ ?_) (fun a _ ↦ by rw [sum_fin31_nat])
  · rw [mem_dyadicExponentFinset] at ha
    rw [hflL, hflM, hX] at ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      ha.1 0⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, ha.1 1⟩⟩, ?_, ?_, ?_⟩
    · have h := ha.2.1; rw [sum_fin31_real] at h; norm_num at h; exact_mod_cast h
    · have h := ha.2.2.1; rw [sum_fin31_real] at h; norm_num at h; exact_mod_cast h
    · have h := ha.2.2.2; rw [sum_fin31_nat] at h; exact h
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine ⟨![p.1, p.2], mem_dyadicExponentFinset.mpr ⟨fun i ↦ ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [hflL]; fin_cases i <;> [exact hp.1.1.2; exact hp.1.2.2]
    · rw [sum_fin31_real, hX]; norm_num; exact_mod_cast hp.2.1
    · rw [sum_fin31_real, hX]; norm_num; exact_mod_cast hp.2.2.1
    · rw [sum_fin31_nat, hflM]; exact hp.2.2.2

/-- Concrete dyadic sum witness at `d = 3`, `X = 8`, `H = 0`. -/
theorem sum_dyadicExponentFinset_three_eight_zero :
    (∑ a ∈ dyadicExponentFinset 3 8 0, (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) = 9 := by
  rw [sum_dyadicExponentFinset_three_eq logb_two_eight]
  exact_mod_cast (by decide : ∑ p ∈ (Finset.Icc 0 3 ×ˢ Finset.Icc 0 3).filter (fun p : ℕ × ℕ ↦
    p.1 + 2 * p.2 ≤ 3 ∧ 2 * p.1 + p.2 ≤ 3 ∧ p.1 + p.2 + 0 ≤ 2 * 3 / 3), 2 ^ (p.1 + p.2) = 9)

/-- Concrete dyadic sum witness at `d = 3`, `X = 8`, `H = 1`. -/
theorem sum_dyadicExponentFinset_three_eight_one :
    (∑ a ∈ dyadicExponentFinset 3 8 1, (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) = 5 := by
  rw [sum_dyadicExponentFinset_three_eq logb_two_eight]
  exact_mod_cast (by decide : ∑ p ∈ (Finset.Icc 0 3 ×ˢ Finset.Icc 0 3).filter (fun p : ℕ × ℕ ↦
    p.1 + 2 * p.2 ≤ 3 ∧ 2 * p.1 + p.2 ≤ 3 ∧ p.1 + p.2 + 1 ≤ 2 * 3 / 3), 2 ^ (p.1 + p.2) = 5)

/-- Concrete dyadic sum witness at `d = 3`, `X = 16`, `H = 0`. -/
theorem sum_dyadicExponentFinset_three_sixteen_zero :
    (∑ a ∈ dyadicExponentFinset 3 16 0, (2 : ℝ) ^ (∑ j : Fin (3 - 1), a j)) = 17 := by
  rw [sum_dyadicExponentFinset_three_eq logb_two_sixteen]
  exact_mod_cast (by decide : ∑ p ∈ (Finset.Icc 0 4 ×ˢ Finset.Icc 0 4).filter (fun p : ℕ × ℕ ↦
    p.1 + 2 * p.2 ≤ 4 ∧ 2 * p.1 + p.2 ≤ 4 ∧ p.1 + p.2 + 0 ≤ 2 * 4 / 3), 2 ^ (p.1 + p.2) = 17)

end Witnesses

end Papers.arxiv_2608_11921
