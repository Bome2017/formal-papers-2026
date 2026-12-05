module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risto Korhonen, Chengliang Tan, "n-th
   Tropical Nevanlinna Theory", arXiv:2602.03500, https://arxiv.org/abs/2602.03500. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03500.HolomorphicCurve
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Tropical Casoratian, Multiplicativity, and Finite-Roots Asymptotics

Formalization of the tropical Casoratian `tropCasoratian` (`C_0(f_0, ..., f_m)`), its closure
properties under `n`-th tropical meromorphicity and `1`-st tropical entireness, Lemma 6.1
(multiplicative factoring of a common tropical entire/meromorphic factor, citing
Korhonen–Tohge), and the Section 6 finite-roots warm-up (Eqs.  and
) of *n-th Tropical Nevanlinna Theory* (`arXiv:2602.03500`).

## Main declarations

* `Papers.arxiv_2602_03500.tropCasoratian`,
  `Papers.arxiv_2602_03500.tropCasoratian_def`,
  `Papers.arxiv_2602_03500.le_tropCasoratian`,
  `Papers.arxiv_2602_03500.tropCasoratian_le_iff`,
  `Papers.arxiv_2602_03500.exists_tropCasoratian_eq`,
  `Papers.arxiv_2602_03500.tropCasoratian_pair`: tropical Casoratian determinant and API.
* `Papers.arxiv_2602_03500.tropCasoratian_meromorphic`,
  `Papers.arxiv_2602_03500.tropCasoratian_entire_one`: meromorphicity and `n = 1` entireness.
* `Papers.arxiv_2602_03500.tropCasoratian_tropMul_apply`,
  `Papers.arxiv_2602_03500.tropCasoratian_tropMul`: Lemma 6.1
  (`C_0(f_0 ⊗ g, ..., f_m ⊗ g) = g ⊗ \overline{g} ⊗ ... ⊗ \overline{g}^{[m]} ⊗ C_0(f)`).
* `Papers.arxiv_2602_03500.exists_affine_tails_of_finite_roots`,
  `Papers.arxiv_2602_03500.finite_roots_casoratian_counting_bounds`,
  `Papers.arxiv_2602_03500.finite_roots_casoratian_isLittleO`: Section 6 finite-roots
  warm-up (Eqs.  and ).

## Source correspondence

* Section 6 (opening finite-roots analysis, Eqs.  and , and
  Lemma 6.1) of `tropical_tan.tex` (`arXiv:2602.03500`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2602_03500

/-! ### 1. Tropical Casoratian Definition and Basic Properties -/

/-- Tropical Casoratian determinant
`C_0(f_0, ..., f_m)(x) = \max_{\pi \in S_{m+1}} \sum_{i=0}^m f_i(x + \pi(i))`. -/
@[expose] def tropCasoratian {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x)

theorem tropCasoratian_def {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    tropCasoratian f x =
      Finset.univ.sup' Finset.univ_nonempty
        (fun π : Equiv.Perm (Fin (m + 1)) ↦
          ∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) := rfl

theorem le_tropCasoratian {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (π : Equiv.Perm (Fin (m + 1)))
    (x : ℝ) : (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) ≤ tropCasoratian f x :=
  Finset.le_sup'
    (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), tropShift (f i) ((σ i : ℕ) : ℝ) x)
    (Finset.mem_univ π)

theorem tropCasoratian_le_iff {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ} {x a : ℝ} :
    tropCasoratian f x ≤ a ↔
      ∀ π : Equiv.Perm (Fin (m + 1)),
        (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) ≤ a := by
  simp [tropCasoratian_def]

theorem exists_tropCasoratian_eq {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (x : ℝ) :
    ∃ π : Equiv.Perm (Fin (m + 1)),
      tropCasoratian f x = ∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x :=
  let ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), tropShift (f i) ((σ i : ℕ) : ℝ) x)
  ⟨π, hπ⟩

theorem tropCasoratian_pair (f₀ f₁ : ℝ → ℝ) (x : ℝ) :
    tropCasoratian ![f₀, f₁] x = max (f₀ x + f₁ (x + 1)) (f₁ x + f₀ (x + 1)) := by
  refine le_antisymm ?_ ?_
  · rw [tropCasoratian_le_iff]
    intro π
    have hcases : π = 1 ∨ π = Equiv.swap (0 : Fin 2) 1 := by
      rcases Fin.eq_zero_or_eq_succ (π 0) with h0 | ⟨j, h0⟩
      · left
        ext i
        fin_cases i
        · simp [h0]
        · have hne : π 1 ≠ 0 := by
            intro h1
            have := π.injective (h1.trans h0.symm)
            exact absurd this (by decide)
          rcases Fin.eq_zero_or_eq_succ (π 1) with h1 | ⟨k, h1⟩
          · exact absurd h1 hne
          · have hk : k = 0 := Subsingleton.elim k 0
            subst hk; simp [h1]
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        right
        ext i
        fin_cases i
        · simp [h0]
        · have hne : π 1 ≠ 1 := by
            intro h1
            have := π.injective (h1.trans h0.symm)
            exact absurd this (by decide)
          rcases Fin.eq_zero_or_eq_succ (π 1) with h1 | ⟨k, h1⟩
          · simp [h1]
          · have hk : k = 0 := Subsingleton.elim k 0
            subst hk; exact absurd h1 hne
    rcases hcases with rfl | rfl
    · simp [Fin.sum_univ_two, tropShift_apply]
    · simp [Fin.sum_univ_two, tropShift_apply, add_comm]
  · refine max_le ?_ ?_
    · have h := le_tropCasoratian ![f₀, f₁] 1 x
      simpa [Fin.sum_univ_two, tropShift_apply] using h
    · have h := le_tropCasoratian ![f₀, f₁] (Equiv.swap (0 : Fin 2) 1) x
      simpa [Fin.sum_univ_two, tropShift_apply, add_comm] using h

private lemma finset_sup'_closed_cas {ι : Type*} {P : (ℝ → ℝ) → Prop}
    (hmax : ∀ f g, P f → P g → P (fun x ↦ max (f x) (g x))) {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, P (g i)) : P (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hg a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hcons : (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ g i x)) =
        fun x ↦ max (g a x) (t.sup' ht (fun i ↦ g i x)) := by
      ext x; exact Finset.sup'_cons ht (fun i ↦ g i x)
    exact hcons ▸ hmax _ _ (hg a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma finset_sum_closed_cas {ι : Type*} {P : (ℝ → ℝ) → Prop}
    (hzero : P (fun _ ↦ 0)) (hadd : ∀ f g, P f → P g → P (f + g)) (s : Finset ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, P (g i)) : P (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hzero
  | insert a t ha ih =>
    have hins : (fun x ↦ ∑ i ∈ insert a t, g i x) = g a + fun x ↦ ∑ i ∈ t, g i x := by
      ext x; simp [Finset.sum_insert ha]
    exact hins ▸ hadd _ _ (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem tropCasoratian_meromorphic {n m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : ∀ i : Fin (m + 1), IsTropicalMeromorphic n (f i)) :
    IsTropicalMeromorphic n (tropCasoratian f) := by
  refine finset_sup'_closed_cas (fun _ _ ↦ IsTropicalMeromorphic.max) Finset.univ_nonempty
    fun π _ ↦ finset_sum_closed_cas (isTropicalMeromorphic_const n 0)
      (fun _ _ ↦ IsTropicalMeromorphic.add) Finset.univ fun i _ ↦ ?_
  exact (hf i).tropShift ((π i : ℕ) : ℝ)

theorem tropCasoratian_entire_one {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f) : IsTropicalEntire 1 (tropCasoratian f) := by
  refine finset_sup'_closed_cas (fun _ _ ↦ IsTropicalEntire.max_one) Finset.univ_nonempty
    fun π _ ↦ finset_sum_closed_cas (isTropicalEntire_const 1 0)
      (fun _ _ ↦ IsTropicalEntire.add) Finset.univ fun i _ ↦ ?_
  refine ⟨(hf.meromorphic i).tropShift _, fun x j hj ↦ ?_⟩
  have hj1 : j = 1 := le_antisymm hj.2 hj.1
  subst hj1
  rw [tropJump_tropShift_of_odd (f i) odd_one]
  exact (hf i).tropJump_nonneg _ hj

/-! ### 2. Lemma 6.1: Multiplicative Factoring of the Tropical Casoratian -/

/-- **Lemma 6.1** (`\cite[Lemma 5.1]{Pro}`): factoring a common tropical factor `g` out of
`tropCasoratian`, pointwise form. -/
theorem tropCasoratian_tropMul_apply {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    tropCasoratian (fun i ↦ tropMul (f i) g) x =
      (∑ j : Fin (m + 1), tropShift g (j : ℝ) x) + tropCasoratian f x := by
  have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∑ i : Fin (m + 1), tropShift (tropMul (f i) g) ((π i : ℕ) : ℝ) x) =
        (∑ j : Fin (m + 1), tropShift g (j : ℝ) x) +
          ∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x := fun π ↦ by
    have hsplit : (∑ i : Fin (m + 1), tropShift (tropMul (f i) g) ((π i : ℕ) : ℝ) x) =
        (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) +
          ∑ i : Fin (m + 1), tropShift g ((π i : ℕ) : ℝ) x := by
      simp only [tropShift_apply, tropMul_apply, Finset.sum_add_distrib]
    have hperm : (∑ i : Fin (m + 1), tropShift g ((π i : ℕ) : ℝ) x) =
        ∑ j : Fin (m + 1), tropShift g (j : ℝ) x :=
      Equiv.sum_comp π (fun j : Fin (m + 1) ↦ tropShift g ((j : ℕ) : ℝ) x)
    linarith
  refine le_antisymm ?_ ?_
  · rw [tropCasoratian_le_iff]
    intro π
    rw [hterm π]
    gcongr
    exact le_tropCasoratian f π x
  · obtain ⟨π, hπ⟩ := exists_tropCasoratian_eq f x
    rw [hπ, ← hterm π]
    exact le_tropCasoratian (fun i ↦ tropMul (f i) g) π x

/-- **Lemma 6.1** (`\cite[Lemma 5.1]{Pro}`): functional equality
`C_0(f_0 ⊗ g, ..., f_m ⊗ g) = (∑_{j=0}^m \overline{g}^{[j]}) + C_0(f_0, ..., f_m)`. -/
theorem tropCasoratian_tropMul {m : ℕ} (f : Fin (m + 1) → ℝ → ℝ) (g : ℝ → ℝ) :
    tropCasoratian (fun i ↦ tropMul (f i) g) =
      fun x ↦ (∑ j : Fin (m + 1), tropShift g (j : ℝ) x) + tropCasoratian f x := by
  ext x; exact tropCasoratian_tropMul_apply f g x

/-! ### 3. Section 6 Finite-Roots Warm-Up (Eqs.  and ) -/

private lemma poly_eq_linear_of_natDegree_le_one {P : ℝ[X]} (hP : P.natDegree ≤ 1) :
    P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
  Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.natDegree_le_iff_degree_le.mp hP)

private lemma rightPoly_eq_leftPoly_of_tropJump_one_eq_zero {f : ℝ → ℝ}
    (hf : IsTropicalMeromorphic 1 f) {y : ℝ} (h0 : tropJump f 1 y = 0) :
    rightPoly f y = leftPoly f y := by
  rw [tropJump_def, sgnRight_sq, sgnLeft_sq] at h0
  simp only [Nat.factorial_one, Nat.cast_one, div_one, Function.iterate_one, one_mul] at h0
  have hdR : (rightPoly f y).natDegree ≤ 1 := rightPoly_natDegree_le hf y
  have hdL : (leftPoly f y).natDegree ≤ 1 := leftPoly_natDegree_le hf y
  have hPR := poly_eq_linear_of_natDegree_le_one hdR
  have hPL := poly_eq_linear_of_natDegree_le_one hdL
  have h1 : (rightPoly f y).coeff 1 = (leftPoly f y).coeff 1 := by
    have hR : (Polynomial.derivative (rightPoly f y)).eval y = (rightPoly f y).coeff 1 := by
      conv_lhs => rw [hPR]
      simp
    have hL : (Polynomial.derivative (leftPoly f y)).eval y = (leftPoly f y).coeff 1 := by
      conv_lhs => rw [hPL]
      simp
    linarith
  have h0c : (rightPoly f y).coeff 0 = (leftPoly f y).coeff 0 := by
    have hval : (rightPoly f y).eval y = (leftPoly f y).eval y := by
      rw [rightPoly_eval hf y, leftPoly_eval hf y]
    have hR : (rightPoly f y).eval y = (rightPoly f y).coeff 1 * y + (rightPoly f y).coeff 0 := by
      conv_lhs => rw [hPR]
      simp
    have hL : (leftPoly f y).eval y = (leftPoly f y).coeff 1 * y + (leftPoly f y).coeff 0 := by
      conv_lhs => rw [hPL]
      simp
    rw [h1] at hR
    linarith
  rw [hPR, hPL, h1, h0c]

private lemma eq_affine_on_Ioi_of_no_jump {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f)
    {M : ℝ} (hno : ∀ x : ℝ, M < x → tropJump f 1 x = 0) :
    ∃ k b : ℝ, ∀ x : ℝ, M < x → f x = k * x + b := by
  let P := rightPoly f (M + 1)
  have hdeg : P.natDegree ≤ 1 := rightPoly_natDegree_le hf (M + 1)
  have hP_eq : ∀ x : ℝ, M < x → rightPoly f x = P := by
    intro x hx
    have hloc : IsLocallyConstant (fun z : Set.Ioi M ↦ rightPoly f z.1) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      obtain ⟨δR, hδR, hR⟩ := exists_eqOn_rightPoly hf z.1
      obtain ⟨δL, hδL, hL⟩ := exists_eqOn_leftPoly hf z.1
      let δ := min (min δR δL) (z.1 - M)
      have hδ : 0 < δ := lt_min (lt_min hδR hδL) (sub_pos.mpr z.2)
      filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
      have hw_dist : |w.1 - z.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hw
      have hwR : w.1 < z.1 + δR := by
        linarith [(abs_lt.mp hw_dist).2, min_le_left (min δR δL) (z.1 - M), min_le_left δR δL]
      have hwL : z.1 - δL < w.1 := by
        linarith [(abs_lt.mp hw_dist).1, min_le_left (min δR δL) (z.1 - M), min_le_right δR δL]
      rcases le_or_gt z.1 w.1 with hzw | hwz
      · refine rightPoly_eq_of_eqOn (δ := z.1 + δR - w.1) (by linarith) fun t ht ↦ ?_
        exact hR ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · have hleft : rightPoly f w.1 = leftPoly f z.1 :=
          rightPoly_eq_of_eqOn (δ := z.1 - w.1) (by linarith) fun t ht ↦
            hL ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [hleft, ← rightPoly_eq_leftPoly_of_tropJump_one_eq_zero hf (hno z.1 z.2)]
    have hpre : PreconnectedSpace (Set.Ioi M) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
    exact IsLocallyConstant.apply_eq_of_isPreconnected hloc (isPreconnected_univ (α := Set.Ioi M))
      (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨M + 1, Set.mem_Ioi.mpr (by linarith)⟩)
  refine ⟨P.coeff 1, P.coeff 0, fun x hx ↦ ?_⟩
  rw [← rightPoly_eval hf x, hP_eq x hx]
  conv_lhs => rw [poly_eq_linear_of_natDegree_le_one hdeg]
  simp

private lemma eq_affine_on_Iio_of_no_jump {f : ℝ → ℝ} (hf : IsTropicalMeromorphic 1 f)
    {M : ℝ} (hno : ∀ x : ℝ, x < -M → tropJump f 1 x = 0) :
    ∃ k b : ℝ, ∀ x : ℝ, x < -M → f x = k * x + b := by
  have hfneg : IsTropicalMeromorphic 1 (fun x ↦ f (-x)) := hf.comp_neg
  have hno' : ∀ x : ℝ, M < x → tropJump (fun t ↦ f (-t)) 1 x = 0 := fun x hx ↦ by
    have h := tropJump_neg_arg f 1 (-x)
    rw [neg_neg] at h
    rw [h, hno (-x) (by linarith)]
  obtain ⟨k, b, hkb⟩ := eq_affine_on_Ioi_of_no_jump hfneg hno'
  refine ⟨-k, b, fun x hx ↦ ?_⟩
  have h := hkb (-x) (by linarith)
  simp only [neg_neg] at h
  linarith

/-- For a `1`-st tropical entire function with finitely many roots, there exist affine tails
`kNeg * x + bNeg` (`x < -xStar`) and `kPos * x + bPos` (`x > xStar`) with `kNeg ≤ kPos` such that
`(kPos - kNeg)/2 * (r - xStar) ≤ N(r, 1₀ ⊘ f) ≤ (kPos - kNeg)/2 * r` for all `r > xStar`. -/
theorem exists_affine_tails_of_finite_roots {f : ℝ → ℝ} (hf : IsTropicalEntire 1 f)
    (hfin : {x : ℝ | tropJump f 1 x ≠ 0}.Finite) :
    ∃ kNeg kPos bNeg bPos xStar : ℝ, 0 ≤ xStar ∧ kNeg ≤ kPos ∧
      (∀ x < -xStar, f x = kNeg * x + bNeg) ∧
      (∀ x > xStar, f x = kPos * x + bPos) ∧
      (∀ r > xStar,
        (kPos - kNeg) / 2 * (r - xStar) ≤ tropCounting (tropInv f) 1 r ∧
        tropCounting (tropInv f) 1 r ≤ (kPos - kNeg) / 2 * r) := by
  classical
  let S := hfin.toFinset
  let S0 : Finset ℝ := insert 0 S
  let M : ℝ := S0.sup' (Finset.insert_nonempty 0 S) (fun x ↦ |x|)
  have hM_nn : 0 ≤ M := by
    have h0 : |0| ≤ M := Finset.le_sup' (fun x : ℝ ↦ |x|) (Finset.mem_insert_self 0 S)
    simpa using h0
  have hmem_le : ∀ x ∈ S, |x| ≤ M := fun x hx ↦
    Finset.le_sup' (fun y : ℝ ↦ |y|) (Finset.mem_insert_of_mem hx)
  have hno_pos : ∀ x : ℝ, M < x → tropJump f 1 x = 0 := fun x hx ↦ by
    by_contra hne
    have hle := hmem_le x ((Set.Finite.mem_toFinset _).mpr hne)
    linarith [le_abs_self x]
  have hno_neg : ∀ x : ℝ, x < -M → tropJump f 1 x = 0 := fun x hx ↦ by
    by_contra hne
    have hle := hmem_le x ((Set.Finite.mem_toFinset _).mpr hne)
    linarith [neg_le_abs x]
  obtain ⟨kPos, bPos, hpos⟩ := eq_affine_on_Ioi_of_no_jump hf.isTropicalMeromorphic hno_pos
  obtain ⟨kNeg, bNeg, hneg⟩ := eq_affine_on_Iio_of_no_jump hf.isTropicalMeromorphic hno_neg
  have hcnt_eq : ∀ r > M,
      tropCounting (tropInv f) 1 r = (∑ x ∈ S, tropJump f 1 x * (r - |x|)) / 2 := fun r hr ↦ by
    have hS_sub : ∀ x ∈ Set.Ioo (-r) r, tropJump (tropInv f) 1 x < 0 → x ∈ S := fun x _ hlt ↦ by
      rw [tropInv_def, tropJump_neg] at hlt
      exact (Set.Finite.mem_toFinset _).mpr (show tropJump f 1 x ≠ 0 by linarith)
    rw [tropCounting_eq_sum hf.isTropicalMeromorphic.tropInv ⟨le_rfl, le_rfl⟩ r hS_sub]
    have hflt : S.filter (fun x ↦ -r < x ∧ x < r) = S := by
      refine Finset.filter_true_of_mem fun x hx ↦ ?_
      have hle := hmem_le x hx
      exact ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩
    rw [hflt]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [tropInv_def, tropJump_neg, neg_neg,
      max_eq_left (hf.tropJump_nonneg x ⟨le_rfl, le_rfl⟩), pow_one]
  have hsum_eq : ∑ x ∈ S, tropJump f 1 x = kPos - kNeg := by
    have hj1 := sum_tropCounting_tropInv_of_entire hf (r := M + 1) (by linarith)
    have hj2 := sum_tropCounting_tropInv_of_entire hf (r := M + 2) (by linarith)
    rw [Finset.Icc_self, Finset.sum_singleton, hcnt_eq (M + 1) (by linarith),
      hpos (M + 1) (by linarith), hneg (-(M + 1)) (by linarith)] at hj1
    rw [Finset.Icc_self, Finset.sum_singleton, hcnt_eq (M + 2) (by linarith),
      hpos (M + 2) (by linarith), hneg (-(M + 2)) (by linarith)] at hj2
    have hdiff : (∑ x ∈ S, tropJump f 1 x * (M + 2 - |x|)) -
        (∑ x ∈ S, tropJump f 1 x * (M + 1 - |x|)) = ∑ x ∈ S, tropJump f 1 x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have hk_le : kNeg ≤ kPos := by
    have hnn : 0 ≤ ∑ x ∈ S, tropJump f 1 x :=
      Finset.sum_nonneg fun x _ ↦ hf.tropJump_nonneg x ⟨le_rfl, le_rfl⟩
    linarith
  refine ⟨kNeg, kPos, bNeg, bPos, M, hM_nn, hk_le, hneg, hpos, fun r hr ↦ ?_⟩
  rw [hcnt_eq r hr]
  constructor
  · have hlb : (∑ x ∈ S, tropJump f 1 x) * (r - M) ≤ ∑ x ∈ S, tropJump f 1 x * (r - |x|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      exact mul_le_mul_of_nonneg_left (by linarith [hmem_le x hx])
        (hf.tropJump_nonneg x ⟨le_rfl, le_rfl⟩)
    rw [hsum_eq] at hlb
    linarith
  · have hub : ∑ x ∈ S, tropJump f 1 x * (r - |x|) ≤ (∑ x ∈ S, tropJump f 1 x) * r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg x])
        (hf.tropJump_nonneg x ⟨le_rfl, le_rfl⟩)
    rw [hsum_eq] at hub
    linarith

/-- **Section 6 Finite-Roots Warm-Up** (Eqs.  and ): for any `1`-st
tropical holomorphic curve `f = (f_0, ..., f_m)` whose coordinates each have finitely many roots,
both `∑ i, N(r, 1₀ ⊘ f_i)` and `N(r, 1₀ ⊘ C_0(f))` grow as `(∑ i, (kPos i - kNeg i) / 2) * r`
up to `O(1)`, so their difference is `O(1)`. -/
theorem finite_roots_casoratian_counting_bounds {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f)
    (hfin : ∀ i : Fin (m + 1), {x : ℝ | tropJump (f i) 1 x ≠ 0}.Finite) :
    ∃ (kNeg kPos : Fin (m + 1) → ℝ) (C R : ℝ), (∀ i, kNeg i ≤ kPos i) ∧ 0 ≤ C ∧ 0 ≤ R ∧
      (∀ r > R,
        |(∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r) -
          (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r| ≤ C) ∧
      (∀ r > R,
        |tropCounting (tropInv (tropCasoratian f)) 1 r -
          (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r| ≤ C) := by
  have htails : ∀ i : Fin (m + 1),
      ∃ kNeg kPos bNeg bPos xStar : ℝ, 0 ≤ xStar ∧ kNeg ≤ kPos ∧
        (∀ x < -xStar, f i x = kNeg * x + bNeg) ∧
        (∀ x > xStar, f i x = kPos * x + bPos) ∧
        (∀ r > xStar,
          (kPos - kNeg) / 2 * (r - xStar) ≤ tropCounting (tropInv (f i)) 1 r ∧
          tropCounting (tropInv (f i)) 1 r ≤ (kPos - kNeg) / 2 * r) := fun i ↦
    exists_affine_tails_of_finite_roots (hf i) (hfin i)
  choose kNeg kPos bNeg bPos xStar hxStar_nn hk_le hneg hpos hcnt using htails
  let R₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty xStar
  have hR₀_nn : 0 ≤ R₀ := le_trans (hxStar_nn 0) (Finset.le_sup' xStar (Finset.mem_univ 0))
  let R : ℝ := R₀ + (m + 1 : ℝ)
  have hR_nn : 0 ≤ R := by positivity
  let bPlus : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kPos i * ((π i : ℕ) : ℝ) + bPos i))
  let bMinus : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kNeg i * ((π i : ℕ) : ℝ) + bNeg i))
  have hC_pos : ∀ x > R, tropCasoratian f x = (∑ i : Fin (m + 1), kPos i) * x + bPlus :=
    fun x hx ↦ by
    have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
        (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) =
          (∑ i : Fin (m + 1), kPos i) * x +
            ∑ i : Fin (m + 1), (kPos i * ((π i : ℕ) : ℝ) + bPos i) := fun π ↦ by
      have h1 : ∀ i : Fin (m + 1),
          tropShift (f i) ((π i : ℕ) : ℝ) x = kPos i * x + (kPos i * ((π i : ℕ) : ℝ) + bPos i) := by
        intro i
        have hxi : xStar i < x + ((π i : ℕ) : ℝ) := by
          have hle : xStar i ≤ R₀ := Finset.le_sup' xStar (Finset.mem_univ i)
          have hpi : (0 : ℝ) ≤ ((π i : ℕ) : ℝ) := Nat.cast_nonneg _
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          dsimp only [R] at hx; linarith
        rw [tropShift_apply, hpos i _ hxi]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine le_antisymm ?_ ?_
    · rw [tropCasoratian_le_iff]
      intro π
      rw [hterm π]
      gcongr
      exact Finset.le_sup'
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kPos i * ((σ i : ℕ) : ℝ) + bPos i))
        (Finset.mem_univ π)
    · obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kPos i * ((σ i : ℕ) : ℝ) + bPos i))
      dsimp only [bPlus]
      rw [hπ, ← hterm π]
      exact le_tropCasoratian f π x
  have hC_neg : ∀ x < -R, tropCasoratian f x = (∑ i : Fin (m + 1), kNeg i) * x + bMinus :=
    fun x hx ↦ by
    have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
        (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) =
          (∑ i : Fin (m + 1), kNeg i) * x +
            ∑ i : Fin (m + 1), (kNeg i * ((π i : ℕ) : ℝ) + bNeg i) := fun π ↦ by
      have h1 : ∀ i : Fin (m + 1),
          tropShift (f i) ((π i : ℕ) : ℝ) x = kNeg i * x + (kNeg i * ((π i : ℕ) : ℝ) + bNeg i) := by
        intro i
        have hxi : x + ((π i : ℕ) : ℝ) < -xStar i := by
          have hle : xStar i ≤ R₀ := Finset.le_sup' xStar (Finset.mem_univ i)
          have hpi : ((π i : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by
            exact_mod_cast (π i).isLt.le
          dsimp only [R] at hx; linarith
        rw [tropShift_apply, hneg i _ hxi]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine le_antisymm ?_ ?_
    · rw [tropCasoratian_le_iff]
      intro π
      rw [hterm π]
      gcongr
      exact Finset.le_sup'
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kNeg i * ((σ i : ℕ) : ℝ) + bNeg i))
        (Finset.mem_univ π)
    · obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (kNeg i * ((σ i : ℕ) : ℝ) + bNeg i))
      dsimp only [bMinus]
      rw [hπ, ← hterm π]
      exact le_tropCasoratian f π x
  let C₁ : ℝ := ∑ i : Fin (m + 1), (kPos i - kNeg i) / 2 * xStar i
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (sub_nonneg.mpr (hk_le i)) (by norm_num)) (hxStar_nn i)
  let C₂ : ℝ := |(bPlus + bMinus) / 2 - tropCasoratian f 0|
  let C : ℝ := max C₁ C₂
  have hC_nn : 0 ≤ C := le_trans hC₁_nn (le_max_left _ _)
  refine ⟨kNeg, kPos, C, R, hk_le, hC_nn, hR_nn, ?_, ?_⟩
  · intro r hr
    have hlb : (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r - C₁ ≤
        ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r := by
      have h1 : (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r - C₁ =
          ∑ i : Fin (m + 1), (kPos i - kNeg i) / 2 * (r - xStar i) := by
        dsimp only [C₁]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hri : xStar i < r := by
        have hle : xStar i ≤ R₀ := Finset.le_sup' xStar (Finset.mem_univ i)
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [R] at hr; linarith
      exact (hcnt i r hri).1
    have hub : ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r ≤
        (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hri : xStar i < r := by
        have hle : xStar i ≤ R₀ := Finset.le_sup' xStar (Finset.mem_univ i)
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [R] at hr; linarith
      exact (hcnt i r hri).2
    rw [abs_le]
    exact ⟨by linarith [le_max_left C₁ C₂], by linarith [hC_nn]⟩
  · intro r hr
    have hr_pos : 0 < r := by linarith
    have hj := sum_tropCounting_tropInv_of_entire (tropCasoratian_entire_one hf) hr_pos
    rw [Finset.Icc_self, Finset.sum_singleton] at hj
    rw [hj, hC_pos r hr, hC_neg (-r) (by linarith)]
    have hident :
        (((∑ i : Fin (m + 1), kPos i) * r + bPlus +
            ((∑ i : Fin (m + 1), kNeg i) * -r + bMinus)) / 2 - tropCasoratian f 0) -
          (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) * r =
          (bPlus + bMinus) / 2 - tropCasoratian f 0 := by
      have hsub : (∑ i : Fin (m + 1), (kPos i - kNeg i) / 2) =
          ((∑ i : Fin (m + 1), kPos i) - (∑ i : Fin (m + 1), kNeg i)) / 2 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      rw [hsub]; ring
    rw [hident]
    exact le_max_right C₁ C₂

/-- Asymptotic consequence of Eqs.  and : for any `1`-st tropical
holomorphic curve `f` with finitely many roots in every coordinate,
`N(r, 1₀ ⊘ C_0(f)) - ∑ i, N(r, 1₀ ⊘ f_i) = o(∑ i, N(r, 1₀ ⊘ f_i))` as `r → ∞`. -/
theorem finite_roots_casoratian_isLittleO {m : ℕ} {f : Fin (m + 1) → ℝ → ℝ}
    (hf : IsTropHolomorphicCurve 1 m f)
    (hfin : ∀ i : Fin (m + 1), {x : ℝ | tropJump (f i) 1 x ≠ 0}.Finite) :
    (fun r ↦ tropCounting (tropInv (tropCasoratian f)) 1 r -
        ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r) =o[Filter.atTop]
      (fun r ↦ ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r) := by
  obtain ⟨kNeg, kPos, C, R, hk_le, hC_nn, hR_nn, hsum, hcas⟩ :=
    finite_roots_casoratian_counting_bounds hf hfin
  let S_slope : ℝ := ∑ i : Fin (m + 1), (kPos i - kNeg i) / 2
  have hS_nn : 0 ≤ S_slope := Finset.sum_nonneg fun i _ ↦
    div_nonneg (sub_nonneg.mpr (hk_le i)) (by norm_num)
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hall_zero : ∀ i : Fin (m + 1), ∀ r > R, tropCounting (tropInv (f i)) 1 r = 0 := by
      have htails : ∀ i : Fin (m + 1),
          ∃ k₁ k₂ b₁ b₂ xS : ℝ, 0 ≤ xS ∧ k₁ ≤ k₂ ∧
            (∀ x < -xS, f i x = k₁ * x + b₁) ∧
            (∀ x > xS, f i x = k₂ * x + b₂) ∧
            (∀ r > xS,
              (k₂ - k₁) / 2 * (r - xS) ≤ tropCounting (tropInv (f i)) 1 r ∧
              tropCounting (tropInv (f i)) 1 r ≤ (k₂ - k₁) / 2 * r) := fun i ↦
        exists_affine_tails_of_finite_roots (hf i) (hfin i)
      intro i
      obtain ⟨k₁, k₂, b₁, b₂, xS, hxS_nn, hk₁₂, _, _, hcnt_i⟩ := htails i
      have hk_eq : k₂ = k₁ := by
        by_contra hne
        have hpos : 0 < (k₂ - k₁) / 2 := by
          have : k₁ < k₂ := lt_of_le_of_ne hk₁₂ (Ne.symm hne)
          linarith
        let r := max (R + 1) (max (xS + 1) (4 * C / ((k₂ - k₁) / 2) + 2 * xS + 1))
        have hrR : R < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hrxS : xS < r := lt_of_lt_of_le (by linarith)
          (le_trans (le_max_left _ _) (le_max_right _ _))
        have hbig : 4 * C / ((k₂ - k₁) / 2) + 2 * xS < r := lt_of_lt_of_le (by linarith)
          (le_trans (le_max_right _ _) (le_max_right _ _))
        have hlb_i : (k₂ - k₁) / 2 * (r - xS) ≤ tropCounting (tropInv (f i)) 1 r :=
          (hcnt_i r hrxS).1
        have hle_sum : tropCounting (tropInv (f i)) 1 r ≤
            ∑ j : Fin (m + 1), tropCounting (tropInv (f j)) 1 r :=
          Finset.single_le_sum (fun j _ ↦
            tropCounting_nonneg (hf.meromorphic j).tropInv ⟨le_rfl, le_rfl⟩ r) (Finset.mem_univ i)
        have hsum_le : ∑ j : Fin (m + 1), tropCounting (tropInv (f j)) 1 r ≤ C := by
          have h := hsum r hrR
          change |∑ j : Fin (m + 1), tropCounting (tropInv (f j)) 1 r - S_slope * r| ≤ C at h
          rw [← hS0, zero_mul, sub_zero] at h
          exact (abs_le.mp h).2
        have hmul : 4 * C < (k₂ - k₁) / 2 * (r - 2 * xS) := by
          have h1 : 4 * C / ((k₂ - k₁) / 2) < r - 2 * xS := by linarith
          linarith [(div_lt_iff₀ hpos).mp h1]
        have h2 : (k₂ - k₁) / 2 * (r - 2 * xS) ≤ (k₂ - k₁) / 2 * (r - xS) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
        linarith
      intro r hr
      have hr' : r ≤ max r (xS + 1) := le_max_left _ _
      have hbig_xS : xS < max r (xS + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hub : tropCounting (tropInv (f i)) 1 (max r (xS + 1)) ≤ 0 := by
        have h := (hcnt_i (max r (xS + 1)) hbig_xS).2
        rw [hk_eq, sub_self, zero_div, zero_mul] at h
        exact h
      have hmono := tropCounting_mono (hf.meromorphic i).tropInv ⟨le_rfl, le_rfl⟩ hr'
      exact le_antisymm (hmono.trans hub)
        (tropCounting_nonneg (hf.meromorphic i).tropInv ⟨le_rfl, le_rfl⟩ r)
    have hjump_zero : ∀ i : Fin (m + 1), ∀ x : ℝ, tropJump (f i) 1 x = 0 := by
      intro i x
      let r := max (R + 1) (|x| + 1)
      have hrR : R < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hx_lt : |x| < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hcnt0 : tropCounting (tropInv (f i)) 1 r = 0 := hall_zero i r hrR
      let S := ((finite_tropJump_ne_zero (hf.meromorphic i).tropInv (-r) r).toFinset ∪ {x})
      rw [tropCounting_eq_sum (hf.meromorphic i).tropInv ⟨le_rfl, le_rfl⟩ r (S := S)
        (fun y hy hlt ↦ Finset.mem_union_left _
          ((Set.Finite.mem_toFinset _).mpr ⟨⟨hy.1.le, hy.2.le⟩, 1, ⟨le_rfl, le_rfl⟩, hlt.ne⟩))]
        at hcnt0
      have hsum0 : ∑ y ∈ S.filter (fun y ↦ -r < y ∧ y < r),
          max (-tropJump (tropInv (f i)) 1 y) 0 * (r - |y|) ^ 1 = 0 := by linarith
      have hx_mem : x ∈ S.filter (fun y ↦ -r < y ∧ y < r) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_singleton_self x), abs_lt.mp hx_lt⟩
      have hterm0 : max (-tropJump (tropInv (f i)) 1 x) 0 * (r - |x|) ^ 1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦ mul_nonneg (le_max_right _ _)
          (pow_nonneg (sub_nonneg.mpr (le_of_lt (abs_lt.mpr (Finset.mem_filter.mp hy).2))) 1)).mp
          hsum0 x hx_mem
      have hrx_pos : 0 < (r - |x|) ^ 1 := pow_pos (sub_pos.mpr hx_lt) 1
      have hmax0 : max (-tropJump (tropInv (f i)) 1 x) 0 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right hrx_pos.ne'
      rw [tropInv_def, tropJump_neg, neg_neg,
        max_eq_left ((hf i).tropJump_nonneg x ⟨le_rfl, le_rfl⟩)] at hmax0
      exact hmax0
    have haff : ∀ i : Fin (m + 1), ∃ k b : ℝ, ∀ x : ℝ, f i x = k * x + b := fun i ↦ by
      have hmid : ∀ x : ℝ, rightPoly (f i) x = rightPoly (f i) 0 := by
        have hloc : IsLocallyConstant (fun x : ℝ ↦ rightPoly (f i) x) := by
          rw [IsLocallyConstant.iff_eventually_eq]
          intro z
          obtain ⟨δR, hδR, hR⟩ := exists_eqOn_rightPoly (hf.meromorphic i) z
          obtain ⟨δL, hδL, hL⟩ := exists_eqOn_leftPoly (hf.meromorphic i) z
          have hRL : rightPoly (f i) z = leftPoly (f i) z :=
            rightPoly_eq_leftPoly_of_tropJump_one_eq_zero (hf.meromorphic i) (hjump_zero i z)
          filter_upwards [Metric.ball_mem_nhds z (lt_min hδR hδL)] with w hw
          have hw_dist : |w - z| < min δR δL := by simpa [Real.dist_eq] using hw
          rcases le_or_gt z w with hzw | hwz
          · exact rightPoly_eq_of_eqOn (δ := z + δR - w)
              (by linarith [(abs_lt.mp hw_dist).2, min_le_left δR δL]) fun t ht ↦
              hR ⟨by linarith [ht.1], by linarith [ht.2]⟩
          · rw [hRL]
            exact rightPoly_eq_of_eqOn (δ := z - w) (by linarith) fun t ht ↦
              hL ⟨by linarith [(abs_lt.mp hw_dist).1, min_le_right δR δL, ht.1], by linarith [ht.2]⟩
        intro x
        exact IsLocallyConstant.apply_eq_of_isPreconnected hloc isPreconnected_univ
          (Set.mem_univ x) (Set.mem_univ 0)
      let P := rightPoly (f i) 0
      have hdP : P.natDegree ≤ 1 := rightPoly_natDegree_le (hf.meromorphic i) 0
      refine ⟨P.coeff 1, P.coeff 0, fun x ↦ ?_⟩
      rw [← rightPoly_eval (hf.meromorphic i) x, hmid x]
      change P.eval x = P.coeff 1 * x + P.coeff 0
      conv_lhs => rw [poly_eq_linear_of_natDegree_le_one hdP]
      simp
    choose ka ba hka using haff
    let bCas : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (ka i * ((π i : ℕ) : ℝ) + ba i))
    have hCas_aff : ∀ x : ℝ, tropCasoratian f x = (∑ i : Fin (m + 1), ka i) * x + bCas := fun x ↦ by
      have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
          (∑ i : Fin (m + 1), tropShift (f i) ((π i : ℕ) : ℝ) x) =
            (∑ i : Fin (m + 1), ka i) * x +
              ∑ i : Fin (m + 1), (ka i * ((π i : ℕ) : ℝ) + ba i) := fun π ↦ by
        have h1 : ∀ i : Fin (m + 1),
            tropShift (f i) ((π i : ℕ) : ℝ) x = ka i * x + (ka i * ((π i : ℕ) : ℝ) + ba i) := by
          intro i; rw [tropShift_apply, hka i]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
      refine le_antisymm ?_ ?_
      · rw [tropCasoratian_le_iff]
        intro π; rw [hterm π]; gcongr
        exact Finset.le_sup'
          (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (ka i * ((σ i : ℕ) : ℝ) + ba i))
          (Finset.mem_univ π)
      · obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin (m + 1)) ↦ ∑ i : Fin (m + 1), (ka i * ((σ i : ℕ) : ℝ) + ba i))
        dsimp only [bCas]
        rw [hπ, ← hterm π]; exact le_tropCasoratian f π x
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Filter.eventually_gt_atTop (max R 0)] with r hr
    have hrR : R < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hcas0 : tropCounting (tropInv (tropCasoratian f)) 1 r = 0 := by
      have hj := sum_tropCounting_tropInv_of_entire (tropCasoratian_entire_one hf) hr0
      rw [Finset.Icc_self, Finset.sum_singleton] at hj
      rw [hj, hCas_aff r, hCas_aff (-r), hCas_aff 0]
      ring
    have hsum0 : ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hall_zero i r hrR
    simp [hcas0, hsum0]
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let R₁ : ℝ := max (R + 1) (max (2 * C / S_slope + 1) (4 * C / (ε * S_slope) + 1))
    filter_upwards [Filter.eventually_gt_atTop R₁] with r hr
    have hrR : R < r := by
      have h1 : R + 1 ≤ R₁ := le_max_left _ _
      linarith
    have hr1 : 2 * C / S_slope < r := by
      have h1 : 2 * C / S_slope + 1 ≤ R₁ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hr2 : 4 * C / (ε * S_slope) < r := by
      have h1 : 4 * C / (ε * S_slope) + 1 ≤ R₁ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hdiff : |tropCounting (tropInv (tropCasoratian f)) 1 r -
        ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r| ≤ 2 * C := by
      have h1 := hcas r hrR
      have h2 := hsum r hrR
      have htri := abs_sub_le (tropCounting (tropInv (tropCasoratian f)) 1 r)
        (S_slope * r) (∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r)
      rw [abs_sub_comm (S_slope * r)] at htri
      linarith
    have hsum_lb : S_slope / 2 * r ≤ ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r := by
      have h2 := (abs_le.mp (hsum r hrR)).1
      have hCr : 2 * C < S_slope * r := by linarith [(div_lt_iff₀ hSpos).mp hr1]
      linarith
    have h2C_le : 2 * C ≤ ε * (S_slope / 2 * r) := by
      have h4C : 4 * C < (ε * S_slope) * r := by linarith [(div_lt_iff₀ (mul_pos hε hSpos)).mp hr2]
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), tropCounting (tropInv (f i)) 1 r :=
      Finset.sum_nonneg fun i _ ↦
        tropCounting_nonneg (hf.meromorphic i).tropInv ⟨le_rfl, le_rfl⟩ r
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    exact le_trans hdiff (le_trans h2C_le (mul_le_mul_of_nonneg_left hsum_lb hε.le))

end Papers.arxiv_2602_03500
