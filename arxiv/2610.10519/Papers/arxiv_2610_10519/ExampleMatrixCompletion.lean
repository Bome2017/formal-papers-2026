module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/


public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2610_10519.ConditionalSupportBound

/-!
# Proposition 4.7: Memorization Lower Bound for Factorized Matrix Completion

This module formalizes Proposition 4.7 (`\label{prop:factorized-matrix-completion}`,
`section_examples-disc.tex` lines 150–208, `appendix_example_proofs.tex` lines 206–305) of Radić,
Singhal, and Sanyal, *Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`).

## Main declarations

* `Papers.«arxiv-2610.10519».norm_eq_sInf_factorized`: factorized norm identity
  $\inf_{u v = x} \frac{1}{2}(u^2 + \|v\|_2^2) = \|x\|_2$.
* `Papers.«arxiv-2610.10519».IsMinNormRowInterpolant` and
  `Papers.«arxiv-2610.10519».factorizedMatrixLearner`: minimum-$\ell_2$-norm row-wise affine
  matrix-completion learner.
* `Papers.«arxiv-2610.10519».factorizedMatrixCompletion_memorization_lb` and
  `Papers.«arxiv-2610.10519».factorizedMatrixCompletion_memorization_lb_deterministic`:
  permutation-entropy memorization lower bound together with $I(M; S)_{\mathrm{bare}} = 0$.

## Source correspondence

* `section_examples-disc.tex`:
  - `\label{prop:factorized-matrix-completion}` (Proposition 4.7, lines 150–208).
* `appendix_example_proofs.tex`:
  - Proof of Proposition 4.7 (lines 206–305).

## Formalization notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open InformationTheory
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2610_10519

/-- Scoped measurable space instance on `Equiv.Perm (Fin n)`. -/
scoped instance instMeasurableSpacePermFin (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Scoped discrete measurable space instance on `Equiv.Perm (Fin n)`. -/
scoped instance instDiscreteMeasurableSpacePermFin (n : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-! ### 5. Proposition 4.7 — Row-wise factorized affine matrix completion
(`\label{prop:factorized-matrix-completion}`) -/

section FactorizedMatrixCompletion

/-- **Factorized norm identity (`section_examples-disc.tex` lines 171–176)**:
for any vector $x \in \mathbb{R}^r$ (`Fin r → ℝ`),
$$\inf\Bigl\{\frac{1}{2}\Bigl(u^2 + \sum_{\ell} v_\ell^2\Bigr) \;\Big|\;
u \in \mathbb{R},\; v \in \mathbb{R}^r,\; u \cdot v = x\Bigr\} = \sqrt{\sum_{\ell} x_\ell^2}.$$ -/
theorem norm_eq_sInf_factorized {r : ℕ} (x : Fin r → ℝ) :
    sInf {val : ℝ | ∃ (u : ℝ) (v : Fin r → ℝ),
      (∀ ℓ : Fin r, u * v ℓ = x ℓ) ∧
      val = (1 / 2 : ℝ) * (u ^ 2 + ∑ ℓ : Fin r, (v ℓ) ^ 2)} =
    Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) := by
  let S_set := {val : ℝ | ∃ (u : ℝ) (v : Fin r → ℝ),
    (∀ ℓ : Fin r, u * v ℓ = x ℓ) ∧
    val = (1 / 2 : ℝ) * (u ^ 2 + ∑ ℓ : Fin r, (v ℓ) ^ 2)}
  have hlb : ∀ val ∈ S_set, Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) ≤ val := by
    rintro val ⟨u, v, huv, rfl⟩
    have hsum_x : ∑ ℓ : Fin r, (x ℓ) ^ 2 = u ^ 2 * ∑ ℓ : Fin r, (v ℓ) ^ 2 := by
      simp_rw [← huv, mul_pow, ← Finset.mul_sum]
    rw [hsum_x, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
    have hsqrt_nn : 0 ≤ Real.sqrt (∑ ℓ : Fin r, (v ℓ) ^ 2) := Real.sqrt_nonneg _
    have hsq_v : (Real.sqrt (∑ ℓ : Fin r, (v ℓ) ^ 2)) ^ 2 = ∑ ℓ : Fin r, (v ℓ) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [sq_nonneg (|u| - Real.sqrt (∑ ℓ : Fin r, (v ℓ) ^ 2)), sq_abs u]
  refine le_antisymm ?_ (le_csInf ?_ hlb)
  · -- Attainment witness
    let nx := Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2)
    by_cases hnx : nx = 0
    · have hx0 : ∀ ℓ : Fin r, x ℓ = 0 := by
        have hsum0 : ∑ ℓ : Fin r, (x ℓ) ^ 2 = 0 := by
          have := congrArg (· ^ 2) hnx
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), zero_pow (by decide)] at this
          exact this
        intro ℓ
        exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
          hsum0 ℓ (Finset.mem_univ ℓ))
      have hmem : (0 : ℝ) ∈ S_set := ⟨0, fun _ ↦ 0, fun ℓ ↦ by simp [hx0 ℓ], by simp⟩
      rw [show Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) = 0 from hnx]
      exact csInf_le ⟨0, fun val hval ↦ (Real.sqrt_nonneg _).trans (hlb val hval)⟩ hmem
    · have hnx_pos : 0 < nx := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnx)
      let u := Real.sqrt nx
      let v : Fin r → ℝ := fun ℓ ↦ x ℓ / u
      have hu_pos : 0 < u := Real.sqrt_pos.2 hnx_pos
      have hu_sq : u ^ 2 = nx := Real.sq_sqrt hnx_pos.le
      have hmem : nx ∈ S_set := by
        refine ⟨u, v, fun ℓ ↦ mul_div_cancel₀ _ hu_pos.ne', ?_⟩
        dsimp [v]
        simp_rw [div_pow, ← Finset.sum_div, hu_sq]
        have hnx_sq : ∑ ℓ : Fin r, (x ℓ) ^ 2 = nx ^ 2 :=
          (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
        rw [hnx_sq]
        field_simp; ring
      exact csInf_le ⟨0, fun val hval ↦ (Real.sqrt_nonneg _).trans (hlb val hval)⟩ hmem
  · by_cases hnx : Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) = 0
    · have hx0 : ∀ ℓ : Fin r, x ℓ = 0 := by
        have hsum0 : ∑ ℓ : Fin r, (x ℓ) ^ 2 = 0 := by
          have := congrArg (· ^ 2) hnx
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), zero_pow (by decide)] at this
          exact this
        intro ℓ
        exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
          hsum0 ℓ (Finset.mem_univ ℓ))
      exact ⟨0, 0, fun _ ↦ 0, fun ℓ ↦ by simp [hx0 ℓ], by simp⟩
    · have hnx_pos : 0 < Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnx)
      let u := Real.sqrt (Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2))
      exact ⟨_, u, fun ℓ ↦ x ℓ / u, fun ℓ ↦ mul_div_cancel₀ _ (Real.sqrt_pos.2 hnx_pos).ne', rfl⟩

/-- Minimum-$\ell_2$-norm row-wise interpolating matrix (`section_examples-disc.tex` lines 167–176):
$X \in \mathbb{R}^{r \times r}$ satisfies all affine constraints $(i, a, y) \in D$
($\sum_{\ell} a_\ell X_{i, \ell} = y$) and minimizes $\sum_{i=1}^r \|X_i\|_2$ among all
interpolating matrices. -/
def IsMinNormRowInterpolant {r : ℕ}
    (D : Multiset (Fin r × (Fin r → ℝ) × ℝ))
    (X : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  (∀ p ∈ D, ∑ ℓ : Fin r, p.2.1 ℓ * X p.1 ℓ = p.2.2) ∧
    ∀ X' : Matrix (Fin r) (Fin r) ℝ,
      (∀ p ∈ D, ∑ ℓ : Fin r, p.2.1 ℓ * X' p.1 ℓ = p.2.2) →
      ∑ i : Fin r, Real.sqrt (∑ ℓ : Fin r, (X i ℓ) ^ 2) ≤
        ∑ i : Fin r, Real.sqrt (∑ ℓ : Fin r, (X' i ℓ) ^ 2)

/-- Canonical minimum-$\ell_2$-norm row-wise matrix completion learner returning the unique
minimum-norm interpolating matrix when consistent and `0` otherwise. -/
noncomputable def factorizedMatrixLearner (r : ℕ)
    (D : Multiset (Fin r × (Fin r → ℝ) × ℝ)) : Matrix (Fin r) (Fin r) ℝ := by
  classical
  exact if h : ∃ X : Matrix (Fin r) (Fin r) ℝ, IsMinNormRowInterpolant D X then
    Classical.choose h
  else 0

/-- Helper: Cauchy-Schwarz row uniqueness when $\sum_\ell x_\ell = r$ and $\|x\|_2 \le \sqrt{r}$:
every $\ell_2$-norm minimizer equals $\mathbf{1}_r$. -/
private lemma minNorm_row_full_unique {r : ℕ} (x : Fin r → ℝ)
    (hsum : ∑ ℓ : Fin r, x ℓ = (r : ℝ))
    (hmin : Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) ≤ Real.sqrt (r : ℝ)) :
    x = fun _ ↦ 1 := by
  have hsq : ∑ ℓ : Fin r, (x ℓ) ^ 2 ≤ (r : ℝ) := by
    have h1 := Real.sqrt_le_sqrt_iff (Nat.cast_nonneg r) |>.1 hmin
    exact h1
  have hsum_sq : ∑ ℓ : Fin r, (x ℓ - 1) ^ 2 ≤ 0 := by
    have hexp : ∑ ℓ : Fin r, (x ℓ - 1) ^ 2 =
        (∑ ℓ : Fin r, (x ℓ) ^ 2) - 2 * (∑ ℓ : Fin r, x ℓ) + (r : ℝ) := by
      have h1 : ∀ ℓ : Fin r, (x ℓ - 1) ^ 2 = (x ℓ) ^ 2 - 2 * x ℓ + 1 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
    (le_antisymm hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  ext ℓ
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hzero ℓ (Finset.mem_univ ℓ)))

/-- Helper: row uniqueness when only $x_c = 1$ is constrained:
every $\ell_2$-norm minimizer equals the standard basis row $e_c$. -/
private lemma minNorm_row_deleted_unique {r : ℕ} (c : Fin r) (x : Fin r → ℝ)
    (hc : x c = 1) (hmin : Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) ≤ 1) :
    x = Pi.single c 1 := by
  have hsq : ∑ ℓ : Fin r, (x ℓ) ^ 2 ≤ 1 := by
    have h1 : Real.sqrt (∑ ℓ : Fin r, (x ℓ) ^ 2) ≤ Real.sqrt 1 := by simpa using hmin
    exact (Real.sqrt_le_sqrt_iff zero_le_one).1 h1
  have hsplit := Finset.add_sum_erase Finset.univ (fun ℓ : Fin r ↦ (x ℓ) ^ 2) (Finset.mem_univ c)
  rw [hc, one_pow] at hsplit
  have herase_le : ∑ ℓ ∈ Finset.univ.erase c, (x ℓ) ^ 2 ≤ 0 := by linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
    (le_antisymm herase_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  ext ℓ
  by_cases hℓ : ℓ = c
  · subst hℓ; simp [hc]
  · simp only [Pi.single_apply, hℓ, ↓reduceIte]
    exact sq_eq_zero_iff.1 (hzero ℓ (Finset.mem_erase.2 ⟨hℓ, Finset.mem_univ ℓ⟩))

private lemma sum_piSingle_mul {r : ℕ} (c : Fin r) (f : Fin r → ℝ) :
    ∑ ℓ : Fin r, (Pi.single c (1 : ℝ) : Fin r → ℝ) ℓ * f ℓ = f c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro ℓ _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

private lemma measurable_of_finite_domain {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (f ⁻¹' s).toFinite.measurableSet

private lemma equivFinOfCardEq_val_congr {α : Type*} {s t : Finset α} {n : ℕ}
    (hst : s = t) (hs : s.card = n) (ht : t.card = n) (c : Fin n) :
    ((s.equivFinOfCardEq hs).symm c : α) = ((t.equivFinOfCardEq ht).symm c : α) := by
  subst hst; rfl

private lemma condEntropyRVReal_eq_of_factors {Ω X Y Z : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z)
    (hVW : ∃ g : Z → Y, V = g ∘ W) (hWV : ∃ h : Y → Z, W = h ∘ V) :
    condEntropyRVReal U V P = condEntropyRVReal U W P := by
  obtain ⟨g, rfl⟩ := hVW
  obtain ⟨h, hw⟩ := hWV
  have h1 : condEntropyRVReal U W P ≤ condEntropyRVReal U (g ∘ W) P :=
    condEntropyRVReal_le_comp_right
      (hU := (measurable_of_finite_domain U).aemeasurable)
      (hV := (measurable_of_finite_domain W).aemeasurable)
      (measurable_of_finite_domain g)
  have h2 : condEntropyRVReal U (g ∘ W) P ≤ condEntropyRVReal U (h ∘ (g ∘ W)) P :=
    condEntropyRVReal_le_comp_right
      (hU := (measurable_of_finite_domain U).aemeasurable)
      (hV := (measurable_of_finite_domain (g ∘ W)).aemeasurable)
      (measurable_of_finite_domain h)
  rw [← hw] at h2
  exact le_antisymm h2 h1

private def mcRowSumMeas (r_star : ℕ) : Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
  fun i ↦ (i, fun _ ↦ 1, (r_star : ℝ))

private def mcCoordMeas (r_star : ℕ) :
    Fin r_star → Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
  fun i c ↦ (i, Pi.single c 1, 1)

private def mcDummyMeas (r_star : ℕ) (hr : 0 < r_star) :
    Fin r_star × (Fin r_star → ℝ) × ℝ :=
  (⟨0, hr⟩, fun _ ↦ 0, 0)

private def mcSampleOf (r_star m n : ℕ) (hr : 0 < r_star) :
    Equiv.Perm (Fin r_star) → Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) :=
  fun σ ↦
    ((Finset.univ : Finset (Fin r_star)).val.bind fun i ↦
      Multiset.replicate m (mcRowSumMeas r_star i) + {mcCoordMeas r_star i (σ i)}) +
    Multiset.replicate (n - r_star * (m + 1)) (mcDummyMeas r_star hr)

private def mcReqOf (r_star m : ℕ) :
    Fin r_star → Equiv.Perm (Fin r_star) → Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) :=
  fun i _ ↦ Multiset.replicate m (mcRowSumMeas r_star i)

private def mcDelMat (r_star : ℕ) :
    Fin r_star → Fin r_star → Matrix (Fin r_star) (Fin r_star) ℝ :=
  fun i c j ℓ ↦ if j = i then (Pi.single c (1 : ℝ) : Fin r_star → ℝ) ℓ else 1

private lemma mcDelMat_inj (r_star : ℕ) (i : Fin r_star) :
    Function.Injective (mcDelMat r_star i) := by
  intro c₁ c₂ h
  have hev := congrFun (congrFun h i) c₁
  dsimp [mcDelMat] at hev
  simp only [↓reduceIte, Pi.single_apply] at hev
  by_contra hne
  rw [ite_eq_right hne] at hev
  norm_num at hev

private lemma mcSampleOf_card {r_star m n : ℕ} (hr : 0 < r_star) (hrn : r_star * (m + 1) ≤ n)
    (σ : Equiv.Perm (Fin r_star)) :
    (mcSampleOf r_star m n hr σ).card = n := by
  dsimp [mcSampleOf]
  rw [Multiset.card_add, Multiset.card_bind, Finset.sum_map_val]
  dsimp only [Function.comp_apply]
  have hrow_c : ∀ i : Fin r_star,
      (Multiset.replicate m (mcRowSumMeas r_star i) +
        {mcCoordMeas r_star i (σ i)}).card = m + 1 := fun i ↦ by
    rw [Multiset.card_add, Multiset.card_replicate]
    rfl
  simp_rw [hrow_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Multiset.card_replicate]
  exact Nat.add_sub_of_le hrn

private lemma mcReqOf_le_mcSampleOf {r_star m n : ℕ} (hr : 0 < r_star)
    (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)) :
    mcReqOf r_star m i σ ≤ mcSampleOf r_star m n hr σ := by
  dsimp [mcReqOf, mcSampleOf]
  refine le_add_of_le_left ?_
  rw [Multiset.le_iff_count]
  intro x
  rw [Multiset.count_bind, Finset.sum_map_val]
  by_cases hx : x = mcRowSumMeas r_star i
  · subst hx
    have hle1 : Multiset.count (mcRowSumMeas r_star i)
          (Multiset.replicate m (mcRowSumMeas r_star i)) ≤
        Multiset.count (mcRowSumMeas r_star i)
          (Multiset.replicate m (mcRowSumMeas r_star i) +
            {mcCoordMeas r_star i (σ i)}) :=
      Multiset.count_le_of_le _ (le_add_right le_rfl)
    have hle2 : Multiset.count (mcRowSumMeas r_star i)
          (Multiset.replicate m (mcRowSumMeas r_star i) +
            {mcCoordMeas r_star i (σ i)}) ≤
        ∑ j : Fin r_star, Multiset.count (mcRowSumMeas r_star i)
          (Multiset.replicate m (mcRowSumMeas r_star j) +
            {mcCoordMeas r_star j (σ j)}) :=
      Finset.single_le_sum (f := fun j : Fin r_star ↦
        Multiset.count (mcRowSumMeas r_star i)
          (Multiset.replicate m (mcRowSumMeas r_star j) +
            {mcCoordMeas r_star j (σ j)}))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact hle1.trans hle2
  · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hx)]
    exact Nat.zero_le _

private lemma factorizedMatrixLearner_mcSampleOf {r_star m n : ℕ} (hr_ge2 : 2 ≤ r_star)
    (hm : 1 ≤ m) (σ : Equiv.Perm (Fin r_star)) :
    let hr : 0 < r_star := by omega
    factorizedMatrixLearner r_star (mcSampleOf r_star m n hr σ) = (fun _ _ ↦ 1) ∧
      IsMinNormRowInterpolant (mcSampleOf r_star m n hr σ) (fun _ _ ↦ 1) := by
  intro hr
  classical
  let allOnes : Matrix (Fin r_star) (Fin r_star) ℝ := fun _ _ ↦ 1
  have hunique : IsMinNormRowInterpolant (mcSampleOf r_star m n hr σ) allOnes ∧
      ∀ X', IsMinNormRowInterpolant (mcSampleOf r_star m n hr σ) X' → X' = allOnes := by
    have hall_feas : ∀ p ∈ mcSampleOf r_star m n hr σ,
        ∑ ℓ : Fin r_star, p.2.1 ℓ * allOnes p.1 ℓ = p.2.2 := by
      intro p hp
      dsimp [mcSampleOf] at hp
      simp only [Multiset.mem_add, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
        true_and, Multiset.mem_singleton, Multiset.mem_replicate] at hp
      rcases hp with ⟨i, hi⟩ | ⟨_, rfl⟩
      · rcases hi with ⟨_, rfl⟩ | rfl
        · simp [mcRowSumMeas, allOnes]
        · dsimp [mcCoordMeas, allOnes]
          simp
      · simp [mcDummyMeas, allOnes]
    refine ⟨⟨hall_feas, fun X' hX'_feas ↦ ?_⟩, fun X' hX' ↦ ?_⟩
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsum_i : ∑ ℓ : Fin r_star, X' i ℓ = (r_star : ℝ) := by
        have h := hX'_feas (mcRowSumMeas r_star i) (by
          dsimp [mcSampleOf]
          refine Multiset.mem_add.2 (Or.inl (Multiset.mem_bind.2 ⟨i, Finset.mem_univ i, ?_⟩))
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)))
        simpa [mcRowSumMeas] using h
      have hsq : (r_star : ℝ) ≤ ∑ ℓ : Fin r_star, (X' i ℓ) ^ 2 := by
        have h1 : ∀ ℓ : Fin r_star, 2 * X' i ℓ - 1 ≤ (X' i ℓ) ^ 2 := fun ℓ ↦ by
          nlinarith [sq_nonneg (X' i ℓ - 1)]
        have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ h1 ℓ
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_i, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
        linarith
      have hrow_ones : ∑ ℓ : Fin r_star, (allOnes i ℓ) ^ 2 = (r_star : ℝ) := by
        simp [allOnes]
      rw [hrow_ones]
      exact Real.sqrt_le_sqrt hsq
    · obtain ⟨hX'_feas, hX'_min⟩ := hX'
      ext i
      have hsum_i : ∑ ℓ : Fin r_star, X' i ℓ = (r_star : ℝ) := by
        have h := hX'_feas (mcRowSumMeas r_star i) (by
          dsimp [mcSampleOf]
          refine Multiset.mem_add.2 (Or.inl (Multiset.mem_bind.2 ⟨i, Finset.mem_univ i, ?_⟩))
          exact Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)))
        simpa [mcRowSumMeas] using h
      have hmin_sum := hX'_min allOnes hall_feas
      have hrow_ge : ∀ j : Fin r_star, Real.sqrt (r_star : ℝ) ≤
          Real.sqrt (∑ ℓ : Fin r_star, (X' j ℓ) ^ 2) := by
        intro j
        have hsum_j : ∑ ℓ : Fin r_star, X' j ℓ = (r_star : ℝ) := by
          have h := hX'_feas (mcRowSumMeas r_star j) (by
            dsimp [mcSampleOf]
            refine Multiset.mem_add.2 (Or.inl (Multiset.mem_bind.2 ⟨j, Finset.mem_univ j, ?_⟩))
            exact Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)))
          simpa [mcRowSumMeas] using h
        have hsq : (r_star : ℝ) ≤ ∑ ℓ : Fin r_star, (X' j ℓ) ^ 2 := by
          have h1 : ∀ ℓ : Fin r_star, 2 * X' j ℓ - 1 ≤ (X' j ℓ) ^ 2 := fun ℓ ↦ by
            nlinarith [sq_nonneg (X' j ℓ - 1)]
          have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ h1 ℓ
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_j, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
          linarith
        exact Real.sqrt_le_sqrt hsq
      have hrow_le : Real.sqrt (∑ ℓ : Fin r_star, (X' i ℓ) ^ 2) ≤ Real.sqrt (r_star : ℝ) := by
        have hones_sum : ∑ j : Fin r_star, Real.sqrt (∑ ℓ : Fin r_star, (allOnes j ℓ) ^ 2) =
            ∑ _j : Fin r_star, Real.sqrt (r_star : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [allOnes]
        rw [hones_sum] at hmin_sum
        by_contra hgt
        push Not at hgt
        have hstrict := Finset.sum_lt_sum (fun j _ ↦ hrow_ge j) ⟨i, Finset.mem_univ i, hgt⟩
        linarith
      exact congrFun (minNorm_row_full_unique (X' i) hsum_i hrow_le) _
  refine ⟨?_, hunique.1⟩
  dsimp [factorizedMatrixLearner]
  rw [dite_eq_left ⟨allOnes, hunique.1⟩]
  exact hunique.2 _
    (Classical.choose_spec (⟨allOnes, hunique.1⟩ : ∃ X, IsMinNormRowInterpolant _ X))

private lemma factorizedMatrixLearner_retained_mcSampleOf {r_star m n : ℕ} (hr_ge2 : 2 ≤ r_star)
    (hm : 1 ≤ m) (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)) :
    let hr : 0 < r_star := by omega
    factorizedMatrixLearner r_star
      (retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ)) =
      mcDelMat r_star i (σ i) := by
  intro hr
  classical
  have hmem_ret : ∀ p : Fin r_star × (Fin r_star → ℝ) × ℝ,
      p ∈ retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ) ↔
        (∃ j : Fin r_star, j ≠ i ∧ p = mcRowSumMeas r_star j) ∨
        (∃ j : Fin r_star, p = mcCoordMeas r_star j (σ j)) ∨
        (0 < n - r_star * (m + 1) ∧ p = mcDummyMeas r_star hr) := by
    intro p
    rw [retainedDataset_eq_sub]
    dsimp [mcSampleOf, mcReqOf]
    rw [← Multiset.count_pos, Multiset.count_sub]
    have hcnt_req : Multiset.count p (Multiset.replicate m (mcRowSumMeas r_star i)) =
        if p = mcRowSumMeas r_star i then m else 0 := by
      rw [Multiset.count_replicate]
      by_cases hp : p = mcRowSumMeas r_star i <;> simp [hp, eq_comm]
    have hcnt_samp : Multiset.count p (((Finset.univ : Finset (Fin r_star)).val.bind fun j ↦
          Multiset.replicate m (mcRowSumMeas r_star j) + {mcCoordMeas r_star j (σ j)}) +
        Multiset.replicate (n - r_star * (m + 1)) (mcDummyMeas r_star hr)) =
        (∑ j : Fin r_star, ((if p = mcRowSumMeas r_star j then m else 0) +
          (if p = mcCoordMeas r_star j (σ j) then 1 else 0))) +
        (if p = mcDummyMeas r_star hr then n - r_star * (m + 1) else 0) := by
      rw [Multiset.count_add, Multiset.count_bind, Finset.sum_map_val]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_singleton]
        by_cases h1 : p = mcRowSumMeas r_star j <;>
          by_cases h2 : p = mcCoordMeas r_star j (σ j) <;>
          simp [h1, h2, eq_comm]
      · rw [Multiset.count_replicate]
        by_cases hp : p = mcDummyMeas r_star hr <;> simp [hp, eq_comm]
    rw [hcnt_req, hcnt_samp]
    have hne_rc : ∀ j₁ j₂ c, mcRowSumMeas r_star j₁ ≠ mcCoordMeas r_star j₂ c :=
      fun j₁ j₂ c h ↦ by
        have hv := congrArg (fun q : Fin r_star × (Fin r_star → ℝ) × ℝ ↦ q.2.2) h
        dsimp [mcRowSumMeas, mcCoordMeas] at hv
        have : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr_ge2
        linarith
    have hne_rd : ∀ j, mcRowSumMeas r_star j ≠ mcDummyMeas r_star hr := fun j h ↦ by
      have hv := congrArg (fun q : Fin r_star × (Fin r_star → ℝ) × ℝ ↦ q.2.2) h
      dsimp [mcRowSumMeas, mcDummyMeas] at hv
      have : (2 : ℝ) ≤ (r_star : ℝ) := by exact_mod_cast hr_ge2
      linarith
    have hne_cd : ∀ j c, mcCoordMeas r_star j c ≠ mcDummyMeas r_star hr := fun j c h ↦ by
      have hv := congrArg (fun q : Fin r_star × (Fin r_star → ℝ) × ℝ ↦ q.2.2) h
      dsimp [mcCoordMeas, mcDummyMeas] at hv
      linarith
    have hrow_inj : Function.Injective (mcRowSumMeas r_star) := fun j₁ j₂ h ↦
      congrArg Prod.fst h
    constructor
    · intro hpos
      by_cases hpi : p = mcRowSumMeas r_star i
      · subst hpi
        have hsum_i : ∑ j : Fin r_star,
            ((if mcRowSumMeas r_star i = mcRowSumMeas r_star j then m else 0) +
             (if mcRowSumMeas r_star i = mcCoordMeas r_star j (σ j) then 1 else 0)) = m := by
          rw [Finset.sum_eq_single i]
          · simp [hne_rc]
          · intro j _ hne; simp [hrow_inj.ne hne.symm, hne_rc]
          · intro hnot; exact absurd (Finset.mem_univ i) hnot
        simp [hsum_i, hne_rd] at hpos
      · simp only [hpi, ↓reduceIte, tsub_zero] at hpos
        by_cases hex_r : ∃ j : Fin r_star, j ≠ i ∧ p = mcRowSumMeas r_star j
        · exact Or.inl hex_r
        · push Not at hex_r
          have h0_r : ∀ j : Fin r_star, (if p = mcRowSumMeas r_star j then m else 0) = 0 :=
            fun j ↦ by
              by_cases hj : j = i
              · subst hj; simp [hpi]
              · simp [hex_r j hj]
          simp_rw [h0_r, zero_add] at hpos
          by_cases hex_c : ∃ j : Fin r_star, p = mcCoordMeas r_star j (σ j)
          · exact Or.inr (Or.inl hex_c)
          · push Not at hex_c
            have h0_c : ∀ j : Fin r_star,
                (if p = mcCoordMeas r_star j (σ j) then 1 else 0) = 0 := fun j ↦ by
              simp [hex_c j]
            simp_rw [h0_c, Finset.sum_const_zero, zero_add] at hpos
            by_cases hpd : p = mcDummyMeas r_star hr
            · subst hpd; simp only [↓reduceIte] at hpos; exact Or.inr (Or.inr ⟨hpos, rfl⟩)
            · simp [hpd] at hpos
    · rintro (⟨j, hji, rfl⟩ | ⟨j, rfl⟩ | ⟨hpos_d, rfl⟩)
      · have hne : mcRowSumMeas r_star j ≠ mcRowSumMeas r_star i := hrow_inj.ne hji
        rw [ite_eq_right hne, tsub_zero]
        have hle : m ≤ ∑ j' : Fin r_star,
            ((if mcRowSumMeas r_star j = mcRowSumMeas r_star j' then m else 0) +
             (if mcRowSumMeas r_star j = mcCoordMeas r_star j' (σ j') then 1 else 0)) := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
          simp
        omega
      · rw [ite_eq_right (hne_rc i j (σ j)).symm, tsub_zero]
        have hle : 1 ≤ ∑ j' : Fin r_star,
            ((if mcCoordMeas r_star j (σ j) = mcRowSumMeas r_star j' then m else 0) +
             (if mcCoordMeas r_star j (σ j) = mcCoordMeas r_star j' (σ j') then 1 else 0)) := by
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
          simp
        omega
      · rw [ite_eq_right (hne_rd i).symm, tsub_zero, ite_eq_left rfl]
        omega
  have hunique :
      IsMinNormRowInterpolant
          (retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ))
          (mcDelMat r_star i (σ i)) ∧
        ∀ X', IsMinNormRowInterpolant
            (retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ)) X' →
          X' = mcDelMat r_star i (σ i) := by
    have hdel_feas :
        ∀ p ∈ retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ),
          ∑ ℓ : Fin r_star, p.2.1 ℓ * mcDelMat r_star i (σ i) p.1 ℓ = p.2.2 := by
      intro p hp
      rcases (hmem_ret p).1 hp with ⟨j, hji, rfl⟩ | ⟨j, rfl⟩ | ⟨_, rfl⟩
      · simp [mcRowSumMeas, mcDelMat, hji]
      · by_cases hji : j = i
        · subst hji
          dsimp [mcCoordMeas, mcDelMat]
          simp only [↓reduceIte]
          exact (sum_piSingle_mul (σ j) (Pi.single (σ j) (1 : ℝ))).trans
            (Pi.single_eq_same _ _)
        · dsimp [mcCoordMeas, mcDelMat]
          simp only [ite_eq_right hji]
          exact sum_piSingle_mul (σ j) (fun _ ↦ 1)
      · simp [mcDummyMeas]
    have hdel_row_norm : ∀ j : Fin r_star,
        Real.sqrt (∑ ℓ : Fin r_star, (mcDelMat r_star i (σ i) j ℓ) ^ 2) =
          if j = i then 1 else Real.sqrt (r_star : ℝ) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have hsum1 : ∑ ℓ : Fin r_star, (mcDelMat r_star j (σ j) j ℓ) ^ 2 = 1 := by
          rw [Finset.sum_eq_single (σ j)]
          · simp [mcDelMat]
          · intro ℓ _ hne; simp [mcDelMat, hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        simp [hsum1]
      · simp [mcDelMat, hji]
    have hX_row_lb : ∀ (X' : Matrix (Fin r_star) (Fin r_star) ℝ)
        (hX' : ∀ p ∈ retainedDataset (mcSampleOf r_star m n hr σ) (mcReqOf r_star m i σ),
          ∑ ℓ : Fin r_star, p.2.1 ℓ * X' p.1 ℓ = p.2.2) (j : Fin r_star),
        (if j = i then 1 else Real.sqrt (r_star : ℝ)) ≤
          Real.sqrt (∑ ℓ : Fin r_star, (X' j ℓ) ^ 2) := by
      intro X' hX' j
      have hc_j : X' j (σ j) = 1 := by
        have h := hX' (mcCoordMeas r_star j (σ j)) ((hmem_ret _).2 (Or.inr (Or.inl ⟨j, rfl⟩)))
        dsimp [mcCoordMeas] at h
        rwa [sum_piSingle_mul] at h
      by_cases hji : j = i
      · rw [ite_eq_left hji]
        have hle : (1 : ℝ) ≤ ∑ ℓ : Fin r_star, (X' j ℓ) ^ 2 := by
          have := Finset.single_le_sum (f := fun ℓ : Fin r_star ↦ (X' j ℓ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (σ j))
          rw [hc_j, one_pow] at this
          exact this
        simpa using Real.sqrt_le_sqrt hle
      · rw [ite_eq_right hji]
        have hsum_j : ∑ ℓ : Fin r_star, X' j ℓ = (r_star : ℝ) := by
          have h := hX' (mcRowSumMeas r_star j) ((hmem_ret _).2 (Or.inl ⟨j, hji, rfl⟩))
          simpa [mcRowSumMeas] using h
        have hsq : (r_star : ℝ) ≤ ∑ ℓ : Fin r_star, (X' j ℓ) ^ 2 := by
          have h1 : ∀ ℓ : Fin r_star, 2 * X' j ℓ - 1 ≤ (X' j ℓ) ^ 2 := fun ℓ ↦ by
            nlinarith [sq_nonneg (X' j ℓ - 1)]
          have h2 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ h1 ℓ
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_j, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
          linarith
        exact Real.sqrt_le_sqrt hsq
    refine ⟨⟨hdel_feas, fun X' hX'_feas ↦ ?_⟩, fun X' hX' ↦ ?_⟩
    · simp_rw [hdel_row_norm]
      exact Finset.sum_le_sum fun j _ ↦ hX_row_lb X' hX'_feas j
    · obtain ⟨hX'_feas, hX'_min⟩ := hX'
      have hmin_sum := hX'_min (mcDelMat r_star i (σ i)) hdel_feas
      simp_rw [hdel_row_norm] at hmin_sum
      ext j
      have hrow_le : Real.sqrt (∑ ℓ : Fin r_star, (X' j ℓ) ^ 2) ≤
          if j = i then 1 else Real.sqrt (r_star : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hstrict := Finset.sum_lt_sum (fun k _ ↦ hX_row_lb X' hX'_feas k)
          ⟨j, Finset.mem_univ j, hgt⟩
        linarith
      have hc_j : X' j (σ j) = 1 := by
        have h := hX'_feas (mcCoordMeas r_star j (σ j)) ((hmem_ret _).2 (Or.inr (Or.inl ⟨j, rfl⟩)))
        dsimp [mcCoordMeas] at h
        rwa [sum_piSingle_mul] at h
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl] at hrow_le
        dsimp [mcDelMat]; rw [ite_eq_left rfl]
        exact congrFun (minNorm_row_deleted_unique (σ j) (X' j) hc_j hrow_le) _
      · rw [ite_eq_right hji] at hrow_le
        have hsum_j : ∑ ℓ : Fin r_star, X' j ℓ = (r_star : ℝ) := by
          have h := hX'_feas (mcRowSumMeas r_star j) ((hmem_ret _).2 (Or.inl ⟨j, hji, rfl⟩))
          simpa [mcRowSumMeas] using h
        dsimp [mcDelMat]; rw [ite_eq_right hji]
        exact congrFun (minNorm_row_full_unique (X' j) hsum_j hrow_le) _
  dsimp [factorizedMatrixLearner]
  rw [dite_eq_left ⟨mcDelMat r_star i (σ i), hunique.1⟩]
  exact hunique.2 _ (Classical.choose_spec
    (⟨mcDelMat r_star i (σ i), hunique.1⟩ : ∃ X, IsMinNormRowInterpolant _ X))

private lemma perm_condEntropy_coord_prefix (r_star : ℕ) (hr_pos : 0 < r_star) (i : Fin r_star) :
    condEntropyRVReal
      (fun σ : Equiv.Perm (Fin r_star) ↦ σ i)
      (fun σ : Equiv.Perm (Fin r_star) ↦
        (fun k : Fin i.val ↦ σ ⟨k.val, k.isLt.trans i.isLt⟩))
      (PMF.uniformFintype (Equiv.Perm (Fin r_star))).toMeasure =
      Real.log ((r_star - i.val : ℕ) : ℝ) := by
  let P₀ := (PMF.uniformFintype (Equiv.Perm (Fin r_star))).toMeasure
  let pref_i : Equiv.Perm (Fin r_star) → (Fin i.val → Fin r_star) :=
    fun σ k ↦ σ ⟨k.val, k.isLt.trans i.isLt⟩
  let q_i : ℕ := r_star - i.val
  have hq_pos : 1 ≤ q_i := by dsimp [q_i]; omega
  let remFinset : (Fin i.val → Fin r_star) → Finset (Fin r_star) :=
    fun v ↦ Finset.univ.filter fun c : Fin r_star ↦ c ∉ Set.range v
  have hrem_card : ∀ v : Fin i.val → Fin r_star,
      Function.Injective v → (remFinset v).card = q_i := by
    intro v hv
    have hcompl : remFinset v = Finset.univ \ (Finset.univ.image v) := by
      ext c; simp [remFinset]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let _ : Nonempty (Fin r_star) := ⟨⟨0, hr_pos⟩⟩
  rw [condEntropyRVReal_def, condEntropyReal_def]
  let ρ := P₀.map fun σ : Equiv.Perm (Fin r_star) ↦ (σ i, pref_i σ)
  have hρ_sing : ∀ (c : Fin r_star) (v : Fin i.val → Fin r_star),
      ρ.real {(c, v)} =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c ∧ pref_i σ = v).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ) := by
    intro c v
    dsimp [ρ, P₀]
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      (PMF.uniformFintype _).toMeasure_apply (Measurable.of_discrete (measurableSet_singleton _)),
      tsum_fintype]
    have hunif_fn :
        (⇑(PMF.uniformFintype (Equiv.Perm (Fin r_star))) : Equiv.Perm (Fin r_star) → ℝ≥0∞) =
          fun _ ↦ (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ≥0∞)⁻¹ :=
      funext fun σ ↦ PMF.uniformFintype_apply σ
    rw [hunif_fn, ENNReal.toReal_sum fun a _ ↦ by
      by_cases ha : (a i, pref_i a) = (c, v) <;> simp [ha]]
    have hite : ∀ σ : Equiv.Perm (Fin r_star),
        (((fun σ ↦ (σ i, pref_i σ)) ⁻¹' {(c, v)}).indicator
          (fun _ ↦ (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ≥0∞)⁻¹) σ).toReal =
        if σ i = c ∧ pref_i σ = v then
          ((Fintype.card (Equiv.Perm (Fin r_star)) : ℝ))⁻¹ else 0 := fun σ ↦ by
      by_cases h : σ i = c ∧ pref_i σ = v
      · have hmem : σ ∈ (fun σ ↦ (σ i, pref_i σ)) ⁻¹' {(c, v)} := Prod.ext h.1 h.2
        rw [Set.indicator_of_mem hmem]
        simp [h]
      · have hnmem : σ ∉ (fun σ ↦ (σ i, pref_i σ)) ⁻¹' {(c, v)} :=
          fun hmem ↦ h ⟨congrArg Prod.fst hmem, congrArg Prod.snd hmem⟩
        rw [Set.indicator_of_notMem hnmem]
        simp [h]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hρ_snd : ∀ v : Fin i.val → Fin r_star,
      ρ.snd.real {v} =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ pref_i σ = v).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ) := by
    intro v
    dsimp [ρ, P₀]
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton v),
      Measure.map_apply Measurable.of_discrete (measurable_snd (measurableSet_singleton v)),
      (PMF.uniformFintype _).toMeasure_apply (Measurable.of_discrete (measurable_snd
        (measurableSet_singleton v))),
      tsum_fintype]
    have hunif_fn :
        (⇑(PMF.uniformFintype (Equiv.Perm (Fin r_star))) : Equiv.Perm (Fin r_star) → ℝ≥0∞) =
          fun _ ↦ (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ≥0∞)⁻¹ :=
      funext fun σ ↦ PMF.uniformFintype_apply σ
    rw [hunif_fn, ENNReal.toReal_sum fun a _ ↦ by
      by_cases ha : pref_i a = v <;> simp [ha]]
    have hite : ∀ σ : Equiv.Perm (Fin r_star),
        (((fun σ ↦ (σ i, pref_i σ)) ⁻¹' (Prod.snd ⁻¹' {v})).indicator
          (fun _ ↦ (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ≥0∞)⁻¹) σ).toReal =
        if pref_i σ = v then
          ((Fintype.card (Equiv.Perm (Fin r_star)) : ℝ))⁻¹ else 0 := fun σ ↦ by
      by_cases h : pref_i σ = v
      · have hmem : σ ∈ (fun σ ↦ (σ i, pref_i σ)) ⁻¹' (Prod.snd ⁻¹' {v}) := h
        rw [Set.indicator_of_mem hmem]
        simp [h]
      · have hnmem : σ ∉ (fun σ ↦ (σ i, pref_i σ)) ⁻¹' (Prod.snd ⁻¹' {v}) := h
        rw [Set.indicator_of_notMem hnmem]
        simp [h]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hfiber_symm : ∀ (v : Fin i.val → Fin r_star) (c₁ c₂ : Fin r_star),
      c₁ ∈ remFinset v → c₂ ∈ remFinset v →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c₁ ∧ pref_i σ = v).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c₂ ∧ pref_i σ = v).card := by
    intro v c₁ c₂ hc₁ hc₂
    simp only [remFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range,
      not_exists] at hc₁ hc₂
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap c₁ c₂ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨?_, ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ.1]
      · funext k
        have hk_eq := congrFun hσ.2 k
        dsimp [pref_i] at hk_eq ⊢
        rw [hk_eq]
        exact Equiv.swap_apply_of_ne_of_ne (hc₁ k) (hc₂ k)
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      refine ⟨Equiv.swap c₁ c₂ * σ', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [Equiv.Perm.mul_apply, hσ'.1]
      · funext k
        have hk_eq := congrFun hσ'.2 k
        dsimp [pref_i] at hk_eq ⊢
        rw [hk_eq]
        exact Equiv.swap_apply_of_ne_of_ne (hc₁ k) (hc₂ k)
      · simp [← mul_assoc]
  have hterm_v : ∀ v : Fin i.val → Fin r_star,
      ∑ c : Fin r_star, ρ.real {(c, v)} * Real.log (ρ.snd.real {v} / ρ.real {(c, v)}) =
        ρ.snd.real {v} * Real.log (q_i : ℝ) := by
    intro v
    by_cases hv_inj : Function.Injective v
    · let c₀ : Fin r_star :=
        (remFinset v).equivFinOfCardEq (hrem_card v hv_inj) |>.symm ⟨0, hq_pos⟩
      have hc₀ : c₀ ∈ remFinset v :=
        ((remFinset v).equivFinOfCardEq (hrem_card v hv_inj) |>.symm ⟨0, hq_pos⟩).2
      have hfiber_part : (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ pref_i σ = v).card =
          q_i * (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
            σ i = c₀ ∧ pref_i σ = v).card := by
        have hbiUnion : (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ pref_i σ = v) =
            (remFinset v).biUnion fun c ↦
              Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c ∧ pref_i σ = v := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            remFinset, Set.mem_range, not_exists]
          refine ⟨fun h ↦ ⟨σ i, fun k hk ↦ ?_, rfl, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
          rw [← congrFun h k] at hk
          have hval : k.val = i.val := Fin.mk.inj (σ.injective hk)
          have hlt := k.isLt
          omega
        rw [hbiUnion, Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_filter.2
          fun σ _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))]
        have hcongr : ∀ c ∈ remFinset v,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c ∧ pref_i σ = v).card =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ σ i = c₀ ∧ pref_i σ = v).card :=
          fun c hc ↦ hfiber_symm v c c₀ hc hc₀
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hrem_card v hv_inj, smul_eq_mul]
      have houtside : ∀ c : Fin r_star, c ∉ remFinset v → ρ.real {(c, v)} = 0 := by
        intro c hc
        rw [hρ_sing]
        have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
            σ i = c ∧ pref_i σ = v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro σ _ ⟨h1, h2⟩
          apply hc
          simp only [remFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range,
            not_exists]
          intro k hk
          have hvk : σ ⟨k.val, k.isLt.trans i.isLt⟩ = v k := congrFun h2 k
          have heq : σ ⟨k.val, k.isLt.trans i.isLt⟩ = σ i := hvk.trans (hk.trans h1.symm)
          have hval : k.val = i.val := Fin.mk.inj (σ.injective heq)
          have hlt := k.isLt
          omega
        rw [hemp]
        simp
      rw [← Finset.sum_subset (Finset.subset_univ (remFinset v))
        (fun c _ hc ↦ by rw [houtside c hc, zero_mul])]
      have hinside : ∀ c ∈ remFinset v,
          ρ.real {(c, v)} * Real.log (ρ.snd.real {v} / ρ.real {(c, v)}) =
            (ρ.snd.real {v} / (q_i : ℝ)) * Real.log (q_i : ℝ) := by
        intro c hc
        have hcard_eq := hfiber_symm v c c₀ hc hc₀
        rw [hρ_sing, hρ_snd, hcard_eq, hfiber_part, Nat.cast_mul]
        by_cases h0 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
            σ i = c₀ ∧ pref_i σ = v).card : ℝ) = 0
        · rw [h0]; simp
        · have hcardP_ne : (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hq_ne : (q_i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hdiv_eq : ((q_i : ℝ) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
              σ i = c₀ ∧ pref_i σ = v).card : ℝ) / (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ)) /
              (((Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
              σ i = c₀ ∧ pref_i σ = v).card : ℝ) / (Fintype.card (Equiv.Perm (Fin r_star)) : ℝ)) =
              (q_i : ℝ) := by
            field_simp
          rw [hdiv_eq]
          field_simp
      rw [Finset.sum_congr rfl hinside, Finset.sum_const, hrem_card v hv_inj, nsmul_eq_mul]
      have hq_ne : (q_i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    · have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ pref_i σ = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ h2
        apply hv_inj
        intro k₁ k₂ hvk
        have h1 := congrFun h2 k₁
        have h2' := congrFun h2 k₂
        dsimp [pref_i] at h1 h2'
        rw [← h1, ← h2'] at hvk
        exact Fin.ext (Fin.mk.inj (σ.injective hvk))
      have hsnd0 : ρ.snd.real {v} = 0 := by rw [hρ_snd, hemp]; simp
      rw [hsnd0, zero_mul]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hsing0 : ρ.real {(c, v)} = 0 := by
        rw [hρ_sing]
        have hemp' : (Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦
            σ i = c ∧ pref_i σ = v) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro σ _ ⟨_, h2⟩
          have hmem : σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin r_star) ↦ pref_i σ = v :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
          rw [hemp] at hmem; simp at hmem
        rw [hemp']
        simp
      rw [hsing0, zero_mul]
  change ∑ v : Fin i.val → Fin r_star,
      ∑ c : Fin r_star, ρ.real {(c, v)} * Real.log (ρ.snd.real {v} / ρ.real {(c, v)}) =
    Real.log (q_i : ℝ)
  simp_rw [hterm_v, ← Finset.sum_mul]
  have hsum_snd : ∑ v : Fin i.val → Fin r_star, ρ.snd.real {v} = 1 := by
    have huniv : (Set.univ : Set (Fin i.val → Fin r_star)) =
        ((Finset.univ : Finset (Fin i.val → Fin r_star)) : Set (Fin i.val → Fin r_star)) := by
      simp
    rw [← probReal_univ (μ := ρ.snd), huniv, Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  rw [hsum_snd, one_mul]

/-- **Proposition 4.7 (`\label{prop:factorized-matrix-completion}`)**:
let $d > 4$ be the ambient number of scalar matrix entries, $m \ge 1$ be the deletion budget,
$n > 3m$ be the dataset size, and
$r_\star \coloneqq \min\{\lfloor \sqrt{d} \rfloor, \lfloor n / (m + 1) \rfloor\}$.
Then there exist a distribution $\mathcal{P}_S$ over consistent affine measurement datasets of
size $n$ and deletion requests $U_1, \dots, U_{r_\star}$ of size $m$ such that:
1. every sample in the support has size $n$ with `factorizedMatrixLearner r_star (sampleOf σ)`
   solving the minimum-$\ell_2$-norm row-wise matrix completion problem (`IsMinNormRowInterpolant`),
   and every deletion request $U_i(\sigma) \le S(\sigma)$ has size $m$;
2. every forget-only unlearning algorithm `(learn, unlearn)` over arbitrary measurable state space
   `W_mem` realizing `factorizedMatrixLearner r_star` and satisfying $(\alpha, \varepsilon)$-Rényi
   unlearning at size $n$ up to budget $m$ and empty-request utility $\eta$ obeys
   $$I(M; S) \ge \log(r_\star!) - \sum_{s = 2}^{r_\star}\bigl(h(\beta_s) + \beta_s\log(s -
   1)\bigr);$$
3. on $\mathcal{P}_S$, the bare fitted matrix $M_{\mathrm{bare}} = \mathcal{A}_{\mathrm{fac}}(S)$
   is deterministic ($\mathbf{1}_{r_\star}\mathbf{1}_{r_\star}^\top$), so
   $I(M_{\mathrm{bare}}; S) = 0$. -/
theorem factorizedMatrixCompletion_memorization_lb {d m n : ℕ} (hd : 4 < d) (hm : 1 ≤ m)
    (hn : 3 * m < n) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hη0 : 0 ≤ η)
    {W_mem : Type*} [MeasurableSpace W_mem]
    (proj : W_mem → Matrix (Fin (min (Nat.sqrt d) (n / (m + 1))))
      (Fin (min (Nat.sqrt d) (n / (m + 1)))) ℝ) (hproj : Measurable proj)
    (learn : Multiset (Fin (min (Nat.sqrt d) (n / (m + 1))) ×
      (Fin (min (Nat.sqrt d) (n / (m + 1))) → ℝ) × ℝ) → Measure W_mem)
    [∀ D, IsProbabilityMeasure (learn D)]
    (htrain_proj : ∀ D : Multiset (Fin (min (Nat.sqrt d) (n / (m + 1))) ×
      (Fin (min (Nat.sqrt d) (n / (m + 1))) → ℝ) × ℝ),
      (learn D).real (proj ⁻¹' {factorizedMatrixLearner (min (Nat.sqrt d) (n / (m + 1))) D}) = 1)
    (unlearn : Multiset (Fin (min (Nat.sqrt d) (n / (m + 1))) ×
      (Fin (min (Nat.sqrt d) (n / (m + 1))) → ℝ) × ℝ) →
      Kernel W_mem (Matrix (Fin (min (Nat.sqrt d) (n / (m + 1))))
        (Fin (min (Nat.sqrt d) (n / (m + 1)))) ℝ))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsStatefulRenyiUnlearningAtSize n m α ε learn unlearn)
    (hutil : ∀ m_mem : W_mem, (unlearn 0 m_mem).real {w' | w' ≠ proj m_mem} ≤ η) :
    let r_star := min (Nat.sqrt d) (n / (m + 1))
    let rowSumMeas : Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
      fun i ↦ (i, fun _ ↦ 1, (r_star : ℝ))
    let coordMeas : Fin r_star → Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
      fun i c ↦ (i, Pi.single c 1, 1)
    let dummyMeas : Fin r_star × (Fin r_star → ℝ) × ℝ :=
      (⟨0, by
        have hsq : 2 ≤ Nat.sqrt d := Nat.le_sqrt.2 (by omega)
        have hdiv : 2 ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
        omega⟩, fun _ ↦ 0, 0)
    let sampleOf : Equiv.Perm (Fin r_star) →
        Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) := fun σ ↦
      ((Finset.univ : Finset (Fin r_star)).val.bind fun i ↦
        Multiset.replicate m (rowSumMeas i) + {coordMeas i (σ i)}) +
      Multiset.replicate (n - r_star * (m + 1)) dummyMeas
    let reqOf : Fin r_star → Equiv.Perm (Fin r_star) →
        Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) := fun i _ ↦
      Multiset.replicate m (rowSumMeas i)
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let P := sampleModelMeasure sampleOf learn
    (∀ σ : Equiv.Perm (Fin r_star), (sampleOf σ).card = n) ∧
    (∀ (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)),
      reqOf i σ ≤ sampleOf σ ∧ (reqOf i σ).card = m) ∧
    (∀ σ : Equiv.Perm (Fin r_star), IsMinNormRowInterpolant (sampleOf σ)
      (factorizedMatrixLearner r_star (sampleOf σ))) ∧
    (Real.log (Nat.factorial r_star) -
      ∑ s ∈ Finset.Icc 2 r_star,
        (Real.binEntropy (clippedRecoveryError s barBeta) +
          clippedRecoveryError s barBeta * Real.log ((s : ℝ) - 1)) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    (mutualInfoRV (fun z ↦ factorizedMatrixLearner r_star (sampleOf z.1)) Prod.fst P).toReal =
    0 := by
  intro r_star rowSumMeas coordMeas dummyMeas sampleOf reqOf barBeta P
  have hr_ge2 : 2 ≤ r_star := by
    have hsq : 2 ≤ Nat.sqrt d := Nat.le_sqrt.2 (by omega)
    have hdiv : 2 ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    exact le_min hsq hdiv
  have hr_pos : 0 < r_star := by omega
  have hrn : r_star * (m + 1) ≤ n := by
    have hle : r_star ≤ n / (m + 1) := min_le_right _ _
    exact (Nat.le_div_iff_mul_le (by omega)).1 hle
  have hcard : ∀ σ, (sampleOf σ).card = n := mcSampleOf_card hr_pos hrn
  have hreq_le : ∀ i σ, reqOf i σ ≤ sampleOf σ := mcReqOf_le_mcSampleOf hr_pos
  have hreq_card : ∀ i σ, (reqOf i σ).card = m := fun i σ ↦ by simp [reqOf]
  let allOnes : Matrix (Fin r_star) (Fin r_star) ℝ := fun _ _ ↦ 1
  let delMat := mcDelMat r_star
  have hdelMat_inj : ∀ i : Fin r_star, Function.Injective (delMat i) := mcDelMat_inj r_star
  have hfull_min : ∀ σ, factorizedMatrixLearner r_star (sampleOf σ) = allOnes ∧
      IsMinNormRowInterpolant (sampleOf σ) allOnes :=
    factorizedMatrixLearner_mcSampleOf hr_ge2 hm
  have hW_full : ∀ σ, factorizedMatrixLearner r_star (sampleOf σ) = allOnes :=
    fun σ ↦ (hfull_min σ).1
  have hW_ret : ∀ (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)),
      factorizedMatrixLearner r_star (retainedDataset (sampleOf σ) (reqOf i σ)) =
        delMat i (σ i) :=
    factorizedMatrixLearner_retained_mcSampleOf hr_ge2 hm
  refine ⟨hcard, fun i σ ↦ ⟨hreq_le i σ, hreq_card i σ⟩,
    fun σ ↦ (hfull_min σ).1 ▸ (hfull_min σ).2, ?_, ?_⟩
  · -- Permutation conditional entropy and candidate-support Fano bound
    classical
    let q_fn : Fin r_star → ℕ := fun i ↦ r_star - i.val
    have hq_pos : ∀ i : Fin r_star, 1 ≤ q_fn i := fun i ↦ by dsimp [q_fn]; omega
    let remFinset : ∀ (i : Fin r_star), (Fin i.val → Fin r_star) → Finset (Fin r_star) :=
      fun _ v ↦ Finset.univ.filter fun c : Fin r_star ↦ c ∉ Set.range v
    have hrem_card : ∀ (i : Fin r_star) (v : Fin i.val → Fin r_star),
        Function.Injective v → (remFinset i v).card = q_fn i := by
      intro i v hv
      have hcompl : remFinset i v = Finset.univ \ (Finset.univ.image v) := by
        ext c; simp [remFinset]
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    let cand : ∀ i : Fin r_star,
        ((Fin i.val → Matrix (Fin r_star) (Fin r_star) ℝ) ×
          (Fin (i.val + 1) → {u : Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) //
            ∃ k σ, reqOf k σ = u})) →
        Fin (q_fn i) → Matrix (Fin r_star) (Fin r_star) ℝ :=
      fun i hist c ↦
        let v : Fin i.val → Fin r_star := fun k ↦
          if h : ∃ c₀ : Fin r_star, hist.1 k = delMat ⟨k.val, k.isLt.trans i.isLt⟩ c₀ then
            Classical.choose h
          else ⟨0, hr_pos⟩
        if hv : Function.Injective v then
          delMat i ((remFinset i v).equivFinOfCardEq (hrem_card i v hv) |>.symm c)
        else
          delMat i ⟨0, hr_pos⟩
    have hsupp : ∀ (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)),
        factorizedMatrixLearner r_star (retainedDataset (sampleOf σ) (reqOf i σ)) ∈
          Set.range (cand i
            (fun k : Fin i.val ↦ factorizedMatrixLearner r_star
                (retainedDataset (sampleOf σ) (reqOf ⟨k.val, k.isLt.trans i.isLt⟩ σ)),
             fun k : Fin (i.val + 1) ↦ ⟨reqOf ⟨k.val, Nat.lt_of_lt_of_le k.isLt
                (Nat.succ_le_of_lt i.isLt)⟩ σ, ⟨_, σ, rfl⟩⟩)) := by
      intro i σ
      let v : Fin i.val → Fin r_star := fun k ↦ σ ⟨k.val, k.isLt.trans i.isLt⟩
      have hv_inj : Function.Injective v := fun k₁ k₂ h ↦
        Fin.ext (Fin.mk.inj (σ.injective h))
      let v_hist : Fin i.val → Fin r_star := fun k ↦
        if h : ∃ c₀ : Fin r_star,
            factorizedMatrixLearner r_star
              (retainedDataset (sampleOf σ) (reqOf ⟨k.val, k.isLt.trans i.isLt⟩ σ)) =
            delMat ⟨k.val, k.isLt.trans i.isLt⟩ c₀ then
          Classical.choose h
        else ⟨0, hr_pos⟩
      have hv_eq : v_hist = v := by
        funext k
        have hex : ∃ c₀ : Fin r_star,
            factorizedMatrixLearner r_star
              (retainedDataset (sampleOf σ) (reqOf ⟨k.val, k.isLt.trans i.isLt⟩ σ)) =
            delMat ⟨k.val, k.isLt.trans i.isLt⟩ c₀ :=
          ⟨v k, hW_ret _ σ⟩
        dsimp [v_hist]
        rw [dite_eq_left hex]
        exact hdelMat_inj _ ((Classical.choose_spec hex).symm.trans (hW_ret _ σ))
      have hv_hist_inj : Function.Injective v_hist := hv_eq ▸ hv_inj
      have hmem_rem : σ i ∈ remFinset i v := by
        simp only [remFinset, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range,
          not_exists]
        intro k hk
        have hval : k.val = i.val := Fin.mk.inj (σ.injective hk)
        have hlt := k.isLt
        omega
      obtain ⟨c, hc⟩ : ∃ c : Fin (q_fn i),
          ((remFinset i v).equivFinOfCardEq (hrem_card i v hv_inj)).symm c = ⟨σ i, hmem_rem⟩ :=
        ⟨_, Equiv.symm_apply_apply _ _⟩
      refine ⟨c, ?_⟩
      change (if hv : Function.Injective v_hist then
          delMat i ((remFinset i v_hist).equivFinOfCardEq (hrem_card i v_hist hv) |>.symm c)
        else delMat i ⟨0, hr_pos⟩) =
        factorizedMatrixLearner r_star (retainedDataset (sampleOf σ) (reqOf i σ))
      rw [dite_eq_left hv_hist_inj,
        equivFinOfCardEq_val_congr (congrArg (remFinset i) hv_eq)
          (hrem_card i v_hist hv_hist_inj) (hrem_card i v hv_inj) c,
        congrArg Subtype.val hc, hW_ret]
    have hlb := markov_conditional_support_lb_of_uniform hα hε sampleOf hcard
      (factorizedMatrixLearner r_star) reqOf hreq_le (fun i σ ↦ (hreq_card i σ).le)
      proj hproj learn htrain_proj unlearn hru hη0 hutil
      q_fn hq_pos cand hsupp
    -- Compute conditional entropy H(W_i | H_i) = log(r_star - i) for each i : Fin r_star
    have hent_step : ∀ i : Fin r_star,
        condEntropyRVReal
          (collapsedTargetVal sampleOf reqOf (factorizedMatrixLearner r_star) i)
          (fun σ ↦ (strictPrefixTuple (Equiv.refl (Fin r_star))
              (fun k ↦ collapsedTargetVal sampleOf reqOf (factorizedMatrixLearner r_star) k σ) i,
            inclusivePrefixTuple (Equiv.refl (Fin r_star))
              (fun k ↦ collapsedRequestVal reqOf k σ) i))
          (PMF.uniformFintype (Equiv.Perm (Fin r_star))).toMeasure =
        Real.log (q_fn i : ℝ) := by
      intro i
      let P₀ := (PMF.uniformFintype (Equiv.Perm (Fin r_star))).toMeasure
      let pref_i : Equiv.Perm (Fin r_star) → (Fin i.val → Fin r_star) :=
        fun σ k ↦ σ ⟨k.val, k.isLt.trans i.isLt⟩
      let H_rv : Equiv.Perm (Fin r_star) →
          ((Fin i.val → CollapsedTarget sampleOf reqOf (factorizedMatrixLearner r_star)) ×
            (Fin (i.val + 1) → CollapsedRequest reqOf)) :=
        fun σ ↦ (strictPrefixTuple (Equiv.refl (Fin r_star))
            (fun k ↦ collapsedTargetVal sampleOf reqOf (factorizedMatrixLearner r_star) k σ) i,
          inclusivePrefixTuple (Equiv.refl (Fin r_star))
            (fun k ↦ collapsedRequestVal reqOf k σ) i)
      let embedFin : ∀ k : Fin r_star,
          Fin r_star → CollapsedTarget sampleOf reqOf (factorizedMatrixLearner r_star) :=
        fun k c ↦ collapseTarget sampleOf reqOf (factorizedMatrixLearner r_star) (delMat k c)
      have hembedFin_inj : ∀ k : Fin r_star, Function.Injective (embedFin k) := fun k ↦
        collapseTarget_comp_injective sampleOf reqOf (factorizedMatrixLearner r_star)
          (hdelMat_inj k) fun c ↦
          ⟨k, Equiv.swap k c, by rw [hW_ret, Equiv.swap_apply_left]⟩
      have hH_from_pref : ∃ g : (Fin i.val → Fin r_star) → _, H_rv = g ∘ pref_i := by
        refine ⟨fun v ↦ (fun k : Fin i.val ↦
            embedFin ⟨k.val, k.isLt.trans i.isLt⟩ (v k),
          fun k : Fin (i.val + 1) ↦ collapsedRequestVal reqOf
            ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ (Equiv.refl _)), ?_⟩
        funext σ
        ext1
        · ext k
          simp only [H_rv, strictPrefixTuple_apply, Equiv.refl_apply, Function.comp_apply,
            embedFin, pref_i]
          rw [← collapseTarget_target, hW_ret]
        · ext k
          simp only [H_rv, inclusivePrefixTuple_apply, Equiv.refl_apply, Function.comp_apply]
          rfl
      have hpref_from_H : ∃ h : _ → (Fin i.val → Fin r_star), pref_i = h ∘ H_rv := by
        classical
        refine ⟨fun hist k ↦
          if hex : ∃ c₀ : Fin r_star, hist.1 k = embedFin ⟨k.val, k.isLt.trans i.isLt⟩ c₀ then
            Classical.choose hex
          else ⟨0, hr_pos⟩, ?_⟩
        funext σ k
        have hk_eq : (H_rv σ).1 k = embedFin ⟨k.val, k.isLt.trans i.isLt⟩ (pref_i σ k) := by
          simp only [H_rv, strictPrefixTuple_apply, Equiv.refl_apply, embedFin, pref_i]
          rw [← collapseTarget_target, hW_ret]
        have hex : ∃ c₀ : Fin r_star, (H_rv σ).1 k = embedFin ⟨k.val, k.isLt.trans i.isLt⟩ c₀ :=
          ⟨pref_i σ k, hk_eq⟩
        simp only [Function.comp_apply, dite_eq_left hex]
        exact hembedFin_inj _ (hk_eq.symm.trans (Classical.choose_spec hex))
      have hW_from_eval :
          collapsedTargetVal sampleOf reqOf (factorizedMatrixLearner r_star) i =
            (embedFin i) ∘ (fun σ ↦ σ i) := by
        funext σ
        simp only [Function.comp_apply, embedFin]
        rw [← collapseTarget_target, hW_ret]
      have hH_pref : condEntropyRVReal (fun σ ↦ σ i) H_rv P₀ =
          condEntropyRVReal (fun σ ↦ σ i) pref_i P₀ :=
        condEntropyRVReal_eq_of_factors P₀ (fun σ ↦ σ i) H_rv pref_i hH_from_pref hpref_from_H
      let _ : Nonempty (Fin r_star) := ⟨⟨0, hr_pos⟩⟩
      rw [hW_from_eval]
      exact (condEntropyRVReal_eq_of_injective_comp P₀ (fun σ ↦ σ i) H_rv
        (embedFin i) (hembedFin_inj i)).trans
        (hH_pref.trans (perm_condEntropy_coord_prefix r_star hr_pos i))
    simp_rw [hent_step] at hlb
    -- Re-index ∑_{i : Fin r_star} log(r_star - i) = log(r_star!) and split i = r_star - 1 (q = 1)
    have hlog_fact : ∑ i : Fin r_star, Real.log (q_fn i : ℝ) = Real.log (Nat.factorial r_star) := by
      have hprod_fact : ∏ i : Fin r_star, q_fn i = Nat.factorial r_star := by
        have hrev : ∏ i : Fin r_star, (r_star - i.val) = ∏ k ∈ Finset.range r_star, (k + 1) := by
          rw [← Finset.prod_range (fun k ↦ r_star - k)]
          refine Finset.prod_bij (fun k hk ↦ r_star - 1 - k)
            (fun k hk ↦ Finset.mem_range.2 (by rw [Finset.mem_range] at hk; omega))
            (fun k₁ hk₁ k₂ hk₂ h ↦ by
              rw [Finset.mem_range] at hk₁ hk₂; omega)
            (fun y hy ↦ ⟨r_star - 1 - y, Finset.mem_range.2 (by rw [Finset.mem_range] at hy; omega),
              by rw [Finset.mem_range] at hy; omega⟩)
            (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
        rw [hrev]
        clear hrev
        induction r_star with
        | zero => simp
        | succ m ih =>
          rw [Finset.prod_range_succ, Nat.factorial_succ, ih]; ring
      have hpos_all : ∀ i ∈ (Finset.univ : Finset (Fin r_star)), (q_fn i : ℝ) ≠ 0 :=
        fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hq_pos i))
      rw [← Real.log_prod hpos_all]
      exact congrArg Real.log (by exact_mod_cast hprod_fact)
    have hpen_sum : ∑ i : Fin r_star,
        (if 2 ≤ q_fn i then fanoPenalty (q_fn i) (clippedRecoveryError (q_fn i) barBeta) else 0) =
        ∑ s ∈ Finset.Icc 2 r_star,
          (Real.binEntropy (clippedRecoveryError s barBeta) +
            clippedRecoveryError s barBeta * Real.log ((s : ℝ) - 1)) := by
      have hfilter : ∑ i : Fin r_star,
          (if 2 ≤ q_fn i then fanoPenalty (q_fn i) (clippedRecoveryError (q_fn i) barBeta) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r_star ↦ 2 ≤ q_fn i),
            fanoPenalty (q_fn i) (clippedRecoveryError (q_fn i) barBeta) := by
        rw [Finset.sum_filter]
      rw [hfilter]
      refine Finset.sum_bij (fun i _ ↦ q_fn i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro i hi
        have h2 := (Finset.mem_filter.1 hi).2
        exact Finset.mem_Icc.2 ⟨h2, Nat.sub_le r_star i.val⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.1 hi₁).2
        have h2 := (Finset.mem_filter.1 hi₂).2
        dsimp [q_fn] at h
        ext; omega
      · intro s hs
        obtain ⟨hs2, hsr⟩ := Finset.mem_Icc.1 hs
        refine ⟨⟨r_star - s, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          dsimp [q_fn]; omega⟩, ?_⟩
        dsimp [q_fn]; omega
    rw [Finset.sum_sub_distrib, hlog_fact, hpen_sum] at hlb
    exact hlb
  · exact (bare_mutualInfo_eq_zero_of_const sampleOf learn (factorizedMatrixLearner r_star)
      hW_full).2

/-- **Bare deterministic-learner corollary of Proposition 4.7
(`\label{prop:factorized-matrix-completion}`)**: specialization of
`factorizedMatrixCompletion_memorization_lb` to `learn = deterministicLearner
(factorizedMatrixLearner r_star)`, `W_mem = Matrix (Fin r_star) (Fin r_star) ℝ`, and
`proj = id`. -/
theorem factorizedMatrixCompletion_memorization_lb_deterministic {d m n : ℕ} (hd : 4 < d)
    (hm : 1 ≤ m) (hn : 3 * m < n) {α ε η : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (unlearn : Multiset (Fin (min (Nat.sqrt d) (n / (m + 1))) ×
      (Fin (min (Nat.sqrt d) (n / (m + 1))) → ℝ) × ℝ) →
      Kernel (Matrix (Fin (min (Nat.sqrt d) (n / (m + 1))))
        (Fin (min (Nat.sqrt d) (n / (m + 1)))) ℝ)
        (Matrix (Fin (min (Nat.sqrt d) (n / (m + 1))))
          (Fin (min (Nat.sqrt d) (n / (m + 1)))) ℝ))
    [∀ U, IsMarkovKernel (unlearn U)]
    (hru : IsRenyiUnlearningAtSize n m α ε
      (deterministicLearner (factorizedMatrixLearner (min (Nat.sqrt d) (n / (m + 1))))) unlearn)
    (hutil : HasDiscreteEmptyRequestUtility η unlearn) :
    let r_star := min (Nat.sqrt d) (n / (m + 1))
    let rowSumMeas : Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
      fun i ↦ (i, fun _ ↦ 1, (r_star : ℝ))
    let coordMeas : Fin r_star → Fin r_star → Fin r_star × (Fin r_star → ℝ) × ℝ :=
      fun i c ↦ (i, Pi.single c 1, 1)
    let dummyMeas : Fin r_star × (Fin r_star → ℝ) × ℝ :=
      (⟨0, by
        have hsq : 2 ≤ Nat.sqrt d := Nat.le_sqrt.2 (by omega)
        have hdiv : 2 ≤ n / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
        omega⟩, fun _ ↦ 0, 0)
    let sampleOf : Equiv.Perm (Fin r_star) →
        Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) := fun σ ↦
      ((Finset.univ : Finset (Fin r_star)).val.bind fun i ↦
        Multiset.replicate m (rowSumMeas i) + {coordMeas i (σ i)}) +
      Multiset.replicate (n - r_star * (m + 1)) dummyMeas
    let reqOf : Fin r_star → Equiv.Perm (Fin r_star) →
        Multiset (Fin r_star × (Fin r_star → ℝ) × ℝ) := fun i _ ↦
      Multiset.replicate m (rowSumMeas i)
    let barBeta := min 1 (Real.exp (((α - 1) / α) * ε) * η ^ ((α - 1) / α))
    let P := sampleModelMeasure sampleOf
      (deterministicLearner (factorizedMatrixLearner r_star))
    (∀ σ : Equiv.Perm (Fin r_star), (sampleOf σ).card = n) ∧
    (∀ (i : Fin r_star) (σ : Equiv.Perm (Fin r_star)),
      reqOf i σ ≤ sampleOf σ ∧ (reqOf i σ).card = m) ∧
    (∀ σ : Equiv.Perm (Fin r_star), IsMinNormRowInterpolant (sampleOf σ)
      (factorizedMatrixLearner r_star (sampleOf σ))) ∧
    (Real.log (Nat.factorial r_star) -
      ∑ s ∈ Finset.Icc 2 r_star,
        (Real.binEntropy (clippedRecoveryError s barBeta) +
          clippedRecoveryError s barBeta * Real.log ((s : ℝ) - 1)) ≤
      (mutualInfoRV Prod.snd Prod.fst P).toReal) ∧
    (mutualInfoRV (fun z ↦ factorizedMatrixLearner r_star (sampleOf z.1)) Prod.fst P).toReal =
    0 := by
  rw [hasDiscreteEmptyRequestUtility_iff] at hutil
  exact factorizedMatrixCompletion_memorization_lb hd hm hn hα hε hutil.1
    id measurable_id
    (deterministicLearner (factorizedMatrixLearner (min (Nat.sqrt d) (n / (m + 1)))))
    (fun D ↦ by
      rw [deterministicLearner_apply, Measure.real, Set.preimage_id,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, ENNReal.toReal_one])
    unlearn (isStatefulRenyiUnlearningAtSize_iff.2 fun S hS U hUS hUm ↦
      isRenyiUnlearningAtSize_iff.1 hru S hS U hUS hUm)
    (fun w ↦ hutil.2.2 w)

end FactorizedMatrixCompletion

end Papers.arxiv_2610_10519
