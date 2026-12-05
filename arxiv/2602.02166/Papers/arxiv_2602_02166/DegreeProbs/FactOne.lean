module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mindaugas Bloznelis, "On the strength of
   connectedness of unions of random graphs", arXiv:2602.02166,
   https://arxiv.org/abs/2602.02166. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2602_02166.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Elementary Symmetric Bounds, Second Moments, and Deterministic Mean Bounds

This module implements the elementary symmetric polynomial remainder bounds (`Fact 1`) and
second-moment deterministic bounds from Section 3.1 of Bloznelis (`arXiv:2602.02166`).

## Main declarations

* **Elementary symmetric polynomial bounds (`Fact 1`)**:
  `factorial_mul_sum_powersetCard_prod_le`, `sum_powersetCard_prod_le`,
  `sub_factorial_mul_sum_powersetCard_prod_le`, `factorial_mul_sum_powersetCard_prod_eq_sub`,
  `sum_powersetCard_prod_ge`.
* **Second moments and deterministic mean bounds**: `secondMomentVal`,
  `secondMomentVal_eq_integral_mixtureMeasure`, `kappaVal_sq_le_secondMomentVal`,
  `sq_integral_nonIsolatedCount_le_sum`, `integral_descFactorial_nonIsolatedCount_le_sum`,
  `isLittleO_sq_of_isBigO_mul_log`, `isLittleO_sq_of_isLittleO_mul_log_sq`,
  `isBigO_max_sq_mean_and_descFactorial`, `tendsto_mul_div_sub_one_zero`,
  `tendsto_max_mean_div_eq_zero`.

## Source correspondence

Source file: `connect_general_2026-02-11.tex`

* Section 3.1 (`Fact \ref{Fact1}` and equation `\ref{2026-01-10+6}`):
  `sum_powersetCard_prod_le`, `factorial_mul_sum_powersetCard_prod_eq_sub`,
  `sum_powersetCard_prod_ge`, `isBigO_max_sq_mean_and_descFactorial`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2602_02166

/-! ### 1. Elementary Symmetric Polynomial Bounds -/

section FactOne

private lemma sum_inj_fiber_eq {m b : ℕ} (a : Fin m → ℝ)
    {B : Finset (Fin m)} (hB : B ∈ (Finset.univ : Finset (Fin m)).powersetCard b) :
    ∑ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter
        (fun f ↦ Function.Injective f ∧ Finset.univ.image f = B), ∏ j : Fin b, a (f j) =
      (b.factorial : ℝ) * ∏ i ∈ B, a i := by
  classical
  have hBc : B.card = b := (Finset.mem_powersetCard.mp hB).2
  let S : Finset (Fin b → Fin m) := (Finset.univ : Finset (Fin b → Fin m)).filter
    fun f ↦ Function.Injective f ∧ Finset.univ.image f = B
  rw [Finset.sum_congr rfl (fun f hf ↦ by
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, himg⟩
    rw [← Finset.prod_image fun _ _ _ _ h ↦ hinj h, himg]), Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : S.card = Fintype.card (Fin b ≃ B) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ ↦
          Equiv.ofBijective (fun j ↦ ⟨f j, by
            rw [← (Finset.mem_filter.mp hf).2.2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
            ⟨fun j₁ j₂ h ↦ (Finset.mem_filter.mp hf).2.1 (congrArg Subtype.val h),
             fun ⟨i, hi⟩ ↦ by
               rw [← (Finset.mem_filter.mp hf).2.2, Finset.mem_image] at hi
               obtain ⟨j, _, hj⟩ := hi; exact ⟨j, Subtype.ext hj⟩⟩
        invFun := fun e ↦ ⟨fun j ↦ (e j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun j₁ j₂ h ↦ e.injective (Subtype.ext h), by
            ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2,
              fun hi ↦ ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩⟩⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ by ext ⟨_, _⟩; simp }
  have e0 : Fin b ≃ B := Fintype.equivOfCardEq (by simpa using hBc.symm)
  rw [hcard, Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin b)) e0.symm),
    Fintype.card_perm, Fintype.card_fin]

private lemma sum_inj_eq_factorial_mul {m b : ℕ} (a : Fin m → ℝ) :
    ∑ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective,
        ∏ j : Fin b, a (f j) =
      (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i := by
  classical
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective,
      Finset.univ.image f ∈ (Finset.univ : Finset (Fin m)).powersetCard b := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
        Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [show ((Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective).filter
      (fun f ↦ Finset.univ.image f = B) = (Finset.univ : Finset (Fin b → Fin m)).filter
      (fun f ↦ Function.Injective f ∧ Finset.univ.image f = B) by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and], sum_inj_fiber_eq a hB]

private lemma sum_pow_eq_sum_inj_add_nonInj {m b : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, a i) ^ b =
      (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i +
      ∑ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter (fun f ↦ ¬ Function.Injective f),
        ∏ j : Fin b, a (f j) := by
  classical
  rw [Fintype.sum_pow, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective,
    sum_inj_eq_factorial_mul]

/-- For all `m b : ℕ` and nonnegative `a : Fin m → ℝ`,
`b! * ∑_{|B| = b} ∏_{i ∈ B} a i ≤ (∑ i, a i) ^ b`. -/
theorem factorial_mul_sum_powersetCard_prod_le (m b : ℕ) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i ≤
      (∑ i : Fin m, a i) ^ b := by
  rw [sum_pow_eq_sum_inj_add_nonInj]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun f _ ↦ Finset.prod_nonneg fun j _ ↦ ha (f j))

/-- For all `m b : ℕ` and nonnegative `a : Fin m → ℝ`,
`∑_{|B| = b} ∏_{i ∈ B} a i ≤ (∑ i, a i) ^ b / b!`. -/
theorem sum_powersetCard_prod_le (m b : ℕ) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i ≤
      (∑ i : Fin m, a i) ^ b / (b.factorial : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < b.factorial), mul_comm]
  exact factorial_mul_sum_powersetCard_prod_le m b ha

private lemma sum_filter_eq_pair {m b : ℕ} (a : Fin m → ℝ) {j₁ j₂ : Fin b} (hj : j₁ < j₂) :
    ∑ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter (fun f ↦ f j₁ = f j₂),
        ∏ j : Fin b, a (f j) = (∑ i : Fin m, a i ^ 2) * (∑ i : Fin m, a i) ^ (b - 2) := by
  classical
  let A : Finset (Fin b) := Finset.univ \ {j₁, j₂}
  have hAcard : A.card = b - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hj.ne]
  let e : {f : Fin b → Fin m // f j₁ = f j₂} ≃ (Fin m × (A → Fin m)) :=
    { toFun := fun f ↦ (f.1 j₁, fun j ↦ f.1 j.1)
      invFun := fun p ↦ ⟨fun j ↦ if h : j ∈ A then p.2 ⟨j, h⟩ else p.1, by
        have hj1 : j₁ ∉ A := by simp [A]
        have hj2 : j₂ ∉ A := by simp [A]
        simp [hj1, hj2]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext j; by_cases hjA : j ∈ A
        · simp [hjA]
        · have hj12 : j = j₁ ∨ j = j₂ := by
            simp only [A, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_not] at hjA; exact hjA
          rcases hj12 with rfl | rfl <;> simp [hjA, hf]
      right_inv := fun ⟨_, _⟩ ↦ by
        ext
        · have hj1 : j₁ ∉ A := by simp [A]
          simp [hj1]
        · next j => simp [j.2] }
  rw [Finset.sum_subtype ((Finset.univ : Finset (Fin b → Fin m)).filter fun f ↦ f j₁ = f j₂)
      (fun f ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ f)))
      (fun f ↦ ∏ j : Fin b, a (f j)),
    Fintype.sum_equiv e _ (fun p ↦ a p.1 ^ 2 * ∏ j : A, a (p.2 j))]
  · rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1
    let eA : (↥A → Fin m) ≃ (Fin (b - 2) → Fin m) :=
      Equiv.arrowCongr (Fintype.equivFinOfCardEq (by simp [hAcard])) (Equiv.refl (Fin m))
    rw [Fintype.sum_equiv eA _ (fun y ↦ ∏ j : Fin (b - 2), a (y j))]
    · exact (Fintype.sum_pow a (b - 2)).symm
    · exact fun y ↦ Fintype.prod_equiv (Fintype.equivFinOfCardEq (by simp [hAcard]))
        (fun j ↦ a (y j)) (fun k ↦ a (eA y k)) fun j ↦ by simp [eA]
  · rintro ⟨f, hf⟩
    have huniv : Finset.univ = insert j₁ (insert j₂ A) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, A, Finset.mem_sdiff, true_and,
        Finset.mem_singleton, true_iff]; tauto
    dsimp only [e, Equiv.coe_fn_mk]
    rw [huniv, Finset.prod_insert (by simp [A, hj.ne]), Finset.prod_insert (by simp [A]), hf,
      ← Finset.prod_subtype A (fun _ ↦ Iff.rfl) (fun j ↦ a (f j))]; ring

private lemma card_lt_pairs {b : ℕ} (hb : 2 ≤ b) :
    (((Finset.univ : Finset (Fin b × Fin b)).filter (fun p ↦ p.1 < p.2)).card : ℝ) =
      (b : ℝ) * ((b : ℝ) - 1) / 2 := by
  classical
  let P : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hbij : P.card = ((Finset.univ : Finset (Fin b)).powersetCard 2).card :=
    Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin b)))
      (fun p hp ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
      (fun p hp q hq heq ↦ by
        have hp' := (Finset.mem_filter.mp hp).2; have hq' := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin b)) := heq ▸ by simp
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin b)) := heq ▸ by simp
        have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin b)) := heq.symm ▸ by simp
        have h4 : q.2 ∈ ({p.1, p.2} : Finset (Fin b)) := heq.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4; ext <;> omega)
      (fun B hB ↦ by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hB).2
        rcases lt_or_gt_of_ne hxy with hlt | hlt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm y x⟩)
  change (P.card : ℝ) = _
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hR : (2 : ℝ) * ((b * (b - 1) / 2 : ℕ) : ℝ) = ((b * (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hR; linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ y ∈ t a ∪ s.biUnion t, f y ≤ ∑ y ∈ t a, f y + ∑ y ∈ s.biUnion t, f y := by
      rw [← Finset.sum_union_inter (f := f)]
      exact le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun x _ ↦ hf x)
    exact hun.trans (add_le_add le_rfl ih)

/-- For `2 ≤ b` and nonnegative `a : Fin m → ℝ`,
`(∑ i, a i) ^ b - b! * ∑_{|B| = b} ∏_{i ∈ B} a i ≤`
`(b(b-1)/2) * (∑ i, a i ^ 2) * (∑ i, a i) ^ (b - 2)`. -/
theorem sub_factorial_mul_sum_powersetCard_prod_le {m b : ℕ} (hb : 2 ≤ b) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin m, a i) ^ b -
        (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i ≤
      ((b : ℝ) * ((b : ℝ) - 1) / 2) * (∑ i : Fin m, a i ^ 2) *
        (∑ i : Fin m, a i) ^ (b - 2) := by
  classical
  rw [show (∑ i : Fin m, a i) ^ b -
      (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i =
    ∑ f ∈ (Finset.univ : Finset (Fin b → Fin m)).filter (fun f ↦ ¬ Function.Injective f),
      ∏ j : Fin b, a (f j) by rw [sum_pow_eq_sum_inj_add_nonInj]; ring]
  let Pairs : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hsub : (Finset.univ : Finset (Fin b → Fin m)).filter (fun f ↦ ¬ Function.Injective f) ⊆
      Pairs.biUnion (fun p ↦ (Finset.univ : Finset (Fin b → Fin m)).filter
        (fun f ↦ f p.1 = f p.2)) := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2; simp only [Function.Injective, not_forall] at hnot
    obtain ⟨j₁, j₂, heq, hne⟩ := hnot
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact (hne rfl).elim
    · exact Finset.mem_biUnion.mpr ⟨(j₂, j₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun f : Fin b → Fin m ↦ ∏ j, a (f j))
    hsub fun f _ _ ↦ Finset.prod_nonneg fun j _ ↦ ha (f j)
  have h2 := sum_biUnion_le_of_nonneg (f := fun f : Fin b → Fin m ↦ ∏ j : Fin b, a (f j)) Pairs
    (fun p ↦ (Finset.univ : Finset (Fin b → Fin m)).filter (fun f ↦ f p.1 = f p.2))
    fun f ↦ Finset.prod_nonneg fun j _ ↦ ha (f j)
  rw [Finset.sum_congr rfl (fun p hp ↦ sum_filter_eq_pair a (Finset.mem_filter.mp hp).2),
    Finset.sum_const, nsmul_eq_mul, card_lt_pairs hb] at h2
  exact (h1.trans h2).trans_eq (by ring)

/-- Decomposition and remainder bound for `b! * ∑_{|B| = b} ∏_{i ∈ B} a i` when `2 ≤ b` and
`0 ≤ a i`. -/
theorem factorial_mul_sum_powersetCard_prod_eq_sub {m b : ℕ} (hb : 2 ≤ b) {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∃ R : ℝ,
      (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i =
        (∑ i : Fin m, a i) ^ b - R ∧
      0 ≤ R ∧ R ≤ ((b : ℝ) * ((b : ℝ) - 1) / 2) * (∑ i : Fin m, a i ^ 2) *
        (∑ i : Fin m, a i) ^ (b - 2) :=
  ⟨(∑ i : Fin m, a i) ^ b -
      (b.factorial : ℝ) * ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i,
    by ring, sub_nonneg.mpr (factorial_mul_sum_powersetCard_prod_le m b ha),
    sub_factorial_mul_sum_powersetCard_prod_le hb ha⟩

/-- Matching lower bound on `∑_{|B| = b} ∏_{i ∈ B} a i` for `2 ≤ b` and `0 ≤ a i`. -/
theorem sum_powersetCard_prod_ge {m b : ℕ} (hb : 2 ≤ b) {a : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin m, a i) ^ b / (b.factorial : ℝ) -
        ((b : ℝ) * ((b : ℝ) - 1) / 2 / (b.factorial : ℝ)) * (∑ i : Fin m, a i ^ 2) *
          (∑ i : Fin m, a i) ^ (b - 2) ≤
      ∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard b, ∏ i ∈ B, a i := by
  have hfac : (0 : ℝ) < (b.factorial : ℝ) := by positivity
  have hle := sub_factorial_mul_sum_powersetCard_prod_le hb ha
  rw [sub_le_iff_le_add] at hle; rw [sub_le_iff_le_add', div_le_iff₀ hfac, add_mul]
  refine hle.trans_eq ?_; field_simp [hfac.ne']

end FactOne

/-! ### 2. Second Moment, Mean Sums, and Deterministic Bounds -/

section SecondMomentsAndBounds

/-- The mixture second moment `\mathbf{E}[X_{i_*}^2] = m⁻¹ ∑_{i=1}^m \mathbf{E}[X_i^2]`. -/
noncomputable def secondMomentVal (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P

/-- Definitional unfolding of `secondMomentVal`. -/
theorem secondMomentVal_def (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) :
    secondMomentVal n m P G =
      (m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P := (rfl)

/-- `secondMomentVal` is nonnegative. -/
theorem secondMomentVal_nonneg (n m : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin m → Ω → SimpleGraph (Fin n)) :
    0 ≤ secondMomentVal n m P G :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- `secondMomentVal` equals the integral of `(nonIsolatedCount (G p.1 p.2)) ^ 2` under
`mixtureMeasure m P`. -/
theorem secondMomentVal_eq_integral_mixtureMeasure {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    secondMomentVal n m P G =
      ∫ p : Fin m × Ω, (nonIsolatedCount (G p.1 p.2) : ℝ) ^ 2 ∂mixtureMeasure m P := by
  rw [secondMomentVal_def, ← integral_mixtureMeasure_eq_average]
  exact fun i ↦ integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let μ : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - μ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * μ * f ω) P := hf2.sub (hf.const_mul (2 * μ))
  have hadd := integral_add hsub (integrable_const (μ ^ 2))
  change ∫ ω, (f ω ^ 2 - 2 * μ * f ω) + μ ^ 2 ∂P = _ at hadd
  rw [show (fun ω ↦ (f ω - μ) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * μ * f ω) + μ ^ 2 by ext; ring,
    hadd, integral_sub hf2 (hf.const_mul (2 * μ)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 at hnonneg; linarith

private lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc (2 : ℝ), ← Finset.mul_sum, ← Finset.sum_mul]; ring
  linarith

/-- By Jensen's inequality, `kappaVal n m P G ^ 2 ≤ secondMomentVal n m P G`. -/
theorem kappaVal_sq_le_secondMomentVal {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    kappaVal n m P G ^ 2 ≤ secondMomentVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [kappaVal_def, secondMomentVal_def]
  · rw [kappaVal_def, secondMomentVal_def, mul_pow]
    have hcs : (∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq_real Finset.univ (fun i ↦ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P)
    have hsq : ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 ≤
        ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P :=
      Finset.sum_le_sum fun i _ ↦ sq_integral_le_integral_sq
        (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ))
        (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_left hsq hm_pos.le))
      (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])

/-- `kappaVal n m P G ≤ Real.sqrt (secondMomentVal n m P G)`. -/
theorem kappaVal_le_sqrt_secondMomentVal {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    kappaVal n m P G ≤ Real.sqrt (secondMomentVal n m P G) :=
  Real.le_sqrt_of_sq_le (kappaVal_sq_le_secondMomentVal hG)

/-- For `1 ≤ m`, `∑ i, E[X_i] = m * κ`. -/
theorem sum_integral_nonIsolatedCount_eq {n m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P = (m : ℝ) * kappaVal n m P G := by
  rw [kappaVal_def]; field_simp [(by positivity : (m : ℝ) ≠ 0)]

/-- For `1 ≤ m`, `∑ i, E[X_{a,i}] = m * κ_a`. -/
theorem sum_integral_degCount_eq {n m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) (a : ℕ) :
    ∑ i : Fin m, ∫ ω, (degCount (G i ω) a : ℝ) ∂P = (m : ℝ) * kappaDegVal n m P G a := by
  rw [kappaDegVal_def]; field_simp [(by positivity : (m : ℝ) ≠ 0)]

/-- Nonnegativity of `E[X_i]`. -/
theorem integral_nonIsolatedCount_nonneg {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) (i : Fin m) :
    0 ≤ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Upper bound `E[X_i] ≤ n`. -/
theorem integral_nonIsolatedCount_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    {i : Fin m} (hG : AEMeasurable (G i) P) :
    ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P ≤ (n : ℝ) :=
  (integral_mono (integrable_of_aemeasurable_simpleGraph hG fun H ↦ (nonIsolatedCount H : ℝ))
    (integrable_const (n : ℝ)) fun ω ↦ by
      exact_mod_cast (show nonIsolatedCount (G i ω) ≤ n by
        simpa [Fintype.card_fin] using nonIsolatedCount_le_card (G i ω))).trans_eq
    (by simp [integral_const, probReal_univ])

/-- Nonnegativity of `E[X_{a,i}]`. -/
theorem integral_degCount_nonneg {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) (a : ℕ) (i : Fin m) :
    0 ≤ ∫ ω, (degCount (G i ω) a : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- For `1 ≤ a`, `E[X_{a,i}] ≤ E[X_i]`. -/
theorem integral_degCount_le_integral_nonIsolatedCount {n m a : ℕ} (ha : 1 ≤ a) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (i : Fin m) :
    ∫ ω, (degCount (G i ω) a : ℝ) ∂P ≤ ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P :=
  integral_mono (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (degCount H a : ℝ))
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ))
    fun _ ↦ by exact_mod_cast degCount_le_nonIsolatedCount ha

/-- Nonnegativity of `E[(X_i)_2]`. -/
theorem integral_descFactorial_nonIsolatedCount_nonneg {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) (i : Fin m) :
    0 ≤ ∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Nonnegativity of `E[(X_{a,i})_2]`. -/
theorem integral_descFactorial_degCount_nonneg {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) (a : ℕ) (i : Fin m) :
    0 ≤ ∫ ω, (Nat.descFactorial (degCount (G i ω) a) 2 : ℝ) ∂P :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

private lemma descFactorial_two_cast_le_sq (k : ℕ) :
    (Nat.descFactorial k 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
  exact_mod_cast show Nat.descFactorial k 2 ≤ k ^ 2 by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, sq]
    exact Nat.mul_le_mul_right k (k.sub_le 1)

private lemma sum_integral_sq_nonIsolatedCount_eq {n m : ℕ} (hm : 1 ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (G : Fin m → Ω → SimpleGraph (Fin n)) :
    ∑ i : Fin m, ∫ ω, (nonIsolatedCount (G i ω) : ℝ) ^ 2 ∂P =
      (m : ℝ) * secondMomentVal n m P G := by
  rw [secondMomentVal_def]; field_simp [(by positivity : (m : ℝ) ≠ 0)]

/-- `∑ i, (E[X_i])^2 ≤ m * E[X_{i_*}^2]`. -/
theorem sum_sq_integral_nonIsolatedCount_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    ∑ i : Fin m, (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2 ≤
      (m : ℝ) * secondMomentVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Finset.sum_le_sum fun i _ ↦ sq_integral_le_integral_sq
        (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ))
        (integrable_of_aemeasurable_simpleGraph (hG i)
          fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)).trans_eq
      (sum_integral_sq_nonIsolatedCount_eq hm P G)

/-- `∑ i, E[(X_i)_2] ≤ m * E[X_{i_*}^2]`. -/
theorem sum_integral_descFactorial_nonIsolatedCount_le {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    ∑ i : Fin m, ∫ ω, (Nat.descFactorial (nonIsolatedCount (G i ω)) 2 : ℝ) ∂P ≤
      (m : ℝ) * secondMomentVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Finset.sum_le_sum fun i _ ↦ integral_mono
        (integrable_of_aemeasurable_simpleGraph (hG i)
          fun H ↦ (Nat.descFactorial (nonIsolatedCount H) 2 : ℝ))
        (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)
        fun ω ↦ descFactorial_two_cast_le_sq _).trans_eq
      (sum_integral_sq_nonIsolatedCount_eq hm P G)

/-- For every `j : Fin m`, `(E[X_j])^2 ≤ m * E[X_{i_*}^2]`. -/
theorem sq_integral_nonIsolatedCount_le_sum {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (j : Fin m) :
    (∫ ω, (nonIsolatedCount (G j ω) : ℝ) ∂P) ^ 2 ≤ (m : ℝ) * secondMomentVal n m P G :=
  (Finset.single_le_sum (f := fun i ↦ (∫ ω, (nonIsolatedCount (G i ω) : ℝ) ∂P) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans (sum_sq_integral_nonIsolatedCount_le hG)

/-- For every `j : Fin m`, `E[(X_j)_2] ≤ m * E[X_{i_*}^2]`. -/
theorem integral_descFactorial_nonIsolatedCount_le_sum {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) (j : Fin m) :
    ∫ ω, (Nat.descFactorial (nonIsolatedCount (G j ω)) 2 : ℝ) ∂P ≤
      (m : ℝ) * secondMomentVal n m P G :=
  (Finset.single_le_sum (fun i _ ↦ integral_descFactorial_nonIsolatedCount_nonneg P G i)
    (Finset.mem_univ j)).trans (sum_integral_descFactorial_nonIsolatedCount_le hG)

/-- For `1 ≤ a`, `∑ i, (E[X_{a,i}])^2 ≤ m * E[X_{i_*}^2]`. -/
theorem sum_sq_integral_degCount_le {n m a : ℕ} (ha : 1 ≤ a) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    ∑ i : Fin m, (∫ ω, (degCount (G i ω) a : ℝ) ∂P) ^ 2 ≤
      (m : ℝ) * secondMomentVal n m P G :=
  (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (integral_degCount_nonneg P G a i)
    (integral_degCount_le_integral_nonIsolatedCount ha hG i) 2).trans
    (sum_sq_integral_nonIsolatedCount_le hG)

/-- For `1 ≤ a`, `∑ i, E[(X_{a,i})_2] ≤ m * E[X_{i_*}^2]`. -/
theorem sum_integral_descFactorial_degCount_le {n m a : ℕ} (ha : 1 ≤ a) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    ∑ i : Fin m, ∫ ω, (Nat.descFactorial (degCount (G i ω) a) 2 : ℝ) ∂P ≤
      (m : ℝ) * secondMomentVal n m P G :=
  (Finset.sum_le_sum fun i _ ↦ integral_mono
    (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (Nat.descFactorial (degCount H a) 2 : ℝ))
    (integrable_of_aemeasurable_simpleGraph (hG i)
      fun H ↦ (Nat.descFactorial (nonIsolatedCount H) 2 : ℝ))
    fun _ ↦ by exact_mod_cast Nat.descFactorial_le _ (degCount_le_nonIsolatedCount ha)).trans
    (sum_integral_descFactorial_nonIsolatedCount_le hG)

/-- For `1 ≤ a`, `∑ i, E[X_{a,i} * X_i] ≤ m * E[X_{i_*}^2]`. -/
theorem sum_integral_mul_degCount_nonIsolatedCount_le {n m a : ℕ} (ha : 1 ≤ a) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {G : Fin m → Ω → SimpleGraph (Fin n)}
    (hG : ∀ i, AEMeasurable (G i) P) :
    ∑ i : Fin m, ∫ ω, (degCount (G i ω) a : ℝ) * (nonIsolatedCount (G i ω) : ℝ) ∂P ≤
      (m : ℝ) * secondMomentVal n m P G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (Finset.sum_le_sum fun i _ ↦ integral_mono
      (integrable_of_aemeasurable_simpleGraph (hG i)
        fun H ↦ (degCount H a : ℝ) * (nonIsolatedCount H : ℝ))
      (integrable_of_aemeasurable_simpleGraph (hG i) fun H ↦ (nonIsolatedCount H : ℝ) ^ 2)
      fun ω ↦ by
        dsimp only; rw [sq]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast degCount_le_nonIsolatedCount ha) (Nat.cast_nonneg _)).trans
      (sum_integral_sq_nonIsolatedCount_eq hm P G).le

/-- `m = O(n * log n)` implies `m = o(n^2)` as `n → ∞`. -/
theorem isLittleO_sq_of_isBigO_mul_log {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N))) :
    (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2) :=
  hmn.trans_isLittleO (by
    simpa [sq] using (Asymptotics.isBigO_refl (fun N ↦ (n N : ℝ)) atTop).mul_isLittleO
      (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop.comp hn)))

/-- `m = o(n * log n ^ 2)` implies `m = o(n^2)` as `n → ∞`. -/
theorem isLittleO_sq_of_isLittleO_mul_log_sq {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N) ^ 2)) :
    (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2) := by
  have hsq : (fun x : ℝ ↦ Real.log x ^ 2) =o[atTop] (fun x : ℝ ↦ x) := by
    refine ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).mul
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr'
      (Eventually.of_forall fun x ↦ by simp [sq]) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_add' hx (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]; norm_num
  exact hmn.trans (by
    simpa [sq] using (Asymptotics.isBigO_refl (fun N ↦ (n N : ℝ)) atTop).mul_isLittleO
      (hsq.comp_tendsto (tendsto_natCast_atTop_atTop.comp hn)))

/-- Under `m = O(n * log n)` and bounded second moment `E[X_{i_*}^2] = O(1)`, both
`(E[X_i])^2` and `E[(X_i)_2]` are uniformly `O(n * log n)` across all `i : Fin (m N)`. -/
theorem isBigO_max_sq_mean_and_descFactorial {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =O[atTop] (fun N ↦ (n N : ℝ) * Real.log (n N)))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ i : Fin (m N),
      (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) ^ 2 ≤ C * (n N : ℝ) * Real.log (n N) ∧
      ∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N ≤
        C * (n N : ℝ) * Real.log (n N) := by
  obtain ⟨C1, hC1pos, hC1⟩ := Asymptotics.isBigO_iff'.mp hmn
  obtain ⟨C2, hC2⟩ := hX2; let C2' := max C2 1
  have hC2'_pos : 0 < C2' := lt_max_of_lt_right zero_lt_one
  refine ⟨C1 * C2', mul_nonneg hC1pos.le hC2'_pos.le, ?_⟩
  filter_upwards [hC1, hC2, hn.eventually_ge_atTop 2] with N hN_mn hN_X2 hNn i
  have hG : ∀ j, AEMeasurable (G N j) (P N) := fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
  have hm_le : (m N : ℝ) ≤ C1 * ((n N : ℝ) * Real.log (n N)) := by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n N by exact_mod_cast (by omega : 1 ≤ n N))
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) hlog)] using hN_mn
  have hprod_le : (m N : ℝ) * secondMomentVal (n N) (m N) (P N) (G N) ≤
      C1 * C2' * (n N : ℝ) * Real.log (n N) :=
    ((mul_le_mul_of_nonneg_left (hN_X2.trans (le_max_left C2 1)) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hm_le hC2'_pos.le)).trans_eq (by ring)
  exact ⟨(sq_integral_nonIsolatedCount_le_sum hG i).trans hprod_le,
    (integral_descFactorial_nonIsolatedCount_le_sum hG i).trans hprod_le⟩

/-- Under `n → ∞` and `m = o(n^2)`, `(m * c) / (n * (n - 1)) → 0`. -/
theorem tendsto_mul_div_sub_one_zero {n m : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2)) (c : ℝ) :
    Tendsto (fun N ↦ (m N : ℝ) * c / ((n N : ℝ) * ((n N : ℝ) - 1))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ 1 - 1 / (n N : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  have h2 := (h1.inv₀ (by norm_num : (1 - 0 : ℝ) ≠ 0))
  rw [sub_zero, inv_one] at h2
  have hp := ((hmn.tendsto_div_nhds_zero.mul (tendsto_const_nhds (x := c))).mul h2)
  rw [zero_mul, zero_mul] at hp
  refine hp.congr' (by
    filter_upwards [hn.eventually_ge_atTop 2] with N hNn
    have hn0 : (n N : ℝ) ≠ 0 := by exact_mod_cast (by omega : n N ≠ 0)
    have hn1 : (n N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
      linarith
    field_simp [hn0, hn1])

/-- Under `n → ∞`, `m = o(n^2)`, and bounded second moment, `max_i (x_i / n) → 0` and
`max_i (z_i / (n * (n - 1))) → 0`. -/
theorem tendsto_max_mean_div_eq_zero {n m : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {G : ∀ N, Fin (m N) → Ω N → SimpleGraph (Fin (n N))}
    (hn : Tendsto n atTop atTop)
    (hmn : (fun N ↦ (m N : ℝ)) =o[atTop] (fun N ↦ (n N : ℝ) ^ 2))
    (hSymm : ∀ N (i : Fin (m N)) (π : Equiv.Perm (Fin (n N))),
      IdentDistrib (fun ω ↦ (G N i ω).comap π) (G N i) (P N) (P N))
    (hX2 : IsBoundedUnder (· ≤ ·) atTop (fun N ↦ secondMomentVal (n N) (m N) (P N) (G N))) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ N, 0 ≤ δ N) ∧ ∀ᶠ N in atTop, ∀ i : Fin (m N),
      (∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ) ≤ δ N ∧
      (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
        ((n N : ℝ) * ((n N : ℝ) - 1)) ≤ δ N := by
  obtain ⟨C, hC⟩ := hX2; let C' := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right zero_lt_one
  let r : ℕ → ℝ := fun N ↦ (m N : ℝ) * C' / ((n N : ℝ) * ((n N : ℝ) - 1))
  let δ : ℕ → ℝ := fun N ↦ max (Real.sqrt (max (r N) 0)) (max (r N) 0)
  have hr_pos : Tendsto (fun N ↦ max (r N) 0) atTop (𝓝 0) := by
    simpa only [max_self] using
      (tendsto_mul_div_sub_one_zero hn hmn C').max (tendsto_const_nhds (x := (0 : ℝ)))
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N ↦ Real.sqrt (max (r N) 0)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hr_pos
    rw [Real.sqrt_zero] at hsqrt
    simpa only [δ, max_self] using hsqrt.max hr_pos
  refine ⟨δ, hδ_lim, fun N ↦ le_max_of_le_left (Real.sqrt_nonneg _), ?_⟩
  filter_upwards [hC, hn.eventually_ge_atTop 2] with N hN_X2 hNn i
  have hG : ∀ j, AEMeasurable (G N j) (P N) := fun j ↦ (hSymm N j (Equiv.refl _)).aemeasurable_snd
  have hn_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast (by omega : 0 < n N)
  have hn1_pos : (0 : ℝ) < (n N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n N : ℝ) := by exact_mod_cast hNn
    linarith
  have hmX2_le := mul_le_mul_of_nonneg_left (hN_X2.trans (le_max_left C 1)) (Nat.cast_nonneg (m N))
  have hsq : ((∫ ω, (nonIsolatedCount (G N i ω) : ℝ) ∂P N) / (n N : ℝ)) ^ 2 ≤ r N := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right ((sq_integral_nonIsolatedCount_le_sum hG i).trans hmX2_le)
      (sq_nonneg _)).trans (div_le_div_of_nonneg_left
        (mul_nonneg (Nat.cast_nonneg _) hC'_pos.le) (mul_pos hn_pos hn1_pos) (by nlinarith))
  have hz : (∫ ω, (Nat.descFactorial (nonIsolatedCount (G N i ω)) 2 : ℝ) ∂P N) /
      ((n N : ℝ) * ((n N : ℝ) - 1)) ≤ r N :=
    div_le_div_of_nonneg_right ((integral_descFactorial_nonIsolatedCount_le_sum hG i).trans hmX2_le)
      (mul_pos hn_pos hn1_pos).le
  exact ⟨(Real.le_sqrt_of_sq_le (hsq.trans (le_max_left _ _))).trans (le_max_left _ _),
    (hz.trans (le_max_left _ _)).trans (le_max_right _ _)⟩

end SecondMomentsAndBounds

end Papers.arxiv_2602_02166

end
