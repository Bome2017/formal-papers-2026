module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Gyenis, Miklós Rédei, Leszek
   Wroński, "Uncountably many conditionally inaccessible decisions exist in every finite
   probability space", arXiv:2605.02865, https://arxiv.org/abs/2605.02865. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02865.Defs
import Papers.arxiv_2605_02865.Existence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degrees of Conditional $p$-Inaccessibility

Formalizes Section 4 of Zalán Gyenis, Miklós Rédei, and Leszek Wroński,
*Uncountably many conditionally inaccessible decisions exist in every finite probability space*
(`arXiv:2605.02865`), together with a finite counterexample illustrating the threshold-decision
scope of Theorem 4.4 and Corollary 4.5.

## Main declarations

- `Papers.«arxiv-2605.02865».exists_separating_utility`: existence of a utility function
  `u : X → ℝ` separating all Jeffrey posteriors in `posteriorSet pStar p` by expected value
  (Step 1 of Theorem 4.4, `main.tex:472-476`).
- `Papers.«arxiv-2605.02865».inaccessibilityDegree_eq_sum_posteriorMultiplicity`: decomposition of
  `inaccessibilityDegree pStar p d` as the sum of multiplicities of posteriors with
  nonpositive expected utility (`main.tex:506-513`).
- `Papers.«arxiv-2605.02865».degrees_threshold_characterization`: threshold-decision degree
  characterization via cumulative posterior multiplicities `{K ℓ | ℓ ≤ L}` for small perturbations
  `gη = logLikelihoodRatio pStar p + η • u` (`thm:degrees`, `main.tex:448-524`).
- `Papers.«arxiv-2605.02865».full_degrees_of_injective_posterior` and
  `Papers.«arxiv-2605.02865».full_threshold_degrees_iff_injective_posterior`: realization of the
  full range `{0, …, Bell(|X|) - 2}` by threshold decisions iff `jeffreyPosterior pStar p` is
  injective on `properPartitions X` (`cor:full`, `main.tex:526-538`).
- `Papers.«arxiv-2605.02865».counterexample_degrees_arbitrary_d`: explicit `Fin 6` witness with
  injective likelihood ratio where a non-threshold decision realizes a degree outside `{K ℓ}`
  (`README.md#formalization-notes`).

## Formalization notes

Theorem 4.4(2) and Corollary 4.5 in `arXiv:2605.02865v1` characterize the degrees realized by
threshold decisions `d = gη - c`, whereas arbitrary decisions `d` with `expectedUtility pStar d > 0`
can realize subset sums of posterior multiplicities that are not initial segments in the
`gη`-ordering; see `counterexample_degrees_arbitrary_d` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_02865

open Finset

section SeparatingUtility

/-- **Step 1 of Theorem 4.4 (`thm:degrees`, `main.tex:472-476`)**:
For any finite state space `X` and probability mass functions `pStar p : PMF X`, there exists a
utility function `u : X → ℝ` whose expected values `q ↦ expectedUtility q u` are pairwise
distinct on `posteriorSet pStar p`. -/
theorem exists_separating_utility {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) :
    ∃ u : X → ℝ, Set.InjOn (fun q ↦ expectedUtility q u) (posteriorSet pStar p) := by
  classical
  let e : X ↪ ℕ := (Fintype.equivFin X).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let poly : PMF X → PMF X → Polynomial ℝ := fun q₁ q₂ ↦
    ∑ i : X, Polynomial.C ((q₁ i).toReal - (q₂ i).toReal) * Polynomial.X ^ (e i)
  have hpoly_eval : ∀ (q₁ q₂ : PMF X) (t : ℝ),
      (poly q₁ q₂).eval t =
        expectedUtility q₁ (fun i ↦ t ^ (e i)) - expectedUtility q₂ (fun i ↦ t ^ (e i)) := by
    intro q₁ q₂ t
    have hmap : (poly q₁ q₂).eval t = ∑ i : X, (Polynomial.evalRingHom t)
        (Polynomial.C ((q₁ i).toReal - (q₂ i).toReal) * Polynomial.X ^ (e i)) :=
      map_sum (Polynomial.evalRingHom t) _ _
    rw [hmap, expectedUtility_def, expectedUtility_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hpoly_ne : ∀ {q₁ q₂ : PMF X}, q₁ ≠ q₂ → poly q₁ q₂ ≠ 0 := by
    intro q₁ q₂ hne
    have hex : ∃ i₀ : X, (q₁ i₀).toReal ≠ (q₂ i₀).toReal := by
      by_contra! hall; apply hne; ext i
      exact (ENNReal.toReal_eq_toReal_iff' (q₁.apply_ne_top i) (q₂.apply_ne_top i)).mp (hall i)
    obtain ⟨i₀, hi₀⟩ := hex; intro hzero
    have hsum_coeff : ∀ s : Finset X,
        (∑ i ∈ s, Polynomial.C ((q₁ i).toReal - (q₂ i).toReal) *
          Polynomial.X ^ (e i)).coeff (e i₀) =
        ∑ i ∈ s, (Polynomial.C ((q₁ i).toReal - (q₂ i).toReal) *
          Polynomial.X ^ (e i)).coeff (e i₀) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha]
    have hcoeff : (poly q₁ q₂).coeff (e i₀) = 0 := by rw [hzero, Polynomial.coeff_zero]
    dsimp only [poly] at hcoeff; rw [hsum_coeff, Finset.sum_eq_single i₀] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        sub_eq_zero] at hcoeff; exact hi₀ hcoeff
    · intro i _ hne_i; have hne_ei : e i ≠ e i₀ := e.injective.ne hne_i
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne_ei, ↓reduceIte,
        mul_zero]
    · intro hi₀_notMem; exact absurd (Finset.mem_univ i₀) hi₀_notMem
  let pairs := (posteriorSet pStar p ×ˢ posteriorSet pStar p).filter fun s ↦ s.1 ≠ s.2
  let bad : Finset ℝ := pairs.biUnion fun s ↦ (poly s.1 s.2).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i ↦ t ^ (e i), fun q₁ hq₁ q₂ hq₂ heq ↦ ?_⟩
  by_contra hne
  have hmem_pairs : (q₁, q₂) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
  have hroot : t ∈ (poly q₁ q₂).roots := by
    rw [Polynomial.mem_roots (hpoly_ne hne), Polynomial.IsRoot, hpoly_eval]
    dsimp only at heq; rw [heq, sub_self]
  exact ht (Finset.mem_biUnion.mpr ⟨(q₁, q₂), hmem_pairs, Multiset.mem_toFinset.mpr hroot⟩)

end SeparatingUtility

section DegreeCharacterization

/-- For any utility difference `d : X → ℝ`, `inaccessibilityDegree pStar p d` equals the sum of
multiplicities `posteriorMultiplicity pStar p q` over posteriors `q ∈ posteriorSet pStar p` with
`expectedUtility q d ≤ 0` (`main.tex:506-513`, `main.tex:522-523`). -/
theorem inaccessibilityDegree_eq_sum_posteriorMultiplicity {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (d : X → ℝ) :
    inaccessibilityDegree pStar p d =
      ∑ q ∈ (posteriorSet pStar p).filter (fun q ↦ expectedUtility q d ≤ 0),
        posteriorMultiplicity pStar p q := by
  classical
  rw [inaccessibilityDegree_def]; simp_rw [posteriorMultiplicity_def]; rw [← Finset.card_biUnion]
  · congr 1; ext P
    simp only [mem_inaccessibleSet, Finset.mem_biUnion, Finset.mem_filter, mem_posteriorSet]
    exact ⟨fun ⟨hP, hd⟩ ↦ ⟨jeffreyPosterior pStar p P, ⟨⟨P, hP, rfl⟩, hd⟩, hP, rfl⟩,
      fun ⟨_, ⟨_, hd⟩, hP, rfl⟩ ↦ ⟨hP, hd⟩⟩
  · intro q₁ _ q₂ _ hq; rw [Function.onFun, Finset.disjoint_left]; intro P h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂; exact hq (h₁.2.symm.trans h₂.2)

private lemma properPartitions_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) : (properPartitions X).Nonempty := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  let B₁ : Finset X := {x₀}; let B₂ : Finset X := Finset.univ.erase x₀
  have hB₂_ne : B₂.Nonempty := by
    obtain ⟨x₁, hx₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card X) x₀
    exact ⟨x₁, Finset.mem_erase.mpr ⟨hx₁, Finset.mem_univ x₁⟩⟩
  have hne12 : B₁ ≠ B₂ := fun h ↦
    (Finset.mem_erase.mp (h ▸ Finset.mem_singleton_self x₀ : x₀ ∈ B₂)).1 rfl
  let P₀ : Finpartition (Finset.univ : Finset X) :=
    { parts := {B₁, B₂}
      supIndep := by rw [Finset.supIndep_pair hne12]; simp [B₁, B₂, Finset.disjoint_singleton_left]
      sup_parts := by ext x; simp [B₁, B₂]
      bot_notMem := by simp [B₁, hB₂_ne.ne_empty.symm] }
  refine ⟨P₀, mem_properPartitions.mpr ?_⟩; simp [P₀, Finset.card_pair hne12]; omega

private lemma posteriorSet_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (pStar p : PMF X) : (posteriorSet pStar p).Nonempty := by
  obtain ⟨P, hP⟩ := properPartitions_nonempty hX
  exact ⟨jeffreyPosterior pStar p P, mem_posteriorSet.mpr ⟨P, hP, rfl⟩⟩

private lemma exists_equiv_posteriorSet_strictMono {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) (f : X → ℝ)
    (hinj : Set.InjOn (fun q ↦ expectedUtility q f) (posteriorSet pStar p)) :
    ∃ q : Fin (posteriorSet pStar p).card ≃ posteriorSet pStar p,
      ∀ j₁ j₂ : Fin (posteriorSet pStar p).card, j₁ < j₂ →
        expectedUtility (q j₁).1 f < expectedUtility (q j₂).1 f := by
  classical
  let Q := posteriorSet pStar p
  let vals : Finset ℝ := Q.image (fun s ↦ expectedUtility s f)
  have hcard : vals.card = Q.card := Finset.card_image_of_injOn hinj
  let eVal : Fin vals.card ≃o vals := vals.orderIsoOfFin rfl
  have hmem_Q : ∀ v : vals, ∃ s ∈ Q, expectedUtility s f = v.1 := by
    intro v
    obtain ⟨s, hs, hsv⟩ := Finset.mem_image.mp v.2
    exact ⟨s, hs, hsv⟩
  let toQ : vals → Q := fun v ↦ ⟨(hmem_Q v).choose, (hmem_Q v).choose_spec.1⟩
  have htoQ_val : ∀ v : vals, expectedUtility (toQ v).1 f = v.1 :=
    fun v ↦ (hmem_Q v).choose_spec.2
  let invQ : Q → vals := fun s ↦ ⟨expectedUtility s.1 f, Finset.mem_image_of_mem _ s.2⟩
  let hbij : vals ≃ Q :=
    { toFun := toQ
      invFun := invQ
      left_inv := fun v ↦ Subtype.ext (htoQ_val v)
      right_inv := fun s ↦ Subtype.ext (hinj (toQ (invQ s)).2 s.2 (htoQ_val (invQ s))) }
  let q : Fin Q.card ≃ Q := (finCongr hcard.symm).trans (eVal.toEquiv.trans hbij)
  refine ⟨q, fun j₁ j₂ hj ↦ ?_⟩
  have hlt : (eVal ((finCongr hcard.symm) j₁)).1 < (eVal ((finCongr hcard.symm) j₂)).1 :=
    eVal.strictMono hj
  have hq_val : ∀ j : Fin Q.card, (q j).1 = (toQ (eVal ((finCongr hcard.symm) j))).1 := by
    intro j; simp [q, hbij]
  rw [hq_val j₁, hq_val j₂, htoQ_val, htoQ_val]
  exact hlt

private lemma card_fin_filter_lt {L : ℕ} {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ)).card = ℓ := by
  have himg : Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ) =
      (Finset.range ℓ).attachFin (fun m hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hℓ) := by
    ext j; simp
  rw [himg, Finset.card_attachFin, Finset.card_range]

/-- **Theorem 4.4 (`thm:degrees`, `main.tex:448-524`)**:
Suppose `3 ≤ Fintype.card X`, `p` and `pStar` are strictly positive everywhere,
`likelihoodRatio pStar p` is injective, and `u : X → ℝ` separates `posteriorSet pStar p`.
Then there exists `η₀ > 0` such that for all `η` with `0 < η` and `η < η₀`, setting
`gη := fun i ↦ logLikelihoodRatio pStar p i + η * u i`:
1. `expectedUtility · gη` is injective on `posteriorSet pStar p` and satisfies
   `expectedUtility (jeffreyPosterior pStar p P) gη < expectedUtility pStar gη` for every
   `P ∈ properPartitions X`.
2. For any enumeration `q : Fin (posteriorSet pStar p).card ≃ posteriorSet pStar p` strictly
   increasing in `expectedUtility (q j).1 gη` and cumulative multiplicities
   `K ℓ := ∑ j ∈ Finset.univ.filter (fun j ↦ j.1 < ℓ), posteriorMultiplicity pStar p (q j).1`,
   the set of degrees realized by threshold decisions `fun i ↦ gη i - c` with
   `0 < expectedUtility pStar (fun i ↦ gη i - c)` equals
   `{K ℓ | ℓ ≤ (posteriorSet pStar p).card}`. -/
theorem degrees_threshold_characterization {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p))
    {u : X → ℝ} (hu : Set.InjOn (fun q ↦ expectedUtility q u) (posteriorSet pStar p)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      let gη : X → ℝ := fun i ↦ logLikelihoodRatio pStar p i + η * u i
      (Set.InjOn (fun q ↦ expectedUtility q gη) (posteriorSet pStar p) ∧
        ∀ P ∈ properPartitions X,
          expectedUtility (jeffreyPosterior pStar p P) gη < expectedUtility pStar gη) ∧
      (∀ q : Fin (posteriorSet pStar p).card ≃ posteriorSet pStar p,
        (∀ j₁ j₂ : Fin (posteriorSet pStar p).card, j₁ < j₂ →
          expectedUtility (q j₁).1 gη < expectedUtility (q j₂).1 gη) →
        let K : ℕ → ℕ := fun ℓ ↦
          ∑ j ∈ Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < ℓ),
            posteriorMultiplicity pStar p (q j).1
        {inaccessibilityDegree pStar p (fun i ↦ gη i - c) |
          (c : ℝ) (_ : 0 < expectedUtility pStar (fun i ↦ gη i - c))} =
          {K ℓ | ℓ ≤ (posteriorSet pStar p).card}) := by
  classical
  let Q := posteriorSet pStar p
  have hQ_ne : Q.Nonempty := posteriorSet_nonempty hX pStar p
  let g := logLikelihoodRatio pStar p
  have hlt_all : ∀ s ∈ Q, expectedUtility s g < expectedUtility pStar g := by
    intro s hs
    obtain ⟨P, hP, rfl⟩ := mem_posteriorSet.mp hs
    exact expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt hp hpStar hr hP
  let M : ℝ := Q.sup' hQ_ne (fun s ↦ expectedUtility s g)
  have hM_lt : M < expectedUtility pStar g := (Finset.sup'_lt_iff hQ_ne).mpr hlt_all
  let δ : ℝ := expectedUtility pStar g - M
  have hδ_pos : 0 < δ := sub_pos.mpr hM_lt
  let R : ℝ := Q.sup' hQ_ne (fun s ↦ |expectedUtility s u|) + |expectedUtility pStar u| + 1
  have hR_pos : 0 < R := by
    have ⟨s₀, hs₀⟩ := hQ_ne
    have h1 : 0 ≤ Q.sup' hQ_ne (fun s ↦ |expectedUtility s u|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun s ↦ |expectedUtility s u|) hs₀)
    have h2 : 0 ≤ |expectedUtility pStar u| := abs_nonneg _
    linarith
  let pairs := (Q ×ˢ Q).filter fun s ↦ s.1 ≠ s.2 ∧ expectedUtility s.1 g ≠ expectedUtility s.2 g
  let ηSep : ℝ := if hpairs : pairs.Nonempty then
    pairs.inf' hpairs fun s ↦
      |expectedUtility s.1 g - expectedUtility s.2 g| /
        (|expectedUtility s.1 u - expectedUtility s.2 u| + 1)
    else 1
  have hηSep_pos : 0 < ηSep := by
    dsimp only [ηSep]
    split_ifs with hpairs
    · rw [Finset.lt_inf'_iff]
      intro s hs
      have hne_g : expectedUtility s.1 g ≠ expectedUtility s.2 g := (Finset.mem_filter.mp hs).2.2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_g))
        (by linarith [abs_nonneg (expectedUtility s.1 u - expectedUtility s.2 u)])
    · exact zero_lt_one
  refine ⟨min (δ / (2 * R)) ηSep, lt_min (div_pos hδ_pos (by linarith)) hηSep_pos, ?_⟩
  intro η hη_pos hη_lt
  have hη_bound1 : η < δ / (2 * R) := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_bound2 : η < ηSep := lt_of_lt_of_le hη_lt (min_le_right _ _)
  dsimp only
  let gη : X → ℝ := fun i ↦ g i + η * u i
  have hgη_apply : ∀ q' : PMF X, expectedUtility q' gη =
      expectedUtility q' g + η * expectedUtility q' u := by
    intro q'; simp only [gη, expectedUtility_add, expectedUtility_const_mul]
  have hinj_gη : Set.InjOn (fun q' ↦ expectedUtility q' gη) Q := by
    intro q₁ hq₁ q₂ hq₂ heq
    by_contra hne
    dsimp only at heq
    rw [hgη_apply q₁, hgη_apply q₂] at heq
    by_cases hgeq : expectedUtility q₁ g = expectedUtility q₂ g
    · exact hne (hu hq₁ hq₂ (mul_left_cancel₀ hη_pos.ne' (by linarith)))
    · have hmem_pairs : (q₁, q₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne, hgeq⟩
      have hsep_le : ηSep ≤ |expectedUtility q₁ g - expectedUtility q₂ g| /
          (|expectedUtility q₁ u - expectedUtility q₂ u| + 1) := by
        have hpairs : pairs.Nonempty := ⟨(q₁, q₂), hmem_pairs⟩
        dsimp only [ηSep]
        split_ifs
        exact Finset.inf'_le _ hmem_pairs
      have hlt_div : η < |expectedUtility q₁ g - expectedUtility q₂ g| /
          (|expectedUtility q₁ u - expectedUtility q₂ u| + 1) := lt_of_lt_of_le hη_bound2 hsep_le
      have hden_pos : 0 < |expectedUtility q₁ u - expectedUtility q₂ u| + 1 := by
        linarith [abs_nonneg (expectedUtility q₁ u - expectedUtility q₂ u)]
      have hmul_lt : η * (|expectedUtility q₁ u - expectedUtility q₂ u| + 1) <
          |expectedUtility q₁ g - expectedUtility q₂ g| := (lt_div_iff₀ hden_pos).mp hlt_div
      have habs_eq : |expectedUtility q₁ g - expectedUtility q₂ g| =
          η * |expectedUtility q₁ u - expectedUtility q₂ u| := by
        have hdiff : expectedUtility q₁ g - expectedUtility q₂ g =
            -(η * (expectedUtility q₁ u - expectedUtility q₂ u)) := by linarith
        rw [hdiff, abs_neg, abs_mul, abs_of_pos hη_pos]
      nlinarith
  have hlt_gη : ∀ P ∈ properPartitions X,
      expectedUtility (jeffreyPosterior pStar p P) gη < expectedUtility pStar gη := by
    intro P hP
    let s := jeffreyPosterior pStar p P
    have hs : s ∈ Q := mem_posteriorSet.mpr ⟨P, hP, rfl⟩
    have hsg_le : expectedUtility s g ≤ M := Finset.le_sup' (fun q' ↦ expectedUtility q' g) hs
    have hsu_abs : |expectedUtility s u| ≤ R := by
      have hle := Finset.le_sup' (fun q' ↦ |expectedUtility q' u|) hs
      have hp_abs : 0 ≤ |expectedUtility pStar u| := abs_nonneg _
      dsimp only [R]; linarith
    have hpu_abs : |expectedUtility pStar u| ≤ R := by
      have ⟨s₀, hs₀⟩ := hQ_ne
      have hle : 0 ≤ Q.sup' hQ_ne (fun q' ↦ |expectedUtility q' u|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun q' ↦ |expectedUtility q' u|) hs₀)
      dsimp only [R]; linarith
    have hsu_le : expectedUtility s u ≤ R := (abs_le.mp hsu_abs).2
    have hpu_ge : -R ≤ expectedUtility pStar u := (abs_le.mp hpu_abs).1
    have hηR : η * R < δ / 2 := by
      have h := (lt_div_iff₀ (by linarith : 0 < 2 * R)).mp hη_bound1; linarith
    have h1 : η * expectedUtility s u ≤ η * R := mul_le_mul_of_nonneg_left hsu_le hη_pos.le
    have h2 : -(η * R) ≤ η * expectedUtility pStar u := by
      have := mul_le_mul_of_nonneg_left hpu_ge hη_pos.le; linarith
    rw [hgη_apply s, hgη_apply pStar]
    dsimp only [δ] at hηR; linarith
  refine ⟨⟨hinj_gη, hlt_gη⟩, ?_⟩
  intro q hq_mono
  let L := Q.card
  have hL_pos : 0 < L := Finset.Nonempty.card_pos hQ_ne
  let K : ℕ → ℕ := fun ℓ ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ),
      posteriorMultiplicity pStar p (q j).1
  have hdeg_eq : ∀ c : ℝ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ expectedUtility (q j).1 gη ≤ c),
        posteriorMultiplicity pStar p (q j).1 =
      inaccessibilityDegree pStar p (fun i ↦ gη i - c) := by
    intro c
    rw [inaccessibilityDegree_eq_sum_posteriorMultiplicity]
    have hsub_util : ∀ s : PMF X,
        expectedUtility s (fun i ↦ gη i - c) = expectedUtility s gη - c := fun s ↦ by
      rw [expectedUtility_sub, expectedUtility_const]
    simp_rw [hsub_util, sub_nonpos]
    refine Finset.sum_nbij (fun j : Fin L ↦ (q j).1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨(q j).2, hj.2⟩
    · intro j₁ _ j₂ _ heq
      exact q.injective (Subtype.ext heq)
    · intro s hs
      rw [Finset.coe_filter, Set.mem_ofPred_eq] at hs
      obtain ⟨j, hj⟩ := q.surjective ⟨s, hs.1⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simpa [hj] using hs.2⟩,
        congrArg Subtype.val hj⟩
    · intro j _; rfl
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, _, rfl⟩
    rw [← hdeg_eq c]
    let S : Finset (Fin L) :=
      Finset.univ.filter (fun j : Fin L ↦ expectedUtility (q j).1 gη ≤ c)
    refine ⟨S.card, (Finset.card_le_univ S).trans_eq (Fintype.card_fin L), ?_⟩
    have hST : S = Finset.univ.filter (fun j : Fin L ↦ j.1 < S.card) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra! hge
        have hsub : Finset.univ.filter (fun i : Fin L ↦ i.1 ≤ j.1) ⊆ S := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ i, ?_⟩
          rcases eq_or_lt_of_le hi.2 with heq | hlt
          · have hij : i = j := Fin.ext heq; subst hij; exact hj.2
          · exact le_trans (hq_mono i j hlt).le hj.2
        have hcard_le := Finset.card_le_card hsub
        have hcard_eq : (Finset.univ.filter (fun i : Fin L ↦ i.1 ≤ j.1)).card = j.1 + 1 := by
          have h1 : (Finset.univ.filter (fun i : Fin L ↦ i.1 ≤ j.1)) =
              Finset.univ.filter (fun i : Fin L ↦ i.1 < j.1 + 1) := by ext i; simp
          rw [h1, card_fin_filter_lt (by omega)]
        omega
      · rw [card_fin_filter_lt ((Finset.card_le_univ S).trans_eq (Fintype.card_fin L))]
    congr 1
    exact hST.symm
  · rintro ⟨ℓ, hℓ, rfl⟩
    by_cases hℓ0 : ℓ = 0
    · subst hℓ0
      let j₀ : Fin L := ⟨0, hL_pos⟩
      let c : ℝ := expectedUtility (q j₀).1 gη - 1
      have hc_lt_j₀ : c < expectedUtility (q j₀).1 gη := by dsimp only [c]; linarith
      obtain ⟨P₀, hP₀, hq₀⟩ := mem_posteriorSet.mp (q j₀).2
      have hj₀_lt_p : expectedUtility (q j₀).1 gη < expectedUtility pStar gη := by
        rw [← hq₀]; exact hlt_gη P₀ hP₀
      refine ⟨c, by rw [expectedUtility_sub, expectedUtility_const]; linarith, ?_⟩
      rw [← hdeg_eq c]
      have hfilt : Finset.univ.filter (fun j : Fin L ↦ expectedUtility (q j).1 gη ≤ c) =
          Finset.univ.filter (fun j : Fin L ↦ j.1 < 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_lt_zero, iff_false, not_le]
        rcases eq_or_lt_of_le (Nat.zero_le j.1) with h0 | hpos
        · have hj_eq : j = j₀ := Fin.ext h0.symm
          rw [hj_eq]; exact hc_lt_j₀
        · exact lt_trans hc_lt_j₀ (hq_mono j₀ j hpos)
      rw [hfilt]
    · by_cases hℓL : ℓ < L
      · let jPrev : Fin L := ⟨ℓ - 1, by omega⟩
        let jNext : Fin L := ⟨ℓ, hℓL⟩
        have hu_lt : expectedUtility (q jPrev).1 gη < expectedUtility (q jNext).1 gη :=
          hq_mono jPrev jNext (show ℓ - 1 < ℓ by omega)
        let c : ℝ := (expectedUtility (q jPrev).1 gη + expectedUtility (q jNext).1 gη) / 2
        obtain ⟨Pnext, hPnext, hqnext⟩ := mem_posteriorSet.mp (q jNext).2
        have hnext_lt_p : expectedUtility (q jNext).1 gη < expectedUtility pStar gη := by
          rw [← hqnext]; exact hlt_gη Pnext hPnext
        refine ⟨c, by rw [expectedUtility_sub, expectedUtility_const]; dsimp only [c]; linarith, ?_⟩
        rw [← hdeg_eq c]
        have hfilt : Finset.univ.filter (fun j : Fin L ↦ expectedUtility (q j).1 gη ≤ c) =
            Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hle
            by_contra! hge
            rcases eq_or_lt_of_le (show jNext ≤ j from hge) with heq | hlt
            · rw [← heq] at hle; dsimp only [c] at hle; linarith
            · have := hq_mono jNext j hlt; dsimp only [c] at hle; linarith
          · intro hlt
            rcases eq_or_lt_of_le (show j ≤ jPrev by change j.1 ≤ ℓ - 1; omega) with heq | hlt2
            · rw [heq]; dsimp only [c]; linarith
            · have := hq_mono j jPrev hlt2; dsimp only [c]; linarith
        rw [hfilt]
      · have hℓ_eq : ℓ = L := le_antisymm hℓ (not_lt.mp hℓL)
        subst hℓ_eq
        let jLast : Fin L := ⟨L - 1, by omega⟩
        obtain ⟨Plast, hPlast, hqlast⟩ := mem_posteriorSet.mp (q jLast).2
        have hlast_lt_p : expectedUtility (q jLast).1 gη < expectedUtility pStar gη := by
          rw [← hqlast]; exact hlt_gη Plast hPlast
        let c : ℝ := (expectedUtility (q jLast).1 gη + expectedUtility pStar gη) / 2
        refine ⟨c, by rw [expectedUtility_sub, expectedUtility_const]; dsimp only [c]; linarith, ?_⟩
        rw [← hdeg_eq c]
        have hfilt : Finset.univ.filter (fun j : Fin L ↦ expectedUtility (q j).1 gη ≤ c) =
            Finset.univ.filter (fun j : Fin L ↦ j.1 < L) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.isLt, iff_true]
          rcases eq_or_lt_of_le (show j ≤ jLast by change j.1 ≤ L - 1; omega) with heq | hlt
          · rw [heq]; dsimp only [c]; linarith
          · have := hq_mono j jLast hlt; dsimp only [c]; linarith
        rw [hfilt]

end DegreeCharacterization

section FullDegreeRange

private lemma posteriorMultiplicity_eq_one_iff_injective {X : Type*} [Fintype X] [DecidableEq X]
    (pStar p : PMF X) :
    (∀ q ∈ posteriorSet pStar p, posteriorMultiplicity pStar p q = 1) ↔
      Set.InjOn (jeffreyPosterior pStar p) (properPartitions X) := by
  classical
  constructor
  · intro hmult P₁ hP₁ P₂ hP₂ heq
    have hq : jeffreyPosterior pStar p P₁ ∈ posteriorSet pStar p :=
      mem_posteriorSet.mpr ⟨P₁, hP₁, rfl⟩
    have hm1 := hmult _ hq
    rw [posteriorMultiplicity_def] at hm1
    exact Finset.card_le_one.mp hm1.le P₁ (Finset.mem_filter.mpr ⟨hP₁, rfl⟩)
      P₂ (Finset.mem_filter.mpr ⟨hP₂, heq.symm⟩)
  · intro hinj q hq
    obtain ⟨P₀, hP₀, rfl⟩ := mem_posteriorSet.mp hq
    rw [posteriorMultiplicity_def]
    have heq_set : (properPartitions X).filter
        (fun P ↦ jeffreyPosterior pStar p P = jeffreyPosterior pStar p P₀) = {P₀} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hP, h⟩ ↦ hinj hP hP₀ h, fun h ↦ by subst h; exact ⟨hP₀, rfl⟩⟩
    rw [heq_set, Finset.card_singleton]

private lemma card_posteriorSet_eq_of_injOn {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (pStar p : PMF X)
    (hinj : Set.InjOn (jeffreyPosterior pStar p) (properPartitions X)) :
    (posteriorSet pStar p).card = Nat.bell (Fintype.card X) - 2 := by
  have hbij : (properPartitions X).card = (posteriorSet pStar p).card :=
    Finset.card_bij (fun P _ ↦ jeffreyPosterior pStar p P)
      (fun P hP ↦ mem_posteriorSet.mpr ⟨P, hP, rfl⟩) hinj
      (fun _ hq ↦ by obtain ⟨P, hP, hPq⟩ := mem_posteriorSet.mp hq; exact ⟨P, hP, hPq⟩)
  rw [← hbij, card_properPartitions hX]

private lemma exists_threshold_of_injective_posterior_at {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hinj : Set.InjOn (jeffreyPosterior pStar p) (properPartitions X))
    {gη : X → ℝ}
    (hinj_gη : Set.InjOn (fun q ↦ expectedUtility q gη) (posteriorSet pStar p))
    (hdeg_set : ∀ q : Fin (posteriorSet pStar p).card ≃ posteriorSet pStar p,
      (∀ j₁ j₂ : Fin (posteriorSet pStar p).card, j₁ < j₂ →
        expectedUtility (q j₁).1 gη < expectedUtility (q j₂).1 gη) →
      let K : ℕ → ℕ := fun ℓ ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < ℓ),
          posteriorMultiplicity pStar p (q j).1
      {inaccessibilityDegree pStar p (fun i ↦ gη i - c) |
        (c : ℝ) (_ : 0 < expectedUtility pStar (fun i ↦ gη i - c))} =
        {K ℓ | ℓ ≤ (posteriorSet pStar p).card})
    {k : ℕ} (hk : k ≤ Nat.bell (Fintype.card X) - 2) :
    ∃ c : ℝ, 0 < expectedUtility pStar (fun i ↦ gη i - c) ∧
      inaccessibilityDegree pStar p (fun i ↦ gη i - c) = k := by
  obtain ⟨q, hq_mono⟩ := exists_equiv_posteriorSet_strictMono pStar p gη hinj_gη
  have hset := hdeg_set q hq_mono
  have hcard_Q := card_posteriorSet_eq_of_injOn hX pStar p hinj
  have hmult1 := (posteriorMultiplicity_eq_one_iff_injective pStar p).mpr hinj
  have hkL : k ≤ (posteriorSet pStar p).card := by omega
  have hmem : (∑ j ∈ Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < k),
      posteriorMultiplicity pStar p (q j).1) ∈
      {inaccessibilityDegree pStar p (fun i ↦ gη i - c) |
        (c : ℝ) (_ : 0 < expectedUtility pStar (fun i ↦ gη i - c))} := by
    rw [hset]; exact ⟨k, hkL, rfl⟩
  obtain ⟨c, hc_pos, hc_deg⟩ := hmem
  refine ⟨c, hc_pos, hc_deg.trans ?_⟩
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < k),
          posteriorMultiplicity pStar p (q j).1
      = ∑ _ ∈ Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < k), 1 :=
        Finset.sum_congr rfl fun j _ ↦ hmult1 (q j).1 (q j).2
    _ = (Finset.univ.filter (fun j : Fin (posteriorSet pStar p).card ↦ j.1 < k)).card := by simp
    _ = k := card_fin_filter_lt hkL

/-- **Corollary 4.5 (sufficiency direction, `cor:full`, `main.tex:526-538`)**:
When `3 ≤ Fintype.card X`, `p` and `pStar` are strictly positive everywhere,
`likelihoodRatio pStar p` is injective, and `jeffreyPosterior pStar p` is injective on
`properPartitions X`, every degree `k ≤ Nat.bell (Fintype.card X) - 2` is realized by a threshold
decision `d = gη - c` with `0 < expectedUtility pStar d`. -/
theorem full_degrees_of_injective_posterior {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p))
    (hinj : Set.InjOn (jeffreyPosterior pStar p) (properPartitions X)) :
    ∃ (u : X → ℝ) (η₀ : ℝ), 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      let gη : X → ℝ := fun i ↦ logLikelihoodRatio pStar p i + η * u i
      ∀ k ≤ Nat.bell (Fintype.card X) - 2,
        ∃ c : ℝ, 0 < expectedUtility pStar (fun i ↦ gη i - c) ∧
          inaccessibilityDegree pStar p (fun i ↦ gη i - c) = k := by
  classical
  obtain ⟨u, hu⟩ := exists_separating_utility pStar p
  obtain ⟨η₀, hη₀_pos, hchar⟩ := degrees_threshold_characterization hX hp hpStar hr hu
  refine ⟨u, η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  obtain ⟨⟨hinj_gη, _⟩, hdeg_set⟩ := hchar η hη_pos hη_lt
  exact fun k hk ↦ exists_threshold_of_injective_posterior_at hX hinj hinj_gη hdeg_set hk

/-- **Corollary 4.5 (full equivalence, `cor:full`, `main.tex:526-538`)**:
Under the hypotheses of Theorem 4.4, every degree `k ≤ Nat.bell (Fintype.card X) - 2` is
realized by a threshold decision `fun i ↦ gη i - c` with
`0 < expectedUtility pStar (fun i ↦ gη i - c)` if and only if `jeffreyPosterior pStar p` is
injective on `properPartitions X` (equivalently, every posterior in `posteriorSet pStar p` has
multiplicity `1`). -/
theorem full_threshold_degrees_iff_injective_posterior {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X}
    (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p))
    {u : X → ℝ} (hu : Set.InjOn (fun q ↦ expectedUtility q u) (posteriorSet pStar p)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      let gη : X → ℝ := fun i ↦ logLikelihoodRatio pStar p i + η * u i
      ((∀ k ≤ Nat.bell (Fintype.card X) - 2,
          ∃ c : ℝ, 0 < expectedUtility pStar (fun i ↦ gη i - c) ∧
            inaccessibilityDegree pStar p (fun i ↦ gη i - c) = k) ↔
        Set.InjOn (jeffreyPosterior pStar p) (properPartitions X)) ∧
      (Set.InjOn (jeffreyPosterior pStar p) (properPartitions X) ↔
        ∀ q ∈ posteriorSet pStar p, posteriorMultiplicity pStar p q = 1) := by
  classical
  obtain ⟨η₀, hη₀_pos, hchar⟩ := degrees_threshold_characterization hX hp hpStar hr hu
  refine ⟨η₀, hη₀_pos, fun η hη_pos hη_lt ↦ ?_⟩
  obtain ⟨⟨hinj_gη, _⟩, hdeg_set⟩ := hchar η hη_pos hη_lt
  obtain ⟨q, hq_mono⟩ := exists_equiv_posteriorSet_strictMono pStar p
    (fun i ↦ logLikelihoodRatio pStar p i + η * u i) hinj_gη
  have hset := hdeg_set q hq_mono
  have hequiv23 := (posteriorMultiplicity_eq_one_iff_injective pStar p).symm
  refine ⟨?_, hequiv23⟩
  constructor
  · intro hall
    rw [hequiv23]
    let L := (posteriorSet pStar p).card
    let K : ℕ → ℕ := fun ℓ ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ),
        posteriorMultiplicity pStar p (q j).1
    have hbell_le : Nat.bell (Fintype.card X) - 2 ≤ L := by
      let B := Nat.bell (Fintype.card X) - 2
      have hsub_set : (Finset.range (B + 1) : Set ℕ) ⊆ K '' {ℓ : ℕ | ℓ ≤ L} := by
        intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
        obtain ⟨c, hc_pos, hc_deg⟩ := hall k (by omega)
        have hmem : k ∈ {inaccessibilityDegree pStar p
            (fun i ↦ (logLikelihoodRatio pStar p i + η * u i) - c) |
          (c : ℝ) (_ : 0 < expectedUtility pStar
            (fun i ↦ (logLikelihoodRatio pStar p i + η * u i) - c))} := ⟨c, hc_pos, hc_deg⟩
        rw [hset] at hmem; obtain ⟨ℓ, hℓ, rfl⟩ := hmem; exact ⟨ℓ, hℓ, rfl⟩
      have hdom : ({ℓ : ℕ | ℓ ≤ L}).Finite := Set.finite_le_nat L
      have hncard1 := Set.ncard_le_ncard hsub_set (hdom.image K)
      have hncard2 := Set.ncard_image_le (f := K) hdom
      have hrange_ncard : (Finset.range (B + 1) : Set ℕ).ncard = B + 1 := by
        rw [Set.ncard_coe_finset, Finset.card_range]
      have hIic_ncard : ({ℓ : ℕ | ℓ ≤ L}).ncard = L + 1 := by
        have hcoe : ({ℓ : ℕ | ℓ ≤ L}) = (Finset.range (L + 1) : Set ℕ) := by ext ℓ; simp
        rw [hcoe, Set.ncard_coe_finset, Finset.card_range]
      omega
    have hsum_eq : ∑ j : Fin L, posteriorMultiplicity pStar p (q j).1 =
        Nat.bell (Fintype.card X) - 2 := by
      rw [Equiv.sum_comp q (fun s : posteriorSet pStar p ↦ posteriorMultiplicity pStar p s.1),
        Finset.sum_coe_sort (posteriorSet pStar p) (posteriorMultiplicity pStar p),
        sum_posteriorMultiplicity hX]
    have hge1 : ∀ j : Fin L, 1 ≤ posteriorMultiplicity pStar p (q j).1 := fun j ↦ by
      obtain ⟨P₀, hP₀, hq₀⟩ := mem_posteriorSet.mp (q j).2
      rw [posteriorMultiplicity_def]
      exact Finset.card_pos.mpr ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, hq₀⟩⟩
    intro s hs; obtain ⟨j₀, hj₀⟩ := q.surjective ⟨s, hs⟩
    have hj₀_val : (q j₀).1 = s := congrArg Subtype.val hj₀
    rw [← hj₀_val]; by_contra hne1
    have hge2 : 2 ≤ posteriorMultiplicity pStar p (q j₀).1 := by have := hge1 j₀; omega
    have hsum_ge : L + 1 ≤ ∑ j : Fin L, posteriorMultiplicity pStar p (q j).1 := by
      have hterm_ge : ∀ j ∈ (Finset.univ : Finset (Fin L)),
          (if j = j₀ then 2 else 1) ≤ posteriorMultiplicity pStar p (q j).1 := by
        intro j _; split_ifs with h
        · subst h; exact hge2
        · exact hge1 j
      have hsum_ite : ∑ j ∈ (Finset.univ : Finset (Fin L)), (if j = j₀ then 2 else 1) = L + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
        have hrest : ∑ j ∈ (Finset.univ : Finset (Fin L)).erase j₀,
            (if j = j₀ then 2 else 1) = L - 1 := by
          calc ∑ j ∈ (Finset.univ : Finset (Fin L)).erase j₀, (if j = j₀ then 2 else 1)
              = ∑ _ ∈ (Finset.univ : Finset (Fin L)).erase j₀, 1 := Finset.sum_congr rfl fun j hj ↦
                ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.ne_of_mem_erase hj))
            _ = ((Finset.univ : Finset (Fin L)).erase j₀).card := by simp
            _ = L - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
        rw [hrest]
        have hL1 : 1 ≤ L := by obtain ⟨j⟩ := q.surjective ⟨s, hs⟩; exact Fin.pos j
        omega
      calc L + 1 = ∑ j ∈ (Finset.univ : Finset (Fin L)), (if j = j₀ then 2 else 1) :=
            hsum_ite.symm
        _ ≤ ∑ j : Fin L, posteriorMultiplicity pStar p (q j).1 := Finset.sum_le_sum hterm_ge
    omega
  · exact fun hinj k hk ↦ exists_threshold_of_injective_posterior_at hX hinj hinj_gη hdeg_set hk

end FullDegreeRange

section Counterexample

private def ceWeights : Fin 6 → ℕ := ![1, 39, 2, 38, 3, 17]

/-- Uniform prior `p(i) = 1/6` on `Fin 6` for the counterexample to unrestricted Theorem 4.4(2). -/
noncomputable def cePrior : PMF (Fin 6) :=
  PMF.ofFintype (fun _ : Fin 6 ↦ (1 : ENNReal) / 6) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_div_cancel (by norm_num) (ENNReal.natCast_ne_top 6))

/-- Target distribution `p*(i) = ceWeights(i)/100` on `Fin 6` with injective likelihood ratio. -/
noncomputable def ceTarget : PMF (Fin 6) :=
  PMF.ofFintype (fun i : Fin 6 ↦ (ceWeights i : ENNReal) / 100) (by
    calc ∑ i : Fin 6, (ceWeights i : ENNReal) / 100
        = ((∑ i : Fin 6, ceWeights i : ℕ) : ENNReal) / 100 := by
          rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]; rfl
      _ = 100 / 100 := by rw [(by decide : ∑ i : Fin 6, ceWeights i = 100)]; norm_num
      _ = 1 := ENNReal.div_self (by norm_num) (ENNReal.natCast_ne_top 100))

private lemma toReal_cePrior_apply (i : Fin 6) : (cePrior i).toReal = 1 / 6 := by
  simp [cePrior, PMF.ofFintype_apply]

private lemma toReal_ceTarget_apply (i : Fin 6) :
    (ceTarget i).toReal = (ceWeights i : ℝ) / 100 := by
  simp [ceTarget, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- `cePrior` is strictly positive everywhere on `Fin 6`. -/
lemma cePrior_pos (i : Fin 6) : 0 < (cePrior i).toReal := by
  rw [toReal_cePrior_apply]; norm_num

/-- `ceTarget` is strictly positive everywhere on `Fin 6`. -/
lemma ceTarget_pos (i : Fin 6) : 0 < (ceTarget i).toReal := by
  rw [toReal_ceTarget_apply]; fin_cases i <;> norm_num [ceWeights]

/-- The likelihood ratio `likelihoodRatio ceTarget cePrior` is injective on `Fin 6`. -/
lemma ceLikelihoodRatio_injective : Function.Injective (likelihoodRatio ceTarget cePrior) := by
  intro i j hij
  simp only [likelihoodRatio_def, toReal_ceTarget_apply, toReal_cePrior_apply] at hij
  fin_cases i <;> fin_cases j <;> simp_all [ceWeights] <;> norm_num at hij

/-- First proper partition `P_A = {{0,1}, {2,3}, {4,5}}` of `Fin 6`. -/
def cePartA : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0, 1}, {2, 3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Second proper partition `P_B = {{0,1,2,3}, {4,5}}` of `Fin 6`. -/
def cePartB : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{0, 1, 2, 3}, {4, 5}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

/-- Multiplicity-`1` proper partition `P_uniq = {{1}, {3}, {5}, {4}, {0,2}}` of `Fin 6`. -/
def cePartUniq : Finpartition (Finset.univ : Finset (Fin 6)) where
  parts := {{1}, {3}, {5}, {4}, {0, 2}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

lemma cePartA_mem : cePartA ∈ properPartitions (Fin 6) := mem_properPartitions.mpr (by decide)
lemma cePartB_mem : cePartB ∈ properPartitions (Fin 6) := mem_properPartitions.mpr (by decide)
lemma cePartUniq_mem : cePartUniq ∈ properPartitions (Fin 6) := mem_properPartitions.mpr (by decide)
lemma cePartA_ne_cePartB : cePartA ≠ cePartB := by decide

private lemma cePartA_part_eq (i : Fin 6) : cePartA.part i =
    (![{0, 1}, {0, 1}, {2, 3}, {2, 3}, {4, 5}, {4, 5}] : Fin 6 → Finset (Fin 6)) i := by
  fin_cases i <;> exact cePartA.part_eq_of_mem (by decide) (by decide)

private lemma cePartB_part_eq (i : Fin 6) : cePartB.part i =
    (![{0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {0, 1, 2, 3}, {4, 5}, {4, 5}] :
      Fin 6 → Finset (Fin 6)) i := by
  fin_cases i <;> exact cePartB.part_eq_of_mem (by decide) (by decide)

private lemma cePartUniq_part_eq (i : Fin 6) : cePartUniq.part i =
    (![{0, 2}, {1}, {0, 2}, {3}, {4}, {5}] : Fin 6 → Finset (Fin 6)) i := by
  fin_cases i <;> exact cePartUniq.part_eq_of_mem (by decide) (by decide)

private lemma toReal_jeffreyPosterior_ce (P : Finpartition (Finset.univ : Finset (Fin 6)))
    (i : Fin 6) :
    (jeffreyPosterior ceTarget cePrior P i).toReal =
      ((∑ y ∈ P.part i, ceWeights y : ℕ) : ℝ) / (100 * ((P.part i).card : ℝ)) := by
  rw [toReal_jeffreyPosterior_apply cePrior_pos P i]
  have hBne := P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ i))
  have hcard_pos : (0 : ℝ) < (P.part i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hBne)
  have hpB : eventProb cePrior (P.part i) = ((P.part i).card : ℝ) * (1 / 6) := by
    rw [eventProb_def]; simp only [toReal_cePrior_apply, Finset.sum_const, nsmul_eq_mul]
  have hpStarB : eventProb ceTarget (P.part i) =
      ((∑ y ∈ P.part i, ceWeights y : ℕ) : ℝ) / 100 := by
    rw [eventProb_def]; simp only [toReal_ceTarget_apply, ← Finset.sum_div, Nat.cast_sum]
  rw [hpStarB, hpB, toReal_cePrior_apply]; field_simp

private lemma ce_finset_ratio_eq (S : Finset (Fin 6)) (s c : ℕ)
    (hs : ∑ y ∈ S, ceWeights y = s) (hc : S.card = c) :
    ((∑ y ∈ S, ceWeights y : ℕ) : ℝ) / (100 * (S.card : ℝ)) = (s : ℝ) / (100 * (c : ℝ)) := by
  rw [hs, hc]

private lemma toReal_jeffreyPosterior_cePartA (i : Fin 6) :
    (jeffreyPosterior ceTarget cePrior cePartA i).toReal =
      (![20, 20, 20, 20, 10, 10] : Fin 6 → ℝ) i / 100 := by
  rw [toReal_jeffreyPosterior_ce, cePartA_part_eq]; fin_cases i <;> simp [ceWeights] <;> norm_num

private lemma toReal_jeffreyPosterior_cePartB (i : Fin 6) :
    (jeffreyPosterior ceTarget cePrior cePartB i).toReal =
      (![20, 20, 20, 20, 10, 10] : Fin 6 → ℝ) i / 100 := by
  rw [toReal_jeffreyPosterior_ce, cePartB_part_eq]; fin_cases i <;> simp [ceWeights] <;> norm_num

/-- Distinct proper partitions `cePartA` and `cePartB` induce the exact same Jeffrey posterior
`(20, 20, 20, 20, 10, 10) / 100`. -/
theorem jeffreyPosterior_cePartA_eq_cePartB :
    jeffreyPosterior ceTarget cePrior cePartA = jeffreyPosterior ceTarget cePrior cePartB := by
  ext i
  refine (ENNReal.toReal_eq_toReal_iff'
    ((jeffreyPosterior ceTarget cePrior cePartA).apply_ne_top i)
    ((jeffreyPosterior ceTarget cePrior cePartB).apply_ne_top i)).mp ?_
  rw [toReal_jeffreyPosterior_cePartA, toReal_jeffreyPosterior_cePartB]

/-- The common posterior `jeffreyPosterior ceTarget cePrior cePartA` has multiplicity at least
`2`. -/
theorem two_le_posteriorMultiplicity_cePosterior :
    2 ≤ posteriorMultiplicity ceTarget cePrior (jeffreyPosterior ceTarget cePrior cePartA) := by
  classical
  rw [posteriorMultiplicity_def]
  have hsub : ({cePartA, cePartB} : Finset (Finpartition (Finset.univ : Finset (Fin 6)))) ⊆
      (properPartitions (Fin 6)).filter
        (fun P ↦
          jeffreyPosterior ceTarget cePrior P = jeffreyPosterior ceTarget cePrior cePartA) := by
    intro P hP; simp only [Finset.mem_insert, Finset.mem_singleton] at hP; rw [Finset.mem_filter]
    rcases hP with rfl | rfl
    · exact ⟨cePartA_mem, rfl⟩
    · exact ⟨cePartB_mem, jeffreyPosterior_cePartA_eq_cePartB.symm⟩
  calc 2 = ({cePartA, cePartB} : Finset _).card := (Finset.card_pair cePartA_ne_cePartB).symm
    _ ≤ ((properPartitions (Fin 6)).filter (fun P ↦ jeffreyPosterior ceTarget cePrior P =
          jeffreyPosterior ceTarget cePrior cePartA)).card := Finset.card_le_card hsub

private def maskSet (b : Fin 64) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 ↦ b.1.testBit i.1

private lemma exists_maskSet_eq (B : Finset (Fin 6)) : ∃ b : Fin 64, maskSet b = B := by
  have hinj : Function.Injective maskSet := by
    intro b₁ b₂ h
    have hmem : ∀ i : Fin 6, (i ∈ maskSet b₁) ↔ (i ∈ maskSet b₂) := fun i ↦ by rw [h]
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    ext; revert b₁ b₂; decide
  exact ((Fintype.bijective_iff_injective_and_card maskSet).mpr ⟨hinj, by simp⟩).2 B

private lemma ce_weight_le_39 (B : Finset (Fin 6)) : ∑ y ∈ B, ceWeights y ≤ 39 * B.card := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_part1_ne13 (B : Finset (Fin 6)) (h1 : 1 ∈ B) (h5 : B.card ≤ 5)
    (hne1 : B ≠ {1}) (hne13 : B ≠ {1, 3}) : ∑ y ∈ B, ceWeights y ≤ 32 * B.card := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_part3_bounds (B : Finset (Fin 6)) (h3 : 3 ∈ B) (h1 : 1 ∉ B) (h5 : B.card ≤ 5) :
    ∑ y ∈ B, ceWeights y ≤ 38 * B.card ∧
      (B ≠ {3} → 10 * (∑ y ∈ B, ceWeights y) ≤ 275 * B.card) := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_part5_bounds (B : Finset (Fin 6))
    (h5' : 5 ∈ B) (h1 : 1 ∉ B) (h3 : 3 ∉ B) (h5 : B.card ≤ 5) :
    ∑ y ∈ B, ceWeights y ≤ 17 * B.card ∧
      (B ≠ {5} → 10 * (∑ y ∈ B, ceWeights y) ≤ 115 * B.card) := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_part4_bounds (B : Finset (Fin 6))
    (h4 : 4 ∈ B) (h1 : 1 ∉ B) (h3 : 3 ∉ B) (h5' : 5 ∉ B) (h5 : B.card ≤ 5) :
    ∑ y ∈ B, ceWeights y ≤ 3 * B.card ∧
      (B ≠ {4} → 10 * (∑ y ∈ B, ceWeights y) ≤ 25 * B.card) := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_same_02_bound (B : Finset (Fin 6)) (h0 : 0 ∈ B) (h2 : 2 ∈ B) (h5 : B.card ≤ 5) :
    200 * (∑ y ∈ B, ceWeights y) ≤ 4000 * B.card ∧
      (200 * (∑ y ∈ B, ceWeights y) ≥ 3998 * B.card → B = {0, 1, 2, 3}) := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_disj_0_bounds (B : Finset (Fin 6)) (h0 : 0 ∈ B) (h2 : 2 ∉ B) (h5 : B.card ≤ 5) :
    ((∑ y ∈ B, ceWeights y ≤ 20 * B.card ∧
        (∑ y ∈ B, ceWeights y = 20 * B.card → B = {0, 1})) ∨ {0, 1, 3} ⊆ B) ∧
    ({0, 1, 3} ⊆ B → ∑ y ∈ B, ceWeights y ≤ 26 * B.card) ∧
    (1 ∉ B → 10 * (∑ y ∈ B, ceWeights y) ≤ 195 * B.card ∧
        (10 * (∑ y ∈ B, ceWeights y) = 195 * B.card → B = {0, 3})) ∧
    (1 ∉ B → 3 ∉ B → 10 * (∑ y ∈ B, ceWeights y) ≤ 90 * B.card) := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

private lemma ce_disj_2_bounds (B : Finset (Fin 6)) (h2 : 2 ∈ B) (h0 : 0 ∉ B) (h5 : B.card ≤ 5) :
    ((∑ y ∈ B, ceWeights y ≤ 20 * B.card ∧
        (∑ y ∈ B, ceWeights y = 20 * B.card → B = {2, 3})) ∨ 1 ∈ B) ∧
    (1 ∉ B → 3 ∉ B → 100 * (∑ y ∈ B, ceWeights y) ≤ 950 * B.card) ∧
    (3 ∉ B → 10 * (∑ y ∈ B, ceWeights y) ≤ 205 * B.card ∧
        (1948 * B.card ≤ 100 * (∑ y ∈ B, ceWeights y) → B = {1, 2})) ∧
    10 * (∑ y ∈ B, ceWeights y) ≤ 270 * B.card := by
  obtain ⟨b, rfl⟩ := exists_maskSet_eq B; revert b; decide

/-- Explicit utility difference `d₁` on `Fin 6` realizing `inaccessibilityDegree = 1` with
`0 < expectedUtility ceTarget d₁`. -/
noncomputable def ceDecisionOne : Fin 6 → ℝ :=
  fun i ↦ 770003917282 / 1000000000000 -
    ((if i = 1 then 1 + 1 / 100000 else 0) + (if i = 3 then 1 else 0) +
      (if i = 5 then 1 / 10000000 else 0) + (if i = 4 then 1 / 100000000 else 0) -
      (if i = 2 then 1 / 1000000000 else 0))

lemma expectedUtility_ceDecisionOne (q : PMF (Fin 6)) :
    expectedUtility q ceDecisionOne =
      770003917282 / 1000000000000 -
        ((q 1).toReal * (1 + 1 / 100000) + (q 3).toReal +
          (q 5).toReal / 10000000 + (q 4).toReal / 100000000 - (q 2).toReal / 1000000000) := by
  change expectedUtility q (fun i ↦ (770003917282 / 1000000000000 : ℝ) -
    ((if i = 1 then 1 + 1 / 100000 else 0) + (if i = 3 then 1 else 0) +
      (if i = 5 then 1 / 10000000 else 0) + (if i = 4 then 1 / 100000000 else 0) -
      (if i = 2 then 1 / 1000000000 else 0))) = _
  rw [expectedUtility_sub, expectedUtility_const, expectedUtility_def, Fin.sum_univ_six]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

lemma ceDecisionOne_pos : 0 < expectedUtility ceTarget ceDecisionOne := by
  rw [expectedUtility_ceDecisionOne]; simp [toReal_ceTarget_apply, ceWeights]; norm_num

private lemma ce_div_le_of_nat_le {B : Finset (Fin 6)} (hB : B.Nonempty) (a b : ℕ) (r : ℝ)
    (ha : 0 < a) (hbr : (b : ℝ) / (100 * (a : ℝ)) = r)
    (h : a * ∑ y ∈ B, ceWeights y ≤ b * B.card) :
    ((∑ y ∈ B, ceWeights y : ℕ) : ℝ) / (100 * (B.card : ℝ)) ≤ r := by
  rw [← hbr]
  have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have ha_r : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hr : (a : ℝ) * ((∑ y ∈ B, ceWeights y : ℕ) : ℝ) ≤ (b : ℝ) * (B.card : ℝ) := by
    exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma ce_post_le_39 (P : Finpartition (Finset.univ : Finset (Fin 6))) (x : Fin 6) :
    ((∑ y ∈ P.part x, ceWeights y : ℕ) : ℝ) / (100 * ((P.part x).card : ℝ)) ≤ 39 / 100 :=
  ce_div_le_of_nat_le ⟨x, P.mem_part_self.mpr (Finset.mem_univ x)⟩ 1 39 (39 / 100)
    (by decide) (by norm_num) (by have := ce_weight_le_39 (P.part x); omega)

private lemma ce_nat_le_of_div_le {B : Finset (Fin 6)} (hB : B.Nonempty) (a : ℕ)
    (h : (a : ℝ) / 10000 ≤ ((∑ y ∈ B, ceWeights y : ℕ) : ℝ) / (100 * (B.card : ℝ))) :
    a * B.card ≤ 100 * ∑ y ∈ B, ceWeights y := by
  have hpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h
  exact Nat.cast_le.mp (by exact_mod_cast (show (a : ℝ) * (B.card : ℝ) ≤
    100 * ((∑ y ∈ B, ceWeights y : ℕ) : ℝ) by linarith))

private lemma part_eq_of_mem_part {P : Finpartition (Finset.univ : Finset (Fin 6))}
    {x y : Fin 6} {B : Finset (Fin 6)} (hy : P.part y = B) (hx : x ∈ B) : P.part x = B := by
  rw [← hy]; exact P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ y)) (hy.symm ▸ hx)

private lemma finpartition_eq_of_part_eq {P Q : Finpartition (Finset.univ : Finset (Fin 6))}
    (h : ∀ x : Fin 6, P.part x = Q.part x) : P = Q := by
  ext B; constructor
  · intro hB; obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    rw [← P.part_eq_of_mem hB hx, h x]; exact Q.part_mem.mpr (Finset.mem_univ x)
  · intro hB; obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hB
    rw [← Q.part_eq_of_mem hB hx, ← h x]; exact P.part_mem.mpr (Finset.mem_univ x)

private lemma ce_part4_subset_of_union {P : Finpartition (Finset.univ : Finset (Fin 6))}
    (h0 : P.part 0 ∪ P.part 2 = {0, 1, 2, 3}) : P.part 4 ⊆ {4, 5} := by
  intro y hy
  have hd0 : Disjoint (P.part 0) (P.part 4) := P.disjoint
    (P.part_mem.mpr (Finset.mem_univ 0)) (P.part_mem.mpr (Finset.mem_univ 4)) (fun h ↦ by
      have h4 : (4 : Fin 6) ∈ P.part 0 ∪ P.part 2 :=
        Finset.mem_union_left _ (h ▸ P.mem_part_self.mpr (Finset.mem_univ 4))
      rw [h0] at h4; revert h4; decide)
  have hd2 : Disjoint (P.part 2) (P.part 4) := P.disjoint
    (P.part_mem.mpr (Finset.mem_univ 2)) (P.part_mem.mpr (Finset.mem_univ 4)) (fun h ↦ by
      have h4 : (4 : Fin 6) ∈ P.part 0 ∪ P.part 2 :=
        Finset.mem_union_right _ (h ▸ P.mem_part_self.mpr (Finset.mem_univ 4))
      rw [h0] at h4; revert h4; decide)
  have hy02 : y ∉ P.part 0 ∪ P.part 2 := by
    simp [Finset.disjoint_right.mp hd0 hy, Finset.disjoint_right.mp hd2 hy]
  rw [h0] at hy02; fin_cases y <;> simp_all

private lemma ce_part4_eq_four_five {P : Finpartition (Finset.univ : Finset (Fin 6))}
    {q0 q2 q4 : ℝ}
    (hle' : 4000298 / 10000000 - (q0 + q2 + (q4 + q0) / 10000) ≤ 0)
    (hq0 : q0 = 20 / 100) (hq2 : q2 = 20 / 100)
    (hq4_eq : q4 = ((∑ y ∈ P.part 4, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 4).card : ℝ)))
    (h0 : P.part 0 ∪ P.part 2 = {0, 1, 2, 3}) : P.part 4 = {4, 5} := by
  have hp4_sub := ce_part4_subset_of_union h0
  by_cases h5_in4 : (5 : Fin 6) ∈ P.part 4
  · exact Finset.Subset.antisymm hp4_sub (fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact P.mem_part_self.mpr (Finset.mem_univ 4)
      · exact h5_in4)
  · exfalso
    have hp4_eq : P.part 4 = {4} := Finset.Subset.antisymm
      (fun y hy ↦ by
        have := hp4_sub hy; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact Finset.mem_singleton_self 4
        · exact absurd hy h5_in4)
      (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr (Finset.mem_univ 4)))
    have hq4_val : q4 = 3 / 100 := by
      rw [hq4_eq, hp4_eq, ce_finset_ratio_eq _ 3 1 (by decide) (by decide)]; norm_num
    linarith

private lemma ce_eq_cePartUniq_of_bounds {P : Finpartition (Finset.univ : Finset (Fin 6))}
    (hP : P ∈ properPartitions (Fin 6))
    (hb1 : (P.part 1 ≠ {1} → P.part 1 ≠ {1, 3} →
        ((∑ y ∈ P.part 1, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 1).card : ℝ)) ≤ 32 / 100 →
          False) ∧ (P.part 1 = {1, 3} → False))
    (hb3 : P.part 1 = {1} → P.part 3 ≠ {3} →
      ((∑ y ∈ P.part 3, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 3).card : ℝ)) ≤ 275 / 1000 → False)
    (hb5 : P.part 1 = {1} → P.part 3 = {3} → P.part 5 ≠ {5} →
      ((∑ y ∈ P.part 5, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 5).card : ℝ)) ≤ 115 / 1000 → False)
    (hb4 : P.part 1 = {1} → P.part 3 = {3} → P.part 5 = {5} → P.part 4 ≠ {4} →
      ((∑ y ∈ P.part 4, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 4).card : ℝ)) ≤ 25 / 1000 → False)
    (hb2 : P.part 1 = {1} → P.part 3 = {3} → P.part 5 = {5} → P.part 4 = {4} →
      P.part 0 = {0} → P.part 2 = {2} →
      (jeffreyPosterior ceTarget cePrior P 2).toReal = 2 / 100 → False) :
    P = cePartUniq := by
  have hcard_le5 : ∀ x : Fin 6, (P.part x).card ≤ 5 := fun x ↦ by
    have := card_part_lt_card_of_mem_properPartitions hP (P.part_mem.mpr (Finset.mem_univ x))
    simp only [Fintype.card_fin] at this; omega
  have hdisj : ∀ a b : Fin 6, P.part a = {a} → b ≠ a → a ∉ P.part b := by
    intro a b ha hba hab
    have heq := P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ b)) hab
    rw [ha] at heq
    exact hba (Finset.mem_singleton.mp (heq ▸ P.mem_part_self.mpr (Finset.mem_univ b)))
  have hmem : ∀ x : Fin 6, (P.part x).Nonempty :=
    fun x ↦ ⟨x, P.mem_part_self.mpr (Finset.mem_univ x)⟩
  have hp1 : P.part 1 = {1} := by
    by_contra hne1
    by_cases h13 : P.part 1 = {1, 3}
    · exact hb1.2 h13
    · have h32 := ce_part1_ne13 (P.part 1)
        (P.mem_part_self.mpr (Finset.mem_univ 1)) (hcard_le5 1) hne1 h13
      exact hb1.1 hne1 h13
        (ce_div_le_of_nat_le (hmem 1) 1 32 (32 / 100) (by decide) (by norm_num) (by omega))
  have hp3 : P.part 3 = {3} := by
    by_contra hne
    obtain ⟨_, h3_b⟩ := ce_part3_bounds (P.part 3)
      (P.mem_part_self.mpr (Finset.mem_univ 3)) (hdisj 1 3 hp1 (by decide)) (hcard_le5 3)
    exact hb3 hp1 hne
      (ce_div_le_of_nat_le (hmem 3) 10 275 (275 / 1000) (by decide) (by norm_num) (h3_b hne))
  have hp5 : P.part 5 = {5} := by
    by_contra hne
    obtain ⟨_, h5_b⟩ := ce_part5_bounds (P.part 5) (P.mem_part_self.mpr (Finset.mem_univ 5))
      (hdisj 1 5 hp1 (by decide)) (hdisj 3 5 hp3 (by decide)) (hcard_le5 5)
    exact hb5 hp1 hp3 hne
      (ce_div_le_of_nat_le (hmem 5) 10 115 (115 / 1000) (by decide) (by norm_num) (h5_b hne))
  have hp4 : P.part 4 = {4} := by
    by_contra hne
    obtain ⟨_, h4_b⟩ := ce_part4_bounds (P.part 4) (P.mem_part_self.mpr (Finset.mem_univ 4))
      (hdisj 1 4 hp1 (by decide)) (hdisj 3 4 hp3 (by decide)) (hdisj 5 4 hp5 (by decide))
      (hcard_le5 4)
    exact hb4 hp1 hp3 hp5 hne
      (ce_div_le_of_nat_le (hmem 4) 10 25 (25 / 1000) (by decide) (by norm_num) (h4_b hne))
  have hp0 : P.part 0 = {0, 2} := by
    have hsub : P.part 0 ⊆ {0, 2} := by
      intro y hy
      have hy1 : y ≠ 1 := fun h ↦ hdisj 1 0 hp1 (by decide) (h ▸ hy)
      have hy3 : y ≠ 3 := fun h ↦ hdisj 3 0 hp3 (by decide) (h ▸ hy)
      have hy4 : y ≠ 4 := fun h ↦ hdisj 4 0 hp4 (by decide) (h ▸ hy)
      have hy5 : y ≠ 5 := fun h ↦ hdisj 5 0 hp5 (by decide) (h ▸ hy)
      fin_cases y <;> simp_all
    by_contra hne02
    have hp0_1 : P.part 0 = {0} := by
      have h0_in : (0 : Fin 6) ∈ P.part 0 := P.mem_part_self.mpr (Finset.mem_univ 0)
      obtain ⟨b, hb⟩ := exists_maskSet_eq (P.part 0)
      rw [← hb] at hsub h0_in hne02 ⊢; clear hb; revert b; decide
    have hp2_1 : P.part 2 = {2} := by
      refine Finset.Subset.antisymm (fun y hy ↦ ?_)
        (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr (Finset.mem_univ 2)))
      have hy0 : y ≠ 0 := fun h ↦ hdisj 0 2 hp0_1 (by decide) (h ▸ hy)
      have hy1 : y ≠ 1 := fun h ↦ hdisj 1 2 hp1 (by decide) (h ▸ hy)
      have hy3 : y ≠ 3 := fun h ↦ hdisj 3 2 hp3 (by decide) (h ▸ hy)
      have hy4 : y ≠ 4 := fun h ↦ hdisj 4 2 hp4 (by decide) (h ▸ hy)
      have hy5 : y ≠ 5 := fun h ↦ hdisj 5 2 hp5 (by decide) (h ▸ hy)
      fin_cases y <;> simp_all
    have hq2_v : (jeffreyPosterior ceTarget cePrior P 2).toReal = 2 / 100 := by
      rw [toReal_jeffreyPosterior_ce, hp2_1, ce_finset_ratio_eq _ 2 1 (by decide) (by decide)]
      norm_num
    exact hb2 hp1 hp3 hp5 hp4 hp0_1 hp2_1 hq2_v
  refine finpartition_eq_of_part_eq fun x ↦ ?_
  have hp2 := part_eq_of_mem_part hp0 (by decide : (2 : Fin 6) ∈ ({0, 2} : Finset (Fin 6)))
  fin_cases x <;> simp [hp0, hp1, hp2, hp3, hp4, hp5, cePartUniq_part_eq]

private lemma ce_singleton_ratio {P : Finpartition (Finset.univ : Finset (Fin 6))}
    {x : Fin 6} {s : ℕ} (hx : P.part x = {x}) (hs : ∑ y ∈ ({x} : Finset (Fin 6)), ceWeights y = s) :
    ((∑ y ∈ P.part x, ceWeights y : ℕ) : ℝ) / (100 * ((P.part x).card : ℝ)) = (s : ℝ) / 100 := by
  rw [hx, ce_finset_ratio_eq _ s 1 hs (Finset.card_singleton x)]; norm_num

private lemma ceDecisionOne_le_zero_iff {P : Finpartition (Finset.univ : Finset (Fin 6))}
    (hP : P ∈ properPartitions (Fin 6)) :
    expectedUtility (jeffreyPosterior ceTarget cePrior P) ceDecisionOne ≤ 0 ↔ P = cePartUniq := by
  constructor
  · intro hle
    rw [expectedUtility_ceDecisionOne] at hle
    have hq2_nonneg : 0 ≤ (jeffreyPosterior ceTarget cePrior P 2).toReal := ENNReal.toReal_nonneg
    rw [toReal_jeffreyPosterior_ce P 1, toReal_jeffreyPosterior_ce P 3,
      toReal_jeffreyPosterior_ce P 5, toReal_jeffreyPosterior_ce P 4] at hle
    have hq1_le := ce_post_le_39 P 1; have hq3_le := ce_post_le_39 P 3
    have hq5_le := ce_post_le_39 P 5; have hq4_le := ce_post_le_39 P 4
    refine ce_eq_cePartUniq_of_bounds hP ⟨fun _ _ _ ↦ by linarith, fun h13 ↦ ?_⟩
      (fun hp1 _ _ ↦ by have := ce_singleton_ratio hp1 (by decide : _ = 39); linarith)
      (fun hp1 hp3 _ _ ↦ by
        have := ce_singleton_ratio hp1 (by decide : _ = 39)
        have := ce_singleton_ratio hp3 (by decide : _ = 38); linarith)
      (fun hp1 hp3 hp5 _ _ ↦ by
        have := ce_singleton_ratio hp1 (by decide : _ = 39)
        have := ce_singleton_ratio hp3 (by decide : _ = 38)
        have := ce_singleton_ratio hp5 (by decide : _ = 17); linarith)
      (fun hp1 hp3 hp5 hp4 _ _ h2 ↦ by
        have := ce_singleton_ratio hp1 (by decide : _ = 39)
        have := ce_singleton_ratio hp3 (by decide : _ = 38)
        have := ce_singleton_ratio hp5 (by decide : _ = 17)
        have := ce_singleton_ratio hp4 (by decide : _ = 3); linarith)
    have hp3_13 := part_eq_of_mem_part h13 (by decide : (3 : Fin 6) ∈ ({1, 3} : Finset _))
    have hq1_v : ((∑ y ∈ P.part 1, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 1).card : ℝ)) =
        385 / 1000 := by
      rw [h13, ce_finset_ratio_eq _ 77 2 (by decide) (by decide)]; norm_num
    have hq3_v : ((∑ y ∈ P.part 3, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 3).card : ℝ)) =
        385 / 1000 := by
      rw [hp3_13, ce_finset_ratio_eq _ 77 2 (by decide) (by decide)]; norm_num
    linarith
  · rintro rfl
    rw [expectedUtility_ceDecisionOne, toReal_jeffreyPosterior_ce, toReal_jeffreyPosterior_ce,
      toReal_jeffreyPosterior_ce, toReal_jeffreyPosterior_ce, toReal_jeffreyPosterior_ce]
    simp [cePartUniq_part_eq, ceWeights]; norm_num

/-- `ceDecisionOne` has inaccessibility degree exactly `1` under `(ceTarget, cePrior)`. -/
theorem inaccessibilityDegree_ceDecisionOne :
    inaccessibilityDegree ceTarget cePrior ceDecisionOne = 1 := by
  classical
  rw [inaccessibilityDegree_def]
  have heq : inaccessibleSet ceTarget cePrior ceDecisionOne = {cePartUniq} := by
    ext P; simp only [mem_inaccessibleSet, Finset.mem_singleton]
    exact ⟨fun ⟨hP, hd⟩ ↦ (ceDecisionOne_le_zero_iff hP).mp hd,
      fun h ↦ h ▸ ⟨cePartUniq_mem, (ceDecisionOne_le_zero_iff cePartUniq_mem).mpr rfl⟩⟩
  rw [heq, Finset.card_singleton]

/-- Explicit utility difference `d₂` on `Fin 6` realizing `inaccessibilityDegree = 2` with
`0 < expectedUtility ceTarget d₂` (selecting exactly the multiplicity-`2` posterior of
`cePartA` and `cePartB`). -/
noncomputable def ceDecisionTwo : Fin 6 → ℝ :=
  fun i ↦ 4000298 / 10000000 -
    ((if i = 0 then 1 else 0) + (if i = 2 then 1 else 0) +
      ((if i = 4 then 1 else 0) + (if i = 0 then 1 else 0)) / 10000)

lemma expectedUtility_ceDecisionTwo (q : PMF (Fin 6)) :
    expectedUtility q ceDecisionTwo =
      4000298 / 10000000 -
        ((q 0).toReal + (q 2).toReal + ((q 4).toReal + (q 0).toReal) / 10000) := by
  change expectedUtility q (fun i ↦ (4000298 / 10000000 : ℝ) -
    ((if i = 0 then 1 else 0) + (if i = 2 then 1 else 0) +
      ((if i = 4 then 1 else 0) + (if i = 0 then 1 else 0)) / 10000)) = _
  rw [expectedUtility_sub, expectedUtility_const, expectedUtility_def, Fin.sum_univ_six]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

lemma ceDecisionTwo_pos : 0 < expectedUtility ceTarget ceDecisionTwo := by
  rw [expectedUtility_ceDecisionTwo]; simp [toReal_ceTarget_apply, ceWeights]; norm_num

private lemma ceDecisionTwo_le_zero_iff {P : Finpartition (Finset.univ : Finset (Fin 6))}
    (hP : P ∈ properPartitions (Fin 6)) :
    expectedUtility (jeffreyPosterior ceTarget cePrior P) ceDecisionTwo ≤ 0 ↔
      P = cePartA ∨ P = cePartB := by
  constructor
  · intro hle
    rw [expectedUtility_ceDecisionTwo] at hle
    have h0_mem : (0 : Fin 6) ∈ P.part 0 := P.mem_part_self.mpr (Finset.mem_univ 0)
    have h2_mem : (2 : Fin 6) ∈ P.part 2 := P.mem_part_self.mpr (Finset.mem_univ 2)
    have hb₀_pos : (0 : ℝ) < (P.part 0).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_mem⟩)
    have hcard_le5 : ∀ x : Fin 6, (P.part x).card ≤ 5 := fun x ↦ by
      have := card_part_lt_card_of_mem_properPartitions hP (P.part_mem.mpr (Finset.mem_univ x))
      simp only [Fintype.card_fin] at this; omega
    have hb₀_le5 := hcard_le5 0; have hb₂_le5 := hcard_le5 2
    let q0 : ℝ := (jeffreyPosterior ceTarget cePrior P 0).toReal
    let q2 : ℝ := (jeffreyPosterior ceTarget cePrior P 2).toReal
    let q4 : ℝ := (jeffreyPosterior ceTarget cePrior P 4).toReal
    have hle' : 4000298 / 10000000 - (q0 + q2 + (q4 + q0) / 10000) ≤ 0 := hle
    have hq0_le1 : q0 ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((jeffreyPosterior ceTarget cePrior P).coe_le_one 0)
    have hq4_le1 : q4 ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((jeffreyPosterior ceTarget cePrior P).coe_le_one 4)
    have hq0_eq : q0 = _ := toReal_jeffreyPosterior_ce P 0
    have hq2_eq : q2 = _ := toReal_jeffreyPosterior_ce P 2
    have hq4_eq : q4 = _ := toReal_jeffreyPosterior_ce P 4
    clear_value q0 q2 q4
    have hq02_ge : 3998 / 10000 ≤ q0 + q2 := by linarith
    by_cases hsame : P.part 0 = P.part 2
    · obtain ⟨_, hiff⟩ := ce_same_02_bound (P.part 0) h0_mem (hsame ▸ h2_mem) (hcard_le5 0)
      have hmul : 3998 * (P.part 0).card ≤ 200 * (∑ y ∈ P.part 0, ceWeights y) := by
        have hsum2 : 3998 / 10000 ≤
            2 * ((∑ y ∈ P.part 0, ceWeights y : ℕ) : ℝ) / (100 * ((P.part 0).card : ℝ)) := by
          rw [hq0_eq, hq2_eq, ← hsame] at hq02_ge; convert hq02_ge using 1; ring
        rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hsum2
        exact Nat.cast_le.mp (by exact_mod_cast (show 3998 * ((P.part 0).card : ℝ) ≤
          200 * ((∑ y ∈ P.part 0, ceWeights y : ℕ) : ℝ) by linarith))
      have hB₀_eq : P.part 0 = {0, 1, 2, 3} := hiff hmul
      have hq0_v : q0 = 20 / 100 := by
        rw [hq0_eq, hB₀_eq, ce_finset_ratio_eq _ 80 4 (by decide) (by decide)]; norm_num
      have hq2_v : q2 = 20 / 100 := by
        rw [hq2_eq, ← hsame, hB₀_eq, ce_finset_ratio_eq _ 80 4 (by decide) (by decide)]; norm_num
      have hp4_eq : P.part 4 = {4, 5} := ce_part4_eq_four_five hle' hq0_v hq2_v hq4_eq
        (by rw [← hsame, hB₀_eq, Finset.union_idempotent])
      right; refine finpartition_eq_of_part_eq fun x ↦ ?_
      have hp1 := part_eq_of_mem_part hB₀_eq (by decide : (1 : Fin 6) ∈ ({0, 1, 2, 3} : Finset _))
      have hp2 := part_eq_of_mem_part hB₀_eq (by decide : (2 : Fin 6) ∈ ({0, 1, 2, 3} : Finset _))
      have hp3 := part_eq_of_mem_part hB₀_eq (by decide : (3 : Fin 6) ∈ ({0, 1, 2, 3} : Finset _))
      have hp5 := part_eq_of_mem_part hp4_eq (by decide : (5 : Fin 6) ∈ ({4, 5} : Finset _))
      fin_cases x <;> simp [hB₀_eq, hp1, hp2, hp3, hp4_eq, hp5, cePartB_part_eq]
    · have hdisj : Disjoint (P.part 0) (P.part 2) :=
        P.disjoint (P.part_mem.mpr (Finset.mem_univ 0)) (P.part_mem.mpr (Finset.mem_univ 2)) hsame
      have h2_not0 : (2 : Fin 6) ∉ P.part 0 := Finset.disjoint_right.mp hdisj h2_mem
      have h0_not2 : (0 : Fin 6) ∉ P.part 2 := Finset.disjoint_left.mp hdisj h0_mem
      obtain ⟨h0_case, h0_013, h0_a12, h0_a123⟩ :=
        ce_disj_0_bounds (P.part 0) h0_mem h2_not0 (hcard_le5 0)
      obtain ⟨h2_case, h2_a13, h2_a03, h2_a0⟩ :=
        ce_disj_2_bounds (P.part 2) h2_mem h0_not2 (hcard_le5 2)
      rcases h0_case with ⟨hs0_le, hs0_eq⟩ | h013_sub
      · have hq0_le20 : q0 ≤ 20 / 100 := hq0_eq.symm ▸
          ce_div_le_of_nat_le ⟨0, h0_mem⟩ 1 20 (20 / 100) (by decide) (by norm_num) (by omega)
        rcases h2_case with ⟨hs2_le, hs2_eq⟩ | h1_in2
        · have hq2_le20 : q2 ≤ 20 / 100 := hq2_eq.symm ▸
            ce_div_le_of_nat_le ⟨2, h2_mem⟩ 1 20 (20 / 100) (by decide) (by norm_num) (by omega)
          have hB₀_01 : P.part 0 = {0, 1} := hs0_eq (by
            have := ce_nat_le_of_div_le ⟨0, h0_mem⟩ 1998
              (hq0_eq ▸ (by linarith : 1998 / 10000 ≤ q0)); omega)
          have hB₂_23 : P.part 2 = {2, 3} := hs2_eq (by
            have := ce_nat_le_of_div_le ⟨2, h2_mem⟩ 1998
              (hq2_eq ▸ (by linarith : 1998 / 10000 ≤ q2)); omega)
          have hq0_v : q0 = 20 / 100 := by
            rw [hq0_eq, hB₀_01, ce_finset_ratio_eq _ 40 2 (by decide) (by decide)]; norm_num
          have hq2_v : q2 = 20 / 100 := by
            rw [hq2_eq, hB₂_23, ce_finset_ratio_eq _ 40 2 (by decide) (by decide)]; norm_num
          have hp4_eq : P.part 4 = {4, 5} :=
            ce_part4_eq_four_five hle' hq0_v hq2_v hq4_eq (by rw [hB₀_01, hB₂_23]; decide)
          left; refine finpartition_eq_of_part_eq fun x ↦ ?_
          have hp1 := part_eq_of_mem_part hB₀_01 (by decide : (1 : Fin 6) ∈ ({0, 1} : Finset _))
          have hp3 := part_eq_of_mem_part hB₂_23 (by decide : (3 : Fin 6) ∈ ({2, 3} : Finset _))
          have hp5 := part_eq_of_mem_part hp4_eq (by decide : (5 : Fin 6) ∈ ({4, 5} : Finset _))
          fin_cases x <;> simp [hB₀_01, hp1, hB₂_23, hp3, hp4_eq, hp5, cePartA_part_eq]
        · exfalso
          have h1_not0 : (1 : Fin 6) ∉ P.part 0 := Finset.disjoint_right.mp hdisj h1_in2
          by_cases h3_in2 : (3 : Fin 6) ∈ P.part 2
          · have h3_not0 : (3 : Fin 6) ∉ P.part 0 := Finset.disjoint_right.mp hdisj h3_in2
            have hq0_le9 : q0 ≤ 90 / 1000 := hq0_eq.symm ▸ ce_div_le_of_nat_le ⟨0, h0_mem⟩ 10 90
              (90 / 1000) (by decide) (by norm_num) (h0_a123 h1_not0 h3_not0)
            have hq2_le27 : q2 ≤ 270 / 1000 := hq2_eq.symm ▸ ce_div_le_of_nat_le ⟨2, h2_mem⟩ 10 270
              (270 / 1000) (by decide) (by norm_num) h2_a0
            linarith
          · obtain ⟨hs0_195, hB₀_iff⟩ := h0_a12 h1_not0
            obtain ⟨hs2_205, hB₂_iff⟩ := h2_a03 h3_in2
            have hq0_le : q0 ≤ 195 / 1000 := hq0_eq.symm ▸ ce_div_le_of_nat_le ⟨0, h0_mem⟩ 10 195
              (195 / 1000) (by decide) (by norm_num) hs0_195
            have hq2_le : q2 ≤ 205 / 1000 := hq2_eq.symm ▸ ce_div_le_of_nat_le ⟨2, h2_mem⟩ 10 205
              (205 / 1000) (by decide) (by norm_num) hs2_205
            have hB₀_03 : P.part 0 = {0, 3} := hB₀_iff (by
              have := ce_nat_le_of_div_le ⟨0, h0_mem⟩ 1948
                (hq0_eq ▸ (by linarith : 1948 / 10000 ≤ q0)); omega)
            have hB₂_12 : P.part 2 = {1, 2} := hB₂_iff
              (ce_nat_le_of_div_le ⟨2, h2_mem⟩ 1948 (hq2_eq ▸ (by linarith : 1948 / 10000 ≤ q2)))
            have hq0_val : q0 = 195 / 1000 := by
              rw [hq0_eq, hB₀_03, ce_finset_ratio_eq _ 39 2 (by decide) (by decide)]; norm_num
            have hq2_val : q2 = 205 / 1000 := by
              rw [hq2_eq, hB₂_12, ce_finset_ratio_eq _ 41 2 (by decide) (by decide)]; norm_num
            have hp4_sub := ce_part4_subset_of_union (by rw [hB₀_03, hB₂_12]; decide)
            have hq4_le10 : q4 ≤ 10 / 100 := by
              have h4_in : (4 : Fin 6) ∈ P.part 4 := P.mem_part_self.mpr (Finset.mem_univ 4)
              obtain ⟨b, hb⟩ := exists_maskSet_eq (P.part 4)
              have hbound : ∑ y ∈ P.part 4, ceWeights y ≤ 10 * (P.part 4).card := by
                rw [← hb] at hp4_sub h4_in ⊢; clear hb; revert b; decide
              exact hq4_eq.symm ▸ ce_div_le_of_nat_le ⟨4, h4_in⟩ 1 10 (10 / 100) (by decide)
                (by norm_num) (by omega)
            linarith
      · exfalso
        have h1_not2 : (1 : Fin 6) ∉ P.part 2 := Finset.disjoint_left.mp hdisj
          (h013_sub (by decide : (1 : Fin 6) ∈ ({0, 1, 3} : Finset _)))
        have h3_not2 : (3 : Fin 6) ∉ P.part 2 := Finset.disjoint_left.mp hdisj
          (h013_sub (by decide : (3 : Fin 6) ∈ ({0, 1, 3} : Finset _)))
        have hq2_le : q2 ≤ 950 / 10000 := hq2_eq.symm ▸ ce_div_le_of_nat_le ⟨2, h2_mem⟩ 100 950
          (950 / 10000) (by decide) (by norm_num) (h2_a13 h1_not2 h3_not2)
        have hq0_le26 : q0 ≤ 26 / 100 := hq0_eq.symm ▸ ce_div_le_of_nat_le ⟨0, h0_mem⟩ 1 26
          (26 / 100) (by decide) (by norm_num) (by have := h0_013 h013_sub; omega)
        linarith
  · rintro (rfl | rfl)
    · rw [expectedUtility_ceDecisionTwo]; simp [toReal_jeffreyPosterior_cePartA]; norm_num
    · rw [expectedUtility_ceDecisionTwo]; simp [toReal_jeffreyPosterior_cePartB]; norm_num

/-- `ceDecisionTwo` has inaccessibility degree exactly `2` under `(ceTarget, cePrior)`. -/
theorem inaccessibilityDegree_ceDecisionTwo :
    inaccessibilityDegree ceTarget cePrior ceDecisionTwo = 2 := by
  classical
  rw [inaccessibilityDegree_def]
  have heq : inaccessibleSet ceTarget cePrior ceDecisionTwo = {cePartA, cePartB} := by
    ext P; simp only [mem_inaccessibleSet, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hP, hd⟩ ↦ (ceDecisionTwo_le_zero_iff hP).mp hd,
      fun h ↦ h.elim
        (fun hA ↦ hA ▸ ⟨cePartA_mem, (ceDecisionTwo_le_zero_iff cePartA_mem).mpr (Or.inl rfl)⟩)
        (fun hB ↦ hB ▸ ⟨cePartB_mem, (ceDecisionTwo_le_zero_iff cePartB_mem).mpr (Or.inr rfl)⟩)⟩
  rw [heq, Finset.card_pair cePartA_ne_cePartB]

/-- `jeffreyPosterior ceTarget cePrior cePartUniq` has multiplicity `1`. -/
theorem posteriorMultiplicity_cePartUniq_eq_one :
    posteriorMultiplicity ceTarget cePrior (jeffreyPosterior ceTarget cePrior cePartUniq) = 1 := by
  classical
  rw [posteriorMultiplicity_def]
  have heq : (properPartitions (Fin 6)).filter
      (fun P ↦ jeffreyPosterior ceTarget cePrior P =
        jeffreyPosterior ceTarget cePrior cePartUniq) = {cePartUniq} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hP, hq⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨cePartUniq_mem, rfl⟩⟩
    have hq_uniq : ∀ (k : Fin 6) (s c : ℕ),
        ∑ y ∈ cePartUniq.part k, ceWeights y = s → (cePartUniq.part k).card = c →
        ((∑ y ∈ P.part k, ceWeights y : ℕ) : ℝ) / (100 * ((P.part k).card : ℝ)) =
          (s : ℝ) / (100 * (c : ℝ)) := by
      intro k s c hs hc
      have hk : (jeffreyPosterior ceTarget cePrior P k).toReal =
          (jeffreyPosterior ceTarget cePrior cePartUniq k).toReal := by rw [hq]
      rwa [toReal_jeffreyPosterior_ce, toReal_jeffreyPosterior_ce,
        ce_finset_ratio_eq _ s c hs hc] at hk
    have h1 := hq_uniq 1 39 1 (by decide) (by decide)
    have h3 := hq_uniq 3 38 1 (by decide) (by decide)
    have h5 := hq_uniq 5 17 1 (by decide) (by decide)
    have h4 := hq_uniq 4 3 1 (by decide) (by decide)
    refine ce_eq_cePartUniq_of_bounds hP ⟨fun _ _ _ ↦ by linarith, fun h13 ↦ ?_⟩
      (fun _ _ _ ↦ by linarith) (fun _ _ _ _ ↦ by linarith) (fun _ _ _ _ _ ↦ by linarith)
      (fun _ _ _ _ _ _ h2 ↦ ?_)
    · rw [h13, ce_finset_ratio_eq _ 77 2 (by decide) (by decide)] at h1; norm_num at h1
    · have h2u : (jeffreyPosterior ceTarget cePrior P 2).toReal =
          (jeffreyPosterior ceTarget cePrior cePartUniq 2).toReal := by rw [hq]
      rw [h2, toReal_jeffreyPosterior_ce, cePartUniq_part_eq] at h2u
      simp [ceWeights] at h2u; norm_num at h2u
  rw [heq, Finset.card_singleton]

/-- **Counterexample for `README.md#formalization-notes`**:
On `Fin 6` with uniform `cePrior` and strictly positive `ceTarget` having injective likelihood
ratio, `q_uniq = jeffreyPosterior ceTarget cePrior cePartUniq` has multiplicity `1` and
`q_* = jeffreyPosterior ceTarget cePrior cePartA` has multiplicity at least `2`, both degrees `1`
and `2` are realized by positive-expected-value decisions (`ceDecisionOne` and `ceDecisionTwo`),
and for any enumeration of `posteriorSet ceTarget cePrior`, placing `q_*` first prevents `1`
from appearing among `{K ℓ}` while placing `q_uniq` first and `q_*` second prevents `2` from
appearing among `{K ℓ}`. -/
theorem counterexample_degrees_arbitrary_d :
    (∀ i, 0 < (cePrior i).toReal) ∧
    (∀ i, 0 < (ceTarget i).toReal) ∧
    Function.Injective (likelihoodRatio ceTarget cePrior) ∧
    posteriorMultiplicity ceTarget cePrior (jeffreyPosterior ceTarget cePrior cePartUniq) = 1 ∧
    2 ≤ posteriorMultiplicity ceTarget cePrior (jeffreyPosterior ceTarget cePrior cePartA) ∧
    (0 < expectedUtility ceTarget ceDecisionOne ∧
      inaccessibilityDegree ceTarget cePrior ceDecisionOne = 1) ∧
    (0 < expectedUtility ceTarget ceDecisionTwo ∧
      inaccessibilityDegree ceTarget cePrior ceDecisionTwo = 2) ∧
    (∀ q : Fin (posteriorSet ceTarget cePrior).card ≃ posteriorSet ceTarget cePrior,
      let K : ℕ → ℕ := fun ℓ ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin (posteriorSet ceTarget cePrior).card ↦ j.1 < ℓ),
          posteriorMultiplicity ceTarget cePrior (q j).1
      (∀ hL : 0 < (posteriorSet ceTarget cePrior).card,
        (q ⟨0, hL⟩).1 = jeffreyPosterior ceTarget cePrior cePartA →
          inaccessibilityDegree ceTarget cePrior ceDecisionOne ∉
            {K ℓ | ℓ ≤ (posteriorSet ceTarget cePrior).card}) ∧
      (∀ hL : 1 < (posteriorSet ceTarget cePrior).card,
        (q ⟨0, by omega⟩).1 = jeffreyPosterior ceTarget cePrior cePartUniq →
        (q ⟨1, hL⟩).1 = jeffreyPosterior ceTarget cePrior cePartA →
          inaccessibilityDegree ceTarget cePrior ceDecisionTwo ∉
            {K ℓ | ℓ ≤ (posteriorSet ceTarget cePrior).card})) := by
  classical
  refine ⟨cePrior_pos, ceTarget_pos, ceLikelihoodRatio_injective,
    posteriorMultiplicity_cePartUniq_eq_one, two_le_posteriorMultiplicity_cePosterior,
    ⟨ceDecisionOne_pos, inaccessibilityDegree_ceDecisionOne⟩,
    ⟨ceDecisionTwo_pos, inaccessibilityDegree_ceDecisionTwo⟩, ?_⟩
  intro q; dsimp only
  let L := (posteriorSet ceTarget cePrior).card
  let K : ℕ → ℕ := fun ℓ ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin L ↦ j.1 < ℓ),
      posteriorMultiplicity ceTarget cePrior (q j).1
  have hK_mono : ∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ ≤ ℓ₂ → K ℓ₁ ≤ K ℓ₂ := by
    intro ℓ₁ ℓ₂ hle; dsimp only [K]
    exact Finset.sum_le_sum_of_subset (fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hle⟩)
  have hK0 : K 0 = 0 := by
    have hempty : Finset.univ.filter (fun j : Fin L ↦ j.1 < 0) = ∅ := by ext j; simp
    dsimp only [K]; rw [hempty, Finset.sum_empty]
  have hfilt1 : ∀ hL : 0 < L, Finset.univ.filter (fun j : Fin L ↦ j.1 < 1) = {⟨0, hL⟩} := by
    intro hL; ext j; simp [Fin.ext_iff]
  constructor
  · intro hL hq0
    rw [inaccessibilityDegree_ceDecisionOne]; rintro ⟨ℓ, _, hKℓ⟩
    change K ℓ = 1 at hKℓ
    have hK1 : 2 ≤ K 1 := by
      dsimp only [K]; rw [hfilt1 hL, Finset.sum_singleton, hq0]
      exact two_le_posteriorMultiplicity_cePosterior
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · rw [hK0] at hKℓ; exact absurd hKℓ (by norm_num)
    · have := hK_mono 1 ℓ hℓ_pos; omega
  · intro hL hq0 hq1
    rw [inaccessibilityDegree_ceDecisionTwo]; rintro ⟨ℓ, _, hKℓ⟩
    change K ℓ = 2 at hKℓ
    have hL0 : 0 < L := by omega
    have hK1 : K 1 = 1 := by
      dsimp only [K]; rw [hfilt1 hL0, Finset.sum_singleton, hq0]
      exact posteriorMultiplicity_cePartUniq_eq_one
    have hK2 : 3 ≤ K 2 := by
      dsimp only [K]
      have hne01 : (⟨0, hL0⟩ : Fin L) ≠ ⟨1, hL⟩ := by simp [Fin.ext_iff]
      have hfilt2 : Finset.univ.filter (fun j : Fin L ↦ j.1 < 2) = {⟨0, hL0⟩, ⟨1, hL⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfilt2, Finset.sum_pair hne01, hq0, hq1]
      have h0 := posteriorMultiplicity_cePartUniq_eq_one
      have h1 := two_le_posteriorMultiplicity_cePosterior; omega
    rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ) with rfl | rfl | hℓ2
    · rw [hK0] at hKℓ; exact absurd hKℓ (by norm_num)
    · rw [hK1] at hKℓ; exact absurd hKℓ (by norm_num)
    · have := hK_mono 2 ℓ hℓ2; omega

end Counterexample

end Papers.arxiv_2605_02865
