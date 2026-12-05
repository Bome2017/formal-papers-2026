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
public import Mathlib.SetTheory.Cardinal.Continuum
import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Uncountably Many Conditionally Inaccessible Decisions

Formalizes Section 3 of Zalán Gyenis, Miklós Rédei, and Leszek Wroński,
*Uncountably many conditionally inaccessible decisions exist in every finite probability space*
(`arXiv:2605.02865`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.02865».jeffreyPosterior_eq_iff_constOnParts`: Lemma 3.3 (`lem:qequals`),
  characterizing `jeffreyPosterior pStar p P = pStar` via constancy of the likelihood ratio
  `r = p* / p` on each block of `P`.
- `Papers.«arxiv-2605.02865».inBayesBlindSpot_iff_injective`: level-set characterization of
  the Bayes `p`-blind spot via injectivity of the likelihood ratio `r = p* / p`.
- `Papers.«arxiv-2605.02865».expectedUtility_sub_jeffreyPosterior_eq`: blockwise loss
  decomposition (`eq:loss-decomp`) of `𝔼_{p*}[g] - 𝔼_{q_P}[g]`.
- `Papers.«arxiv-2605.02865».expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt`: Lemma 3.4
  (`lem:KL`), strict Kullback–Leibler inequality `𝔼_{q_P}[log(p*/p)] < 𝔼_{p*}[log(p*/p)]` for
  injective likelihood ratios and proper non-trivial partitions `P`.
- `Papers.«arxiv-2605.02865».exists_stronglyCondInaccessible_of_inBayesBlindSpot` and
  `Papers.«arxiv-2605.02865».main_theorem_one`: Theorem 3.2 (`thm:main1`), equivalence between
  existence of a conditionally `p`-inaccessible decision and membership of `p*` in the Bayes
  `p`-blind spot (extended to arbitrary `p*` without requiring strict positivity of `p*`).
- `Papers.«arxiv-2605.02865».cardinal_stronglyCondInaccessible_eq_continuum` and
  `Papers.«arxiv-2605.02865».exists_uncountable_blindSpot_and_decisions`: continuum cardinality
  of both the Bayes `p`-blind spot and the set of conditionally strongly `p`-inaccessible
  decisions for every prior `p` on a finite space of size `|X| ≥ 3`.

## Source correspondence

- `jeffreyPosterior_eq_iff_constOnParts`: Lemma 3.3 (`lem:qequals`, `main.tex:282-295`).
- `inBayesBlindSpot_iff_injective`: level-set argument (`main.tex:297-299`).
- `expectedUtility_sub_jeffreyPosterior_eq`: loss decomposition (`eq:loss-decomp`,
  `main.tex:306-318`).
- `expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt`: Lemma 3.4 (`lem:KL`,
  `main.tex:330-372`).
- `exists_stronglyCondInaccessible_of_inBayesBlindSpot`, `main_theorem_one`: Theorem 3.2
  (`thm:main1`, `main.tex:257-267`).
- `cardinal_stronglyCondInaccessible_eq_continuum`,
  `exists_uncountable_blindSpot_and_decisions`: uncountability corollaries (`main.tex:145`,
  `main.tex:247-250`, `main.tex:400`).
-/

public section

namespace Papers.arxiv_2605_02865

open Finset

section Helpers

private def twoBlockPartition {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    Finpartition (Finset.univ : Finset X) where
  parts := {{x₀}, Finset.univ.erase x₀}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with rfl | hA' <;>
      rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact absurd rfl hAB
    · rw [Finset.mem_singleton.mp hB']
      exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase x₀ _)
    · rw [Finset.mem_singleton.mp hA']
      exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase x₀ _)
    · rw [Finset.mem_singleton.mp hA', Finset.mem_singleton.mp hB'] at hAB
      exact absurd rfl hAB
  sup_parts := by
    ext x
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ]
    constructor
    · rintro ⟨_, _, _⟩; trivial
    · intro _
      by_cases hx : x = x₀
      · exact ⟨{x₀}, Or.inl rfl, Finset.mem_singleton.mpr hx⟩
      · exact ⟨Finset.univ.erase x₀, Or.inr rfl,
          Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨(Finset.singleton_ne_empty x₀).symm, ?_⟩
    intro h
    have hc := congrArg Finset.card h.symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Finset.card_empty] at hc
    omega

private lemma twoBlockPartition_mem_properPartitions {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) :
    twoBlockPartition hX x₀ ∈ properPartitions X := by
  rw [mem_properPartitions]
  have hne : ({x₀} : Finset X) ≠ Finset.univ.erase x₀ := by
    intro h
    have hx : x₀ ∈ ({x₀} : Finset X) := Finset.mem_singleton_self x₀
    rw [h] at hx
    exact Finset.notMem_erase x₀ _ hx
  have hcard : (twoBlockPartition hX x₀).parts.card = 2 := by
    change ({({x₀} : Finset X), Finset.univ.erase x₀} : Finset (Finset X)).card = 2
    exact Finset.card_pair hne
  omega

private lemma properPartitions_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) :
    (properPartitions X).Nonempty := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  exact ⟨twoBlockPartition hX x₀, twoBlockPartition_mem_properPartitions hX x₀⟩

private lemma eventProb_pos_of_mem {X : Type*} {q : PMF X} {B : Finset X}
    (hq : ∀ i ∈ B, 0 < (q i).toReal) (hB : B.Nonempty) :
    0 < eventProb q B := by
  rw [eventProb_def]
  exact Finset.sum_pos hq hB

private lemma discreteKLDiv_pos_of_ne {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu₀ : ∀ x, 0 < u x) (hv₀ : ∀ x, 0 < v x)
    (hu₁ : ∑ x, u x = 1) (hv₁ : ∑ x, v x = 1)
    (hne : ∃ x₀, u x₀ ≠ v x₀) :
    0 < InformationTheory.discreteKLDiv u v := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hterm_nn : ∀ x : ι, 0 ≤ u x * Real.log (u x / v x) - (u x - v x) := by
    intro x
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hv₀ x) (hu₀ x))
    rw [show Real.log (v x / u x) = -Real.log (u x / v x) by
      rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (hu₀ x).le
    have hsimp : u x * (v x / u x - 1) = v x - u x := by
      field_simp [(hu₀ x).ne']
    linarith
  have hterm_pos : 0 < u x₀ * Real.log (u x₀ / v x₀) - (u x₀ - v x₀) := by
    have hne1 : v x₀ / u x₀ ≠ 1 := by
      rw [ne_eq, div_eq_one_iff_eq (hu₀ x₀).ne']
      exact hx₀.symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hv₀ x₀) (hu₀ x₀)) hne1
    rw [show Real.log (v x₀ / u x₀) = -Real.log (u x₀ / v x₀) by
      rw [← inv_div, Real.log_inv]] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog (hu₀ x₀)
    have hsimp : u x₀ * (v x₀ / u x₀ - 1) = v x₀ - u x₀ := by
      field_simp [(hu₀ x₀).ne']
    linarith
  have hsum_pos : 0 < ∑ x : ι, (u x * Real.log (u x / v x) - (u x - v x)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase x₀,
        (u x * Real.log (u x / v x) - (u x - v x)) :=
      Finset.sum_nonneg fun x _ ↦ hterm_nn x
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← InformationTheory.discreteKLDiv_eq_sum, hu₁, hv₁] at hsum_pos
  linarith

end Helpers

section LevelSetCharacterization

/-- **Lemma 3.3** (`lem:qequals`, `main.tex:282-295`): For a partition `P` of `X` and a strictly
positive prior `p`, the Jeffrey posterior `jeffreyPosterior pStar p P` equals `pStar` if and only
if the likelihood ratio `r = p* / p` is constant on every block `B ∈ P.parts`. -/
theorem jeffreyPosterior_eq_iff_constOnParts {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) :
    jeffreyPosterior pStar p P = pStar ↔
      ∀ B ∈ P.parts, ∀ i ∈ B, ∀ j ∈ B,
        likelihoodRatio pStar p i = likelihoodRatio pStar p j := by
  constructor
  · intro hq B hB i hi j hj
    have hpB : eventProb p B ≠ 0 := (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
    have hi_eq : (jeffreyPosterior pStar p P i).toReal = (pStar i).toReal := by
      rw [hq]
    have hj_eq : (jeffreyPosterior pStar p P j).toReal = (pStar j).toReal := by
      rw [hq]
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hi] at hi_eq
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hj] at hj_eq
    have hri : likelihoodRatio pStar p i = eventProb pStar B / eventProb p B := by
      rw [likelihoodRatio_def, ← hi_eq]
      field_simp [(hp i).ne', hpB]
    have hrj : likelihoodRatio pStar p j = eventProb pStar B / eventProb p B := by
      rw [likelihoodRatio_def, ← hj_eq]
      field_simp [(hp j).ne', hpB]
    exact hri.trans hrj.symm
  · intro hconst
    ext i
    rw [← ENNReal.toReal_eq_toReal_iff' ((jeffreyPosterior pStar p P).apply_ne_top i)
      (pStar.apply_ne_top i)]
    set B := P.part i
    have hB : B ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
    have hi : i ∈ B := P.mem_part_self.mpr (Finset.mem_univ i)
    have hpB : eventProb p B ≠ 0 := (eventProb_pos hp (P.nonempty_of_mem_parts hB)).ne'
    have hsum_star : eventProb pStar B = likelihoodRatio pStar p i * eventProb p B := by
      rw [eventProb_def, eventProb_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hrj := hconst B hB j hj i hi
      rw [likelihoodRatio_def] at hrj
      have hmul : (pStar j).toReal = likelihoodRatio pStar p i * (p j).toReal := by
        rw [← hrj]
        field_simp [(hp j).ne']
      exact hmul
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hi, hsum_star, likelihoodRatio_def]
    field_simp [hpB, (hp i).ne']

/-- Level-set characterization of the Bayes `p`-blind spot (`main.tex:297-299`): on a finite
state space `X` with at least three elements and strictly positive prior `p`, `pStar` lies in
`InBayesBlindSpot pStar p` if and only if `likelihoodRatio pStar p` is injective. -/
theorem inBayesBlindSpot_iff_injective {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal) :
    InBayesBlindSpot pStar p ↔ Function.Injective (likelihoodRatio pStar p) := by
  constructor
  · intro hb
    by_contra hnot_inj
    set r := likelihoodRatio pStar p
    set S := Finset.univ.image r
    have hS_pos : 1 ≤ S.card := by
      obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
      exact Finset.card_pos.mpr ⟨r x₀, Finset.mem_image_of_mem r (Finset.mem_univ x₀)⟩
    have hS_lt : S.card < Fintype.card X := by
      by_contra! hge
      have hinj_on : Set.InjOn r (Finset.univ : Finset X) :=
        Finset.card_image_iff.mp (le_antisymm (Finset.card_image_le.trans (by simp)) hge)
      exact hnot_inj fun i j hij ↦ hinj_on (Finset.mem_univ i) (Finset.mem_univ j) hij
    by_cases hS1 : S.card = 1
    · obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
      have hr_const : ∀ i j : X, r i = r j := by
        intro i j
        have hi : r i ∈ S := Finset.mem_image_of_mem r (Finset.mem_univ i)
        have hj : r j ∈ S := Finset.mem_image_of_mem r (Finset.mem_univ j)
        exact Finset.card_le_one.mp hS1.le _ hi _ hj
      have hq : jeffreyPosterior pStar p (twoBlockPartition hX x₀) = pStar :=
        (jeffreyPosterior_eq_iff_constOnParts hp _).mpr fun _ _ i _ j _ ↦ hr_const i j
      exact inBayesBlindSpot_iff.mp hb _ (twoBlockPartition_mem_properPartitions hX x₀) hq
    · have hS_ge2 : 2 ≤ S.card := by omega
      let fiber : ℝ → Finset X := fun c ↦ Finset.univ.filter fun i ↦ r i = c
      have hfiber_inj : Set.InjOn fiber (S : Set ℝ) := by
        intro c₁ hc₁ c₂ hc₂ hfib
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc₁
        have hi_mem : i ∈ fiber (r i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        rw [hfib, Finset.mem_filter] at hi_mem
        exact hi_mem.2
      let P : Finpartition (Finset.univ : Finset X) :=
        { parts := S.image fiber
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp hB
            simp only [Function.onFun, id_eq, Finset.disjoint_left]
            intro i hi₁ hi₂
            simp only [fiber, Finset.mem_filter] at hi₁ hi₂
            exact hAB (congrArg fiber (hi₁.2.symm.trans hi₂.2))
          sup_parts := by
            ext i
            simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_univ, fiber]
            exact ⟨fun _ ↦ trivial,
              fun _ ↦ ⟨fiber (r i),
                ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i), rfl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩⟩
          bot_notMem := by
            simp only [Finset.bot_eq_empty, Finset.mem_image, fiber]
            rintro ⟨c, hc, hempty⟩
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
            have hi : i ∈ Finset.univ.filter fun j ↦ r j = r i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
            rw [hempty] at hi
            exact Finset.notMem_empty i hi }
      have hP_mem : P ∈ properPartitions X := by
        rw [mem_properPartitions]
        have hP_card : P.parts.card = S.card := Finset.card_image_of_injOn hfiber_inj
        omega
      have hq : jeffreyPosterior pStar p P = pStar := by
        rw [jeffreyPosterior_eq_iff_constOnParts hp]
        intro B hB i hi j hj
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
        simp only [fiber, Finset.mem_filter] at hi hj
        exact hi.2.trans hj.2.symm
      exact inBayesBlindSpot_iff.mp hb P hP_mem hq
  · intro hr
    refine inBayesBlindSpot_iff.mpr fun P hP hq ↦ ?_
    obtain ⟨B, hB, hB_card⟩ := exists_card_part_ge_two_of_mem_properPartitions hP
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hB_card
    have hconst := (jeffreyPosterior_eq_iff_constOnParts hp P).mp hq B hB i hi j hj
    exact hij (hr hconst)

end LevelSetCharacterization

section KLDivergence

/-- Blockwise loss decomposition (`eq:loss-decomp`, `main.tex:306-318`): for any utility function
`g : X → ℝ` and partition `P` of `X`, the difference `𝔼_{p*}[g] - 𝔼_{q_P}[g]` decomposes as
`∑ B ∈ P.parts, p*(B) (𝔼_{p*(·|B)}[g] - 𝔼_{p(·|B)}[g])`. -/
theorem expectedUtility_sub_jeffreyPosterior_eq {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (P : Finpartition (Finset.univ : Finset X)) (g : X → ℝ) :
    expectedUtility pStar g - expectedUtility (jeffreyPosterior pStar p P) g =
      ∑ B ∈ P.parts, eventProb pStar B *
        ((∑ i ∈ B, g i * ((pStar i).toReal / eventProb pStar B)) -
          (∑ i ∈ B, g i * ((p i).toReal / eventProb p B))) := by
  have hsum_star_univ : ∑ i : X, g i * (pStar i).toReal =
      ∑ B ∈ P.parts, ∑ i ∈ B, g i * (pStar i).toReal := by
    have hbu := Finset.sum_biUnion (s := P.parts) (t := id)
      (f := fun i ↦ g i * (pStar i).toReal)
      (fun B _ D _ hBD ↦ P.disjoint ‹_› ‹_› hBD)
    have hparts : P.parts.biUnion id = Finset.univ := P.biUnion_parts
    rw [hparts] at hbu
    exact hbu
  have hpStar_parts : expectedUtility pStar g =
      ∑ B ∈ P.parts, eventProb pStar B *
        ∑ i ∈ B, g i * ((pStar i).toReal / eventProb pStar B) := by
    rw [expectedUtility_def, hsum_star_univ]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hpB : eventProb pStar B = 0
    · rw [hpB, zero_mul]
      have hzero : ∀ i ∈ B, (pStar i).toReal = 0 := by
        rw [eventProb_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
          at hpB
        exact hpB
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hpB]
  have hsum_jeff_univ : ∑ i : X, g i * (jeffreyPosterior pStar p P i).toReal =
      ∑ B ∈ P.parts, ∑ i ∈ B, g i * (jeffreyPosterior pStar p P i).toReal := by
    have hbu := Finset.sum_biUnion (s := P.parts) (t := id)
      (f := fun i ↦ g i * (jeffreyPosterior pStar p P i).toReal)
      (fun B _ D _ hBD ↦ P.disjoint ‹_› ‹_› hBD)
    have hparts : P.parts.biUnion id = Finset.univ := P.biUnion_parts
    rw [hparts] at hbu
    exact hbu
  have hjeff_parts : expectedUtility (jeffreyPosterior pStar p P) g =
      ∑ B ∈ P.parts, eventProb pStar B *
        ∑ i ∈ B, g i * ((p i).toReal / eventProb p B) := by
    rw [expectedUtility_def, hsum_jeff_univ]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [toReal_jeffreyPosterior_apply_of_mem hp P hB hi]
    ring
  rw [hpStar_parts, hjeff_parts, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  ring

private noncomputable def condBlockDist {X : Type*} (q : PMF X) (B : Finset X) (x : B) : ℝ :=
  (q x.1).toReal / eventProb q B

private lemma condBlockDist_pos {X : Type*} {q : PMF X} {B : Finset X}
    (hq : ∀ i ∈ B, 0 < (q i).toReal) (hB : B.Nonempty) (x : B) :
    0 < condBlockDist q B x :=
  div_pos (hq x.1 x.2) (eventProb_pos_of_mem hq hB)

private lemma sum_condBlockDist {X : Type*} {q : PMF X} {B : Finset X}
    (hqB : eventProb q B ≠ 0) :
    ∑ x : B, condBlockDist q B x = 1 := by
  simp only [condBlockDist]
  rw [Finset.sum_coe_sort B (fun i ↦ (q i).toReal / eventProb q B),
    ← Finset.sum_div, ← eventProb_def, div_self hqB]

private lemma block_logLikelihoodRatio_diff_eq {X : Type*} {pStar p : PMF X}
    {B : Finset X} (hB : B.Nonempty)
    (hp : ∀ i ∈ B, 0 < (p i).toReal) (hpStar : ∀ i ∈ B, 0 < (pStar i).toReal) :
    (∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
        (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B)) =
      InformationTheory.discreteKLDiv (condBlockDist pStar B) (condBlockDist p B) +
        InformationTheory.discreteKLDiv (condBlockDist p B) (condBlockDist pStar B) := by
  have hpB : 0 < eventProb p B := eventProb_pos_of_mem hp hB
  have hpStarB : 0 < eventProb pStar B := eventProb_pos_of_mem hpStar hB
  have hu₁ : ∑ x : B, condBlockDist pStar B x = 1 := sum_condBlockDist hpStarB.ne'
  have hv₁ : ∑ x : B, condBlockDist p B x = 1 := sum_condBlockDist hpB.ne'
  set c := Real.log (eventProb pStar B / eventProb p B)
  have hg_split : ∀ x : B,
      logLikelihoodRatio pStar p x.1 =
        Real.log (condBlockDist pStar B x / condBlockDist p B x) + c := by
    intro x
    rw [logLikelihoodRatio_of_pos (hp x.1 x.2)]
    have hratio : (pStar x.1).toReal / (p x.1).toReal =
        (condBlockDist pStar B x / condBlockDist p B x) *
          (eventProb pStar B / eventProb p B) := by
      simp only [condBlockDist]
      field_simp [(hp x.1 x.2).ne', hpB.ne', hpStarB.ne']
    have hpos₁ : 0 < condBlockDist pStar B x / condBlockDist p B x :=
      div_pos (condBlockDist_pos hpStar hB x) (condBlockDist_pos hp hB x)
    have hpos₂ : 0 < eventProb pStar B / eventProb p B := div_pos hpStarB hpB
    rw [hratio, Real.log_mul hpos₁.ne' hpos₂.ne']
  have hsum_star :
      (∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) =
        InformationTheory.discreteKLDiv (condBlockDist pStar B) (condBlockDist p B) + c := by
    rw [← Finset.sum_coe_sort B (fun i ↦
      logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)),
      InformationTheory.discreteKLDiv_eq_sum]
    have hcongr : ∀ x : B,
        logLikelihoodRatio pStar p x.1 * ((pStar x.1).toReal / eventProb pStar B) =
          condBlockDist pStar B x * Real.log (condBlockDist pStar B x / condBlockDist p B x) +
            c * condBlockDist pStar B x := by
      intro x
      rw [hg_split x]
      simp only [condBlockDist]
      ring
    rw [Finset.sum_congr rfl (fun x _ ↦ hcongr x), Finset.sum_add_distrib,
      ← Finset.mul_sum, hu₁, mul_one]
  have hsum_prior :
      (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B)) =
        -InformationTheory.discreteKLDiv (condBlockDist p B) (condBlockDist pStar B) + c := by
    rw [← Finset.sum_coe_sort B (fun i ↦
      logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B)),
      InformationTheory.discreteKLDiv_eq_sum]
    have hcongr : ∀ x : B,
        logLikelihoodRatio pStar p x.1 * ((p x.1).toReal / eventProb p B) =
          -(condBlockDist p B x * Real.log (condBlockDist p B x / condBlockDist pStar B x)) +
            c * condBlockDist p B x := by
      intro x
      rw [hg_split x, show Real.log (condBlockDist pStar B x / condBlockDist p B x) =
        -Real.log (condBlockDist p B x / condBlockDist pStar B x) by
        rw [← inv_div, Real.log_inv]]
      simp only [condBlockDist]
      ring
    rw [Finset.sum_congr rfl (fun x _ ↦ hcongr x), Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, hv₁, mul_one]
  rw [hsum_star, hsum_prior]
  ring

private lemma block_logLikelihoodRatio_diff_nonneg {X : Type*} {pStar p : PMF X}
    {B : Finset X} (hB : B.Nonempty)
    (hp : ∀ i ∈ B, 0 < (p i).toReal) (hpStar : ∀ i ∈ B, 0 < (pStar i).toReal) :
    0 ≤ (∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
      (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B)) := by
  rw [block_logLikelihoodRatio_diff_eq hB hp hpStar]
  have hpB : 0 < eventProb p B := eventProb_pos_of_mem hp hB
  have hpStarB : 0 < eventProb pStar B := eventProb_pos_of_mem hpStar hB
  have hkl₁ : 0 ≤ InformationTheory.discreteKLDiv (condBlockDist pStar B) (condBlockDist p B) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun x ↦ (condBlockDist_pos hpStar hB x).le)
      (fun x ↦ (condBlockDist_pos hp hB x).le)
      (sum_condBlockDist hpStarB.ne')
      (sum_condBlockDist hpB.ne')
      (fun x h ↦ absurd h (condBlockDist_pos hp hB x).ne')
  have hkl₂ : 0 ≤ InformationTheory.discreteKLDiv (condBlockDist p B) (condBlockDist pStar B) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun x ↦ (condBlockDist_pos hp hB x).le)
      (fun x ↦ (condBlockDist_pos hpStar hB x).le)
      (sum_condBlockDist hpB.ne')
      (sum_condBlockDist hpStarB.ne')
      (fun x h ↦ absurd h (condBlockDist_pos hpStar hB x).ne')
  linarith

private lemma block_logLikelihoodRatio_diff_pos {X : Type*} {pStar p : PMF X}
    {B : Finset X} (hB_card : 2 ≤ B.card)
    (hp : ∀ i ∈ B, 0 < (p i).toReal) (hpStar : ∀ i ∈ B, 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p)) :
    0 < (∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
      (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B)) := by
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  rw [block_logLikelihoodRatio_diff_eq hB hp hpStar]
  have hpB : 0 < eventProb p B := eventProb_pos_of_mem hp hB
  have hpStarB : 0 < eventProb pStar B := eventProb_pos_of_mem hpStar hB
  have hne : ∃ x₀ : B, condBlockDist pStar B x₀ ≠ condBlockDist p B x₀ := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hB_card
    by_contra! hall
    have hi_eq := hall ⟨i, hi⟩
    have hj_eq := hall ⟨j, hj⟩
    simp only [condBlockDist] at hi_eq hj_eq
    have hri : likelihoodRatio pStar p i = eventProb pStar B / eventProb p B := by
      rw [likelihoodRatio_def]
      rw [div_eq_div_iff hpStarB.ne' hpB.ne'] at hi_eq
      rw [div_eq_div_iff (hp i hi).ne' hpB.ne']
      linarith
    have hrj : likelihoodRatio pStar p j = eventProb pStar B / eventProb p B := by
      rw [likelihoodRatio_def]
      rw [div_eq_div_iff hpStarB.ne' hpB.ne'] at hj_eq
      rw [div_eq_div_iff (hp j hj).ne' hpB.ne']
      linarith
    exact hij (hr (hri.trans hrj.symm))
  have hkl₁ : 0 < InformationTheory.discreteKLDiv (condBlockDist pStar B) (condBlockDist p B) :=
    discreteKLDiv_pos_of_ne
      (condBlockDist_pos hpStar hB)
      (condBlockDist_pos hp hB)
      (sum_condBlockDist hpStarB.ne')
      (sum_condBlockDist hpB.ne')
      hne
  have hkl₂ : 0 ≤ InformationTheory.discreteKLDiv (condBlockDist p B) (condBlockDist pStar B) :=
    InformationTheory.discreteKLDiv_nonneg
      (fun x ↦ (condBlockDist_pos hp hB x).le)
      (fun x ↦ (condBlockDist_pos hpStar hB x).le)
      (sum_condBlockDist hpB.ne')
      (sum_condBlockDist hpStarB.ne')
      (fun x h ↦ absurd h (condBlockDist_pos hpStar hB x).ne')
  linarith

/-- **Lemma 3.4** (`lem:KL`, `main.tex:330-372`): If `p*` and `p` are strictly positive and the
likelihood ratio `r = p* / p` is injective, then `𝔼_{q_P}[log(p*/p)] < 𝔼_{p*}[log(p*/p)]` for
every proper non-trivial partition `P ∈ properPartitions X`. -/
theorem expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt
    {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal) (hpStar : ∀ i, 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p))
    {P : Finpartition (Finset.univ : Finset X)} (hP : P ∈ properPartitions X) :
    expectedUtility (jeffreyPosterior pStar p P) (logLikelihoodRatio pStar p) <
      expectedUtility pStar (logLikelihoodRatio pStar p) := by
  have hdecomp := expectedUtility_sub_jeffreyPosterior_eq
    (pStar := pStar) hp P (logLikelihoodRatio pStar p)
  obtain ⟨B₀, hB₀, hB₀_card⟩ := exists_card_part_ge_two_of_mem_properPartitions hP
  have hnonneg : ∀ B ∈ P.parts, 0 ≤ eventProb pStar B *
      ((∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
        (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B))) := by
    intro B hB
    have hBne := P.nonempty_of_mem_parts hB
    exact mul_nonneg (eventProb_pos hpStar hBne).le
      (block_logLikelihoodRatio_diff_nonneg hBne (fun i _ ↦ hp i) (fun i _ ↦ hpStar i))
  have hpos₀ : 0 < eventProb pStar B₀ *
      ((∑ i ∈ B₀, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B₀)) -
        (∑ i ∈ B₀, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B₀))) := by
    have hB₀ne := P.nonempty_of_mem_parts hB₀
    exact mul_pos (eventProb_pos hpStar hB₀ne)
      (block_logLikelihoodRatio_diff_pos hB₀_card (fun i _ ↦ hp i) (fun i _ ↦ hpStar i) hr)
  have hsum_pos : 0 < ∑ B ∈ P.parts, eventProb pStar B *
      ((∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
        (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B))) := by
    rw [← Finset.add_sum_erase _ _ hB₀]
    have hrest := Finset.sum_nonneg (s := P.parts.erase B₀)
      fun B hB ↦ hnonneg B (Finset.mem_of_mem_erase hB)
    linarith
  linarith

end KLDivergence

section MainTheoremOne

private lemma expectedUtility_jeffreyPosterior_lt_of_zero_point
    {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    {i₀ : X} (hi₀ : (pStar i₀).toReal = 0)
    (hpStar_ne : ∀ i, i ≠ i₀ → 0 < (pStar i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p))
    {P : Finpartition (Finset.univ : Finset X)} (hP : P ∈ properPartitions X)
    (hpart_eq : P.part i₀ = {i₀}) :
    expectedUtility (jeffreyPosterior pStar p P) (logLikelihoodRatio pStar p) <
      expectedUtility pStar (logLikelihoodRatio pStar p) := by
  have hdecomp := expectedUtility_sub_jeffreyPosterior_eq
    (pStar := pStar) hp P (logLikelihoodRatio pStar p)
  have hB₀_mem : {i₀} ∈ P.parts := by
    rw [← hpart_eq]
    exact P.part_mem.mpr (Finset.mem_univ i₀)
  have hother_pos : ∀ B ∈ P.parts.erase {i₀}, ∀ i ∈ B, 0 < (pStar i).toReal := by
    intro B hB i hi
    obtain ⟨hB_ne, hB_in⟩ := Finset.mem_erase.mp hB
    apply hpStar_ne
    intro hi_eq
    rw [hi_eq] at hi
    have heq : B = P.part i₀ := P.eq_of_mem_parts hB_in
      (P.part_mem.mpr (Finset.mem_univ i₀)) hi (P.mem_part_self.mpr (Finset.mem_univ i₀))
    exact hB_ne (heq.trans hpart_eq)
  have hex_ge2 : ∃ B₁ ∈ P.parts.erase {i₀}, 2 ≤ B₁.card := by
    by_contra! hall
    have hsum_parts : ∑ B ∈ P.parts, B.card = Fintype.card X := by
      have hbu := congrArg Finset.card P.biUnion_parts
      rw [Finset.card_biUnion (fun B _ D _ hBD ↦ P.disjoint ‹_› ‹_› hBD), Finset.card_univ] at hbu
      exact hbu
    rw [← Finset.add_sum_erase _ _ hB₀_mem, Finset.card_singleton] at hsum_parts
    have hrest_le : ∑ B ∈ P.parts.erase {i₀}, B.card ≤ (P.parts.erase {i₀}).card := by
      calc ∑ B ∈ P.parts.erase {i₀}, B.card ≤ ∑ _ ∈ P.parts.erase {i₀}, 1 :=
            Finset.sum_le_sum fun B hB ↦ by have := hall B hB; omega
        _ = (P.parts.erase {i₀}).card := by simp
    rw [Finset.card_erase_of_mem hB₀_mem] at hrest_le
    obtain ⟨_, hmax⟩ := mem_properPartitions.mp hP
    omega
  obtain ⟨B₁, hB₁_erase, hB₁_card⟩ := hex_ge2
  have hB₁_mem : B₁ ∈ P.parts := Finset.mem_of_mem_erase hB₁_erase
  have hB₀_term : eventProb pStar ({i₀} : Finset X) *
      ((∑ i ∈ ({i₀} : Finset X),
          logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar ({i₀} : Finset X))) -
        (∑ i ∈ ({i₀} : Finset X),
          logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p ({i₀} : Finset X)))) = 0 := by
    have hep : eventProb pStar ({i₀} : Finset X) = 0 := by
      rw [eventProb_def, Finset.sum_singleton, hi₀]
    rw [hep, zero_mul]
  have hnonneg : ∀ B ∈ P.parts.erase {i₀}, 0 ≤ eventProb pStar B *
      ((∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
        (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B))) := by
    intro B hB
    have hBne := P.nonempty_of_mem_parts (Finset.mem_of_mem_erase hB)
    have hep : 0 ≤ eventProb pStar B := by
      rw [eventProb_def]
      exact (Finset.sum_pos (hother_pos B hB) hBne).le
    exact mul_nonneg hep
      (block_logLikelihoodRatio_diff_nonneg hBne (fun i _ ↦ hp i) (hother_pos B hB))
  have hpos₁ : 0 < eventProb pStar B₁ *
      ((∑ i ∈ B₁, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B₁)) -
        (∑ i ∈ B₁, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B₁))) := by
    have hB₁ne := P.nonempty_of_mem_parts hB₁_mem
    have hep : 0 < eventProb pStar B₁ := by
      rw [eventProb_def]
      exact Finset.sum_pos (hother_pos B₁ hB₁_erase) hB₁ne
    exact mul_pos hep
      (block_logLikelihoodRatio_diff_pos hB₁_card (fun i _ ↦ hp i) (hother_pos B₁ hB₁_erase) hr)
  have hsum_pos : 0 < ∑ B ∈ P.parts, eventProb pStar B *
      ((∑ i ∈ B, logLikelihoodRatio pStar p i * ((pStar i).toReal / eventProb pStar B)) -
        (∑ i ∈ B, logLikelihoodRatio pStar p i * ((p i).toReal / eventProb p B))) := by
    rw [← Finset.add_sum_erase _ _ hB₀_mem, hB₀_term, zero_add,
      ← Finset.add_sum_erase _ _ hB₁_erase]
    have hrest := Finset.sum_nonneg (s := (P.parts.erase {i₀}).erase B₁)
      fun B hB ↦ hnonneg B (Finset.mem_of_mem_erase hB)
    linarith
  linarith

private lemma exists_strictly_better_utility_of_injective
    {X : Type*} [Fintype X] [DecidableEq X]
    {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (hr : Function.Injective (likelihoodRatio pStar p)) :
    ∃ g : X → ℝ, ∀ P ∈ properPartitions X,
      expectedUtility (jeffreyPosterior pStar p P) g < expectedUtility pStar g := by
  by_cases hpStar : ∀ i, 0 < (pStar i).toReal
  · exact ⟨logLikelihoodRatio pStar p,
      fun _ hP ↦ expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt hp hpStar hr hP⟩
  · push Not at hpStar
    obtain ⟨i₀, hi₀_le⟩ := hpStar
    have hi₀ : (pStar i₀).toReal = 0 := le_antisymm hi₀_le ENNReal.toReal_nonneg
    have hpStar_ne : ∀ i, i ≠ i₀ → 0 < (pStar i).toReal := by
      intro i hi
      by_contra! hle
      have hzero : (pStar i).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hreq : likelihoodRatio pStar p i = likelihoodRatio pStar p i₀ := by
        simp [likelihoodRatio_def, hzero, hi₀]
      exact hi (hr hreq)
    set g₀ := logLikelihoodRatio pStar p
    set badParts := (properPartitions X).filter fun P ↦ P.part i₀ ≠ {i₀}
    have hq_pos : ∀ P ∈ badParts, 0 < (jeffreyPosterior pStar p P i₀).toReal := by
      intro P hP_bad
      obtain ⟨hP, hne_sing⟩ := Finset.mem_filter.mp hP_bad
      set B₀ := P.part i₀
      have hB₀ : B₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i₀)
      have hi₀_mem : i₀ ∈ B₀ := P.mem_part_self.mpr (Finset.mem_univ i₀)
      have hex_other : ∃ j ∈ B₀, j ≠ i₀ := by
        by_contra! hall
        apply hne_sing
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ hi₀_mem⟩
      obtain ⟨j, hj, hj_ne⟩ := hex_other
      have hep_star : 0 < eventProb pStar B₀ := by
        rw [eventProb_def]
        exact Finset.sum_pos' (fun _ _ ↦ ENNReal.toReal_nonneg) ⟨j, hj, hpStar_ne j hj_ne⟩
      have hep_prior : 0 < eventProb p B₀ :=
        eventProb_pos hp (P.nonempty_of_mem_parts hB₀)
      rw [toReal_jeffreyPosterior_apply_of_mem hp P hB₀ hi₀_mem]
      exact mul_pos hep_star (div_pos (hp i₀) hep_prior)
    let C : ℝ := 1 + ∑ P ∈ badParts,
      max (0 : ℝ) ((expectedUtility (jeffreyPosterior pStar p P) g₀ - expectedUtility pStar g₀) /
        (jeffreyPosterior pStar p P i₀).toReal)
    have hC_pos : 0 < C := by
      have hsum_nn : 0 ≤ ∑ P ∈ badParts,
          max (0 : ℝ) ((expectedUtility (jeffreyPosterior pStar p P) g₀ -
            expectedUtility pStar g₀) / (jeffreyPosterior pStar p P i₀).toReal) :=
        Finset.sum_nonneg fun _ _ ↦ le_max_left (0 : ℝ) _
      dsimp [C]
      linarith
    let g : X → ℝ := fun i ↦ if i = i₀ then -C else g₀ i
    refine ⟨g, fun P hP ↦ ?_⟩
    have hg_star : expectedUtility pStar g = expectedUtility pStar g₀ := by
      simp only [expectedUtility_def, g]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · subst h; simp [hi₀]
      · rfl
    have hg_jeff : expectedUtility (jeffreyPosterior pStar p P) g =
        expectedUtility (jeffreyPosterior pStar p P) g₀ -
          C * (jeffreyPosterior pStar p P i₀).toReal := by
      have hg₀_i₀ : g₀ i₀ = 0 := by
        simp [g₀, logLikelihoodRatio_of_pos (hp i₀), hi₀]
      have hfun : g = fun i ↦ g₀ i - (if i = i₀ then C else 0) := by
        ext i
        simp only [g]
        split_ifs with h
        · subst h; rw [hg₀_i₀]; ring
        · ring
      rw [hfun, expectedUtility_sub]
      congr 1
      simp only [expectedUtility_def, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    rw [hg_star, hg_jeff]
    by_cases hsing : P.part i₀ = {i₀}
    · have hq₀ : (jeffreyPosterior pStar p P i₀).toReal = 0 := by
        have hB₀ : P.part i₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i₀)
        have hi₀_mem : i₀ ∈ P.part i₀ := P.mem_part_self.mpr (Finset.mem_univ i₀)
        rw [toReal_jeffreyPosterior_apply_of_mem hp P hB₀ hi₀_mem, hsing, eventProb_def,
          Finset.sum_singleton, hi₀, zero_mul]
      rw [hq₀, mul_zero, sub_zero]
      exact expectedUtility_jeffreyPosterior_lt_of_zero_point hp hi₀ hpStar_ne hr hP hsing
    · have hP_bad : P ∈ badParts := Finset.mem_filter.mpr ⟨hP, hsing⟩
      have hqi₀ : 0 < (jeffreyPosterior pStar p P i₀).toReal := hq_pos P hP_bad
      have hterm_le :
          (expectedUtility (jeffreyPosterior pStar p P) g₀ - expectedUtility pStar g₀) /
            (jeffreyPosterior pStar p P i₀).toReal ≤
          ∑ Q ∈ badParts,
            max (0 : ℝ) ((expectedUtility (jeffreyPosterior pStar p Q) g₀ -
              expectedUtility pStar g₀) / (jeffreyPosterior pStar p Q i₀).toReal) := by
        calc (expectedUtility (jeffreyPosterior pStar p P) g₀ - expectedUtility pStar g₀) /
                (jeffreyPosterior pStar p P i₀).toReal
            ≤ max (0 : ℝ) ((expectedUtility (jeffreyPosterior pStar p P) g₀ -
                expectedUtility pStar g₀) / (jeffreyPosterior pStar p P i₀).toReal) :=
              le_max_right (0 : ℝ) _
          _ ≤ ∑ Q ∈ badParts,
                max (0 : ℝ) ((expectedUtility (jeffreyPosterior pStar p Q) g₀ -
                  expectedUtility pStar g₀) /
                  (jeffreyPosterior pStar p Q i₀).toReal) :=
            Finset.single_le_sum (f := fun Q ↦ max (0 : ℝ)
              ((expectedUtility (jeffreyPosterior pStar p Q) g₀ - expectedUtility pStar g₀) /
                (jeffreyPosterior pStar p Q i₀).toReal))
              (fun _ _ ↦ le_max_left (0 : ℝ) _) hP_bad
      have hC_gt : (expectedUtility (jeffreyPosterior pStar p P) g₀ - expectedUtility pStar g₀) /
          (jeffreyPosterior pStar p P i₀).toReal < C := by
        dsimp [C]
        linarith
      have hmul := (div_lt_iff₀ hqi₀).mp hC_gt
      linarith

private lemma shifted_utility_properties {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (pStar p : PMF X) (g : X → ℝ)
    (hg : ∀ P ∈ properPartitions X,
      expectedUtility (jeffreyPosterior pStar p P) g < expectedUtility pStar g) :
    let hne := properPartitions_nonempty hX
    let M := (properPartitions X).sup' hne fun P ↦ expectedUtility (jeffreyPosterior pStar p P) g
    0 < expectedUtility pStar g - M ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (expectedUtility pStar g - M),
        let d : X → ℝ := fun i ↦ g i - (M + ε)
        IsNonTrivialDecisionContext pStar d 0 ∧ IsStronglyCondInaccessible pStar p d 0 := by
  intro hne M
  have hM_lt : M < expectedUtility pStar g := (Finset.sup'_lt_iff hne).mpr hg
  refine ⟨by linarith, fun ε hε ↦ ?_⟩
  set d : X → ℝ := fun i ↦ g i - (M + ε)
  obtain ⟨hε_pos, hε_lt⟩ := hε
  have hstrong : IsStronglyCondInaccessible pStar p d 0 := by
    rw [isStronglyCondInaccessible_iff]
    intro P hP
    have hle_M : expectedUtility (jeffreyPosterior pStar p P) g ≤ M :=
      Finset.le_sup' (fun Q ↦ expectedUtility (jeffreyPosterior pStar p Q) g) hP
    have heq : expectedUtility (jeffreyPosterior pStar p P) (fun i ↦ d i - (0 : X → ℝ) i) =
        expectedUtility (jeffreyPosterior pStar p P) g - (M + ε) := by
      simp only [Pi.zero_apply, sub_zero, d]
      rw [expectedUtility_sub, expectedUtility_const]
    rw [heq]
    linarith
  have hdec_pos : expectedUtility pStar 0 < expectedUtility pStar d := by
    have h0 : expectedUtility pStar 0 = 0 := expectedUtility_const pStar 0
    have hd : expectedUtility pStar d = expectedUtility pStar g - (M + ε) := by
      dsimp [d]
      rw [expectedUtility_sub, expectedUtility_const]
    rw [h0, hd]
    linarith
  have hnot_all_pos : ∃ x : X, d x ≤ 0 := by
    by_contra! hall_pos
    obtain ⟨P₀, hP₀⟩ := hne
    have hq_sum : ∑ i : X, (jeffreyPosterior pStar p P₀ i).toReal = 1 := by
      have htsum : ∑' i : X, jeffreyPosterior pStar p P₀ i = 1 :=
        (jeffreyPosterior pStar p P₀).tsum_coe
      rw [tsum_fintype] at htsum
      have htoReal := ENNReal.toReal_sum (s := Finset.univ)
        (fun i _ ↦ (jeffreyPosterior pStar p P₀).apply_ne_top i)
      rw [htsum, ENNReal.toReal_one] at htoReal
      exact htoReal.symm
    have hex_pos : ∃ x₁ : X, 0 < (jeffreyPosterior pStar p P₀ x₁).toReal := by
      by_contra! hall_le
      have hle : ∑ i : X, (jeffreyPosterior pStar p P₀ i).toReal ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hall_le i
      linarith
    obtain ⟨x₁, hx₁_pos⟩ := hex_pos
    have hjeff_pos : 0 < expectedUtility (jeffreyPosterior pStar p P₀) (fun i ↦ d i - 0) := by
      simp only [sub_zero, expectedUtility_def]
      exact Finset.sum_pos'
        (fun i _ ↦ mul_nonneg (hall_pos i).le ENNReal.toReal_nonneg)
        ⟨x₁, Finset.mem_univ x₁, mul_pos (hall_pos x₁) hx₁_pos⟩
    have hcontra := isStronglyCondInaccessible_iff.mp hstrong P₀ hP₀
    simp only [Pi.zero_apply] at hcontra
    linarith
  exact ⟨isNonTrivialDecisionContext_iff.mpr ⟨hnot_all_pos, hdec_pos⟩, hstrong⟩

/-- Existence direction of **Theorem 3.2** (`thm:main1`, `main.tex:257-267`): if `pStar` lies in
the Bayes `p`-blind spot of a strictly positive prior `p` on a finite space with `|X| ≥ 3`,
there exists a non-trivial decision context `⟨(X, S, p*), f₁, f₂⟩` that is conditionally
*strongly* `p`-inaccessible. -/
theorem exists_stronglyCondInaccessible_of_inBayesBlindSpot
    {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (hb : InBayesBlindSpot pStar p) :
    ∃ f₁ f₂ : X → ℝ, IsNonTrivialDecisionContext pStar f₁ f₂ ∧
      IsStronglyCondInaccessible pStar p f₁ f₂ := by
  have hr := (inBayesBlindSpot_iff_injective hX hp).mp hb
  obtain ⟨g, hg⟩ := exists_strictly_better_utility_of_injective hp hr
  obtain ⟨hΔ, hprop⟩ := shifted_utility_properties hX pStar p g hg
  set M := (properPartitions X).sup' (properPartitions_nonempty hX) fun P ↦
    expectedUtility (jeffreyPosterior pStar p P) g
  set Δ := expectedUtility pStar g - M
  have hε : Δ / 2 ∈ Set.Ioo (0 : ℝ) Δ := ⟨by linarith, by linarith⟩
  obtain ⟨hnt, hstrong⟩ := hprop (Δ / 2) hε
  exact ⟨fun i ↦ g i - (M + Δ / 2), 0, hnt, hstrong⟩

/-- **Theorem 3.2** (`thm:main1`, `main.tex:257-267`): On a finite state space `X` with `|X| ≥ 3`
and strictly positive prior `p`, there exist utility functions `f₁, f₂ : X → ℝ` forming a
non-trivial decision context whose decision `𝔼_{p*}[f₁] > 𝔼_{p*}[f₂]` is conditionally
`p`-inaccessible if and only if `pStar` lies in the Bayes `p`-blind spot of `p`. -/
theorem main_theorem_one {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal) :
    (∃ f₁ f₂ : X → ℝ, IsNonTrivialDecisionContext pStar f₁ f₂ ∧
      IsCondInaccessible pStar p f₁ f₂) ↔ InBayesBlindSpot pStar p := by
  constructor
  · rintro ⟨f₁, f₂, hnt, hcond⟩
    rw [inBayesBlindSpot_iff]
    intro P hP hq
    have hle := isCondInaccessible_iff.mp hcond P hP
    rw [hq, expectedUtility_sub] at hle
    linarith [(isNonTrivialDecisionContext_iff.mp hnt).2]
  · intro hb
    obtain ⟨f₁, f₂, hnt, hstrong⟩ := exists_stronglyCondInaccessible_of_inBayesBlindSpot hX hp hb
    exact ⟨f₁, f₂, hnt, hstrong.isCondInaccessible⟩

end MainTheoremOne

section UncountableAndWitness

private lemma cardinal_function_eq_continuum.{u} {X : Type u} [Finite X] [Nonempty X] :
    Cardinal.mk (X → ℝ) = Cardinal.lift.{u, 0} Cardinal.continuum := by
  cases nonempty_fintype X
  rw [Cardinal.mk_arrow, Cardinal.mk_real, Cardinal.mk_fintype, Cardinal.lift_natCast]
  have hne : Cardinal.lift.{u, 0} Cardinal.continuum ≠ 0 := by
    simp [Cardinal.continuum_ne_zero]
  have hle_aleph0 : (Fintype.card X : Cardinal.{u}) ≤ Cardinal.lift.{u, 0} Cardinal.aleph0 := by
    simp
  have hge_one : (1 : Cardinal.{u}) ≤ (Fintype.card X : Cardinal.{u}) := by
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos)
  apply le_antisymm
  · calc Cardinal.lift.{u, 0} Cardinal.continuum ^ (Fintype.card X : Cardinal.{u})
        ≤ Cardinal.lift.{u, 0} Cardinal.continuum ^ Cardinal.lift.{u, 0} Cardinal.aleph0 :=
          Cardinal.power_le_power_left hne hle_aleph0
      _ = Cardinal.lift.{u, 0} (Cardinal.continuum ^ Cardinal.aleph0) := by
          rw [Cardinal.lift_power]
      _ = Cardinal.lift.{u, 0} Cardinal.continuum := by
          rw [Cardinal.continuum_power_aleph0]
  · calc Cardinal.lift.{u, 0} Cardinal.continuum
        = Cardinal.lift.{u, 0} Cardinal.continuum ^ (1 : Cardinal.{u}) :=
          (Cardinal.power_one _).symm
      _ ≤ Cardinal.lift.{u, 0} Cardinal.continuum ^ (Fintype.card X : Cardinal.{u}) :=
          Cardinal.power_le_power_left hne hge_one

/-- Continuum cardinality of conditionally strongly `p`-inaccessible decisions (`main.tex:400`):
whenever `pStar` lies in the Bayes `p`-blind spot of `p`, there are continuum-many utility
functions `d : X → ℝ` making `(d, 0)` a non-trivial, conditionally strongly `p`-inaccessible
decision context. -/
theorem cardinal_stronglyCondInaccessible_eq_continuum.{u}
    {X : Type u} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {pStar p : PMF X} (hp : ∀ i, 0 < (p i).toReal)
    (hb : InBayesBlindSpot pStar p) :
    Cardinal.mk {d : X → ℝ | IsNonTrivialDecisionContext pStar d 0 ∧
      IsStronglyCondInaccessible pStar p d 0} = Cardinal.lift.{u, 0} Cardinal.continuum := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  apply le_antisymm
  · calc Cardinal.mk {d : X → ℝ | IsNonTrivialDecisionContext pStar d 0 ∧
            IsStronglyCondInaccessible pStar p d 0}
        ≤ Cardinal.mk (X → ℝ) := Cardinal.mk_subtype_le _
      _ = Cardinal.lift.{u, 0} Cardinal.continuum := cardinal_function_eq_continuum
  · have hr := (inBayesBlindSpot_iff_injective hX hp).mp hb
    obtain ⟨g, hg⟩ := exists_strictly_better_utility_of_injective hp hr
    obtain ⟨hΔ, hprop⟩ := shifted_utility_properties hX pStar p g hg
    set M := (properPartitions X).sup' (properPartitions_nonempty hX) fun P ↦
      expectedUtility (jeffreyPosterior pStar p P) g
    set Δ := expectedUtility pStar g - M
    let φ : ULift.{u, 0} (Set.Ioo (0 : ℝ) Δ) →
        {d : X → ℝ | IsNonTrivialDecisionContext pStar d 0 ∧
          IsStronglyCondInaccessible pStar p d 0} :=
      fun ε ↦ ⟨fun i ↦ g i - (M + ε.down.1), hprop ε.down.1 ε.down.2⟩
    have hφ_inj : Function.Injective φ := by
      intro ε₁ ε₂ h
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hval := congrFun (congrArg Subtype.val h) x₀
      dsimp [φ] at hval
      ext
      linarith
    calc Cardinal.lift.{u, 0} Cardinal.continuum
        = Cardinal.lift.{u, 0} (Cardinal.mk (Set.Ioo (0 : ℝ) Δ)) :=
          congrArg Cardinal.lift.{u, 0} (Cardinal.mk_Ioo_real hΔ).symm
      _ = Cardinal.mk (ULift.{u, 0} (Set.Ioo (0 : ℝ) Δ)) := (Cardinal.mk_uLift _).symm
      _ ≤ Cardinal.mk {d : X → ℝ | IsNonTrivialDecisionContext pStar d 0 ∧
            IsStronglyCondInaccessible pStar p d 0} :=
          Cardinal.mk_le_of_injective hφ_inj

/-- Uncountable abundance of blind-spot objective measures and conditionally strongly
`p`-inaccessible decisions (`main.tex:145`, `main.tex:247-250`, `main.tex:400`, establishing
Conjecture 7.3 of Rédei–Jing 2026): for every finite space `X` with `|X| ≥ 3` and every strictly
positive prior `p`, the Bayes `p`-blind spot has continuum cardinality, and for every `pStar` in
it there exist continuum-many conditionally strongly `p`-inaccessible decisions. -/
theorem exists_uncountable_blindSpot_and_decisions.{u}
    {X : Type u} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (p : PMF X) (hp : ∀ i, 0 < (p i).toReal) :
    Cardinal.mk {pStar : PMF X // InBayesBlindSpot pStar p} =
      Cardinal.lift.{u, 0} Cardinal.continuum ∧
    ∀ pStar : {pStar : PMF X // InBayesBlindSpot pStar p},
      Cardinal.mk {d : X → ℝ | IsNonTrivialDecisionContext pStar.1 d 0 ∧
        IsStronglyCondInaccessible pStar.1 p d 0} =
        Cardinal.lift.{u, 0} Cardinal.continuum := by
  refine ⟨?_, fun pStar ↦ cardinal_stronglyCondInaccessible_eq_continuum hX hp pStar.2⟩
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X)
  apply le_antisymm
  · let embed : {pStar : PMF X // InBayesBlindSpot pStar p} → (X → ℝ) :=
      fun q x ↦ (q.1 x).toReal
    have hembed_inj : Function.Injective embed := by
      intro q₁ q₂ h
      ext x
      rw [← ENNReal.toReal_eq_toReal_iff' (q₁.1.apply_ne_top x) (q₂.1.apply_ne_top x)]
      exact congrFun h x
    calc Cardinal.mk {pStar : PMF X // InBayesBlindSpot pStar p}
        ≤ Cardinal.mk (X → ℝ) := Cardinal.mk_le_of_injective hembed_inj
      _ = Cardinal.lift.{u, 0} Cardinal.continuum := cardinal_function_eq_continuum
  · let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
    let idx0 : Fin (Fintype.card X) := ⟨0, by omega⟩
    let idx1 : Fin (Fintype.card X) := ⟨1, by omega⟩
    let coeff : ℝ → X → ℝ := fun t i ↦
      ((e i : ℕ) + 1 : ℝ) + if e i = idx0 then t else 0
    have hcoeff_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : X, 1 ≤ coeff t i := by
      intro t ht i
      dsimp [coeff]
      split_ifs
      · linarith [ht.1]
      · have : (0 : ℝ) ≤ (e i : ℕ) := Nat.cast_nonneg _
        linarith
    have hcoeff_strictMono : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i j : X,
        (e i : ℕ) < (e j : ℕ) → coeff t i < coeff t j := by
      intro t ht i j hij
      dsimp [coeff]
      split_ifs with hi hj hj
      · exfalso; rw [hi, hj] at hij; exact lt_irrefl _ hij
      · have hi_zero : ((e i : ℕ) : ℝ) = 0 := by simp [hi, idx0]
        have hj_ge1 : (1 : ℝ) ≤ (e j : ℕ) := by
          have : 1 ≤ (e j : ℕ) := by
            have hne0 : e j ≠ idx0 := hj
            have hval : (e j : ℕ) ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
            omega
          exact_mod_cast this
        linarith [ht.2]
      · exfalso
        rw [hj] at hij
        simp [idx0] at hij
      · have hij_real : ((e i : ℕ) : ℝ) < ((e j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
        linarith
    let unnorm : ℝ → X → ℝ := fun t i ↦ (p i).toReal * coeff t i
    have hunnorm_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i : X, 0 < unnorm t i :=
      fun t ht i ↦ mul_pos (hp i) (by linarith [hcoeff_pos t ht i])
    let Z : ℝ → ℝ := fun t ↦ ∑ i : X, unnorm t i
    have hZ_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < Z t :=
      fun t ht ↦ Finset.sum_pos (fun i _ ↦ hunnorm_pos t ht i) Finset.univ_nonempty
    let wt : ℝ → X → ℝ := fun t i ↦ unnorm t i / Z t
    have hwt_prob : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ProbabilityTheory.IsProbDist (wt t) := by
      intro t ht
      rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun i ↦ div_nonneg (hunnorm_pos t ht i).le (hZ_pos t ht).le, ?_⟩
      simp only [wt, Z, ← Finset.sum_div]
      exact div_self (hZ_pos t ht).ne'
    have hwt_blind : ∀ t (ht : t ∈ Set.Ioo (0 : ℝ) 1),
        InBayesBlindSpot (hwt_prob t ht).toPMF p := by
      intro t ht
      rw [inBayesBlindSpot_iff_injective hX hp]
      intro i j hij
      have hri : likelihoodRatio (hwt_prob t ht).toPMF p i = coeff t i / Z t := by
        rw [likelihoodRatio_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
        simp only [wt, unnorm]
        field_simp [(hp i).ne', (hZ_pos t ht).ne']
      have hrj : likelihoodRatio (hwt_prob t ht).toPMF p j = coeff t j / Z t := by
        rw [likelihoodRatio_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
        simp only [wt, unnorm]
        field_simp [(hp j).ne', (hZ_pos t ht).ne']
      rw [hri, hrj, div_eq_div_iff (hZ_pos t ht).ne' (hZ_pos t ht).ne'] at hij
      have hcoeff_eq : coeff t i = coeff t j := mul_right_cancel₀ (hZ_pos t ht).ne' hij
      by_contra hne
      have he_ne : (e i : ℕ) ≠ (e j : ℕ) := fun h ↦ hne (e.injective (Fin.ext h))
      rcases lt_or_gt_of_ne he_ne with hlt | hgt
      · linarith [hcoeff_strictMono t ht i j hlt]
      · linarith [hcoeff_strictMono t ht j i hgt]
    let ψ : ULift.{u, 0} (Set.Ioo (0 : ℝ) 1) → {pStar : PMF X // InBayesBlindSpot pStar p} :=
      fun t ↦ ⟨(hwt_prob t.down.1 t.down.2).toPMF, hwt_blind t.down.1 t.down.2⟩
    have hψ_inj : Function.Injective ψ := by
      intro t₁ t₂ h
      let x₀ := e.symm idx0
      let x₁ := e.symm idx1
      have h0 := congrArg (fun q : {pStar : PMF X // InBayesBlindSpot pStar p} ↦
        (q.1 x₀).toReal) h
      have h1 := congrArg (fun q : {pStar : PMF X // InBayesBlindSpot pStar p} ↦
        (q.1 x₁).toReal) h
      dsimp [ψ] at h0 h1
      rw [ENNReal.toReal_ofReal ((hwt_prob t₁.down.1 t₁.down.2).nonneg x₀),
        ENNReal.toReal_ofReal ((hwt_prob t₂.down.1 t₂.down.2).nonneg x₀)] at h0
      rw [ENNReal.toReal_ofReal ((hwt_prob t₁.down.1 t₁.down.2).nonneg x₁),
        ENNReal.toReal_ofReal ((hwt_prob t₂.down.1 t₂.down.2).nonneg x₁)] at h1
      have hc₀ : ∀ t : ℝ, coeff t x₀ = 1 + t := by
        intro t
        simp [coeff, x₀, idx0]
      have hc₁ : ∀ t : ℝ, coeff t x₁ = 2 := by
        intro t
        have hne10 : idx1 ≠ idx0 := by simp [idx1, idx0]
        simp [coeff, x₁, idx1, hne10]
        norm_num
      simp only [wt, unnorm, hc₀, hc₁] at h0 h1
      have hZ₁_ne : Z t₁.down.1 ≠ 0 := (hZ_pos t₁.down.1 t₁.down.2).ne'
      have hZ₂_ne : Z t₂.down.1 ≠ 0 := (hZ_pos t₂.down.1 t₂.down.2).ne'
      have hp₀_ne : (p x₀).toReal ≠ 0 := (hp x₀).ne'
      have hp₁_ne : (p x₁).toReal ≠ 0 := (hp x₁).ne'
      have hratio1 : ((p x₀).toReal * (1 + t₁.down.1) / Z t₁.down.1) /
          ((p x₁).toReal * 2 / Z t₁.down.1) =
          ((p x₀).toReal * (1 + t₂.down.1) / Z t₂.down.1) /
          ((p x₁).toReal * 2 / Z t₂.down.1) := by
        rw [h0, h1]
      field_simp [hZ₁_ne, hZ₂_ne, hp₀_ne, hp₁_ne] at hratio1
      ext
      linarith
    calc Cardinal.lift.{u, 0} Cardinal.continuum
        = Cardinal.lift.{u, 0} (Cardinal.mk (Set.Ioo (0 : ℝ) 1)) :=
          congrArg Cardinal.lift.{u, 0} (Cardinal.mk_Ioo_real zero_lt_one).symm
      _ = Cardinal.mk (ULift.{u, 0} (Set.Ioo (0 : ℝ) 1)) := (Cardinal.mk_uLift _).symm
      _ ≤ Cardinal.mk {pStar : PMF X // InBayesBlindSpot pStar p} :=
          Cardinal.mk_le_of_injective hψ_inj

private lemma isProbDist_finThreeUniform :
    ProbabilityTheory.IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ by norm_num, by simp⟩

private lemma isProbDist_finThreeWitness :
    ProbabilityTheory.IsProbDist (fun i : Fin 3 ↦ ((i : ℝ) + 1) / 6) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
  fin_cases i <;> norm_num

/-- Uniform prior `p = (1/3, 1/3, 1/3)` on `Fin 3`. -/
noncomputable def finThreeUniform : PMF (Fin 3) :=
  isProbDist_finThreeUniform.toPMF

/-- Non-uniform objective probability `p* = (1/6, 2/6, 3/6)` on `Fin 3`. -/
noncomputable def finThreeWitness : PMF (Fin 3) :=
  isProbDist_finThreeWitness.toPMF

/-- Non-vacuity witness on `Fin 3`: for `p = (1/3, 1/3, 1/3)` and `p* = (1/6, 2/6, 3/6)`,
`p*` belongs to `InBayesBlindSpot p* p` and admits a non-trivial decision context
`⟨(Fin 3, S, p*), f₁, f₂⟩` that is conditionally strongly `p`-inaccessible. -/
theorem finThree_inBayesBlindSpot_and_exists_inaccessible :
    InBayesBlindSpot finThreeWitness finThreeUniform ∧
      ∃ f₁ f₂ : Fin 3 → ℝ,
        IsNonTrivialDecisionContext finThreeWitness f₁ f₂ ∧
        IsStronglyCondInaccessible finThreeWitness finThreeUniform f₁ f₂ := by
  have hp : ∀ i : Fin 3, 0 < (finThreeUniform i).toReal := by
    intro i
    rw [finThreeUniform, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
    norm_num
  have hb : InBayesBlindSpot finThreeWitness finThreeUniform := by
    rw [inBayesBlindSpot_iff_injective (by simp) hp]
    intro i j hij
    simp only [likelihoodRatio_def, finThreeWitness, finThreeUniform,
      ProbabilityTheory.IsProbDist.toReal_toPMF_apply] at hij
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> trivial
  exact ⟨hb, exists_stronglyCondInaccessible_of_inBayesBlindSpot (by simp) hp hb⟩

end UncountableAndWitness

end Papers.arxiv_2605_02865
