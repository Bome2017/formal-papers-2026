module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao, Steve Jackson, "On regulated
   partitions", arXiv:2603.04693 (arXiv:2603.04693v1), https://arxiv.org/abs/2603.04693v1. Original
   paper copyright (c) 2026 Su Gao, Steve Jackson, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2603_04693.BorelBoundaries
public import Papers.arxiv_2603_04693.BorelNonexistence3D
public import Papers.arxiv_2603_04693.ClopenFiveReg
public import Papers.arxiv_2603_04693.ClopenGamma
public import Papers.arxiv_2603_04693.HigherDimForcing
public import Papers.arxiv_2603_04693.HigherDimSurfaces
public import Papers.arxiv_2603_04693.LocalExtension3D
public import Papers.arxiv_2603_04693.MinimalRn
public import Papers.arxiv_2603_04693.MinimalUnion

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Synthesis of Main Results for Regulated Partitions

This module collects and synthesizes the headline results of Su Gao and Steve Jackson,
*On regulated partitions* (`arXiv:2603.04693v1`), proved under standard Lean axioms:

- Exact regulation numbers in dimension $3$ (Section 8, Corollary at L1695):
  `Papers.arxiv_2603_04693.gammaC_three_eq_five` ($\gamma_c(3) = 5$) and
  `Papers.arxiv_2603_04693.gammaB_three_eq_five` ($\gamma_B(3) = 5$).
- Higher-dimensional Borel nonexistence on $F(2^{\mathbb{Z}^n})$ and sharp equivariant-pullback
  repair for general free Borel $\mathbb{Z}^n$-actions (Theorem 1.1 Part 2 / `\label{thm:hrp}`):
  `Papers.arxiv_2603_04693.no_borel_nondegenerate_minimal_regulated_freeSpace` and
  `Papers.arxiv_2603_04693.no_borel_nondegenerate_minimal_regulated_of_equivariant_from_freeSpace`
  (truncated name in prose: `..._of_equivariant_from_freeSpace`).
- Main regulation-number inequality for $n \ge 3$ (Theorem `\label{mainineq}`, L1683):
  `Papers.arxiv_2603_04693.main_ineq`
  ($n + 2 \le \gamma_B(n) \le \gamma_c(n) \le 3 \cdot 2^{n-2}$).
- Headline theorems from Section 1 (`\label{thm:main1}` and `\label{thm:main2}`):
  `Papers.arxiv_2603_04693.thm_main1_part1` (Theorem 1.1, Part 1),
  `Papers.arxiv_2603_04693.thm_main2_gamma` (Theorem 1.2), and
  `Papers.arxiv_2603_04693.thm_main2_extension` (Theorem 1.3).
- Smooth discrete-action counterexamples disproving the literal universal Polish-space
  quantification in Theorem 1.1 (Part 2) and Theorem `\label{thm:hrp}` (Erratum #2):
  `Papers.arxiv_2603_04693.not_thm_main1_part2_general_polish` and
  `Papers.arxiv_2603_04693.not_thm_hrp_general_zeroDim_polish`.

## Source correspondence

- `RegulatedPartitions20260304.tex` (`arXiv:2603.04693v1`):
  - Section 1: Theorems 1.1, 1.2, and 1.3.
  - Section 8 (`\label{thm:hrp}`, Corollary at L1695): higher-dimensional
    nonexistence, main regulation-number bounds, and $\gamma_B(3) = \gamma_c(3) = 5$.
- All earlier structural theorems (`thm:separative`, `thm:minimalrep`, `union`, `thm:regpart`,
  `lem:orthogonal`, `thm:gamma`, `thm:3dim5reg`, `thm:maxsurface0`, `lem:segrespects`) are
  re-exported alongside this module in `Papers/arxiv_2603_04693.lean`.
-/

public section

namespace Papers.arxiv_2603_04693

open BoxIntegral Set
open Combinatorics.Grid (GenIntRect)

local notation "FreeSpace " n:max => Descriptive.addFreePart Bool (Fin n → ℤ)

/-! ### 1. Exact Regulation Numbers in Dimension $3$ (Corollary at L1695) -/

section ExactDim3

private lemma five_le_gammaB_three : 5 ≤ gammaB 3 := by
  rw [gammaB_def, borelRegNum_def]
  obtain ⟨P₀, hcl₀, hnd₀, hgam₀⟩ := exists_clopen_gamma_regulated (by omega : 2 ≤ 3)
  have hne : {γ : ℕ | ∃ P : Set (Set (FreeSpace 3)),
      IsBorelRegulatedPartition 3 P ∧ IsNondegenerateActionPartition 3 P ∧
      IsGammaRegulatedAction 3 γ P}.Nonempty :=
    ⟨3 * 2 ^ (3 - 2), P₀, hcl₀.isBorel, hnd₀, hgam₀⟩
  refine le_csInf hne ?_
  rintro γ ⟨P, hborel, hnd, hγ⟩
  have hge4 : 4 ≤ γ := by
    have hγ' := isGammaRegulatedAction_def 3 γ P ▸ hγ
    obtain ⟨x⟩ := (inferInstance : Nonempty (FreeSpace 3))
    have hx := hγ'.2 x
    rw [isGammaRegulatedInt_def] at hx
    exact minimalregulated_lower hx.2
  have hne4 : γ ≠ 4 := by
    rintro rfl
    exact no_borel_nondegenerate_minimal_regulated_dim3
      ⟨P, hborel, hnd, isMinimalActionPartition_def 3 P ▸ hγ⟩
  omega

/-- Corollary (Section 8, L1695): the continuous regulation number in dimension $3$ is
$\gamma_c(3) = 5$. -/
theorem gammaC_three_eq_five : gammaC 3 = 5 := by
  have hle : gammaC 3 ≤ 5 := gammaC_three_le_five
  have hge : 5 ≤ gammaC 3 := five_le_gammaB_three.trans (gammaB_le_gammaC (by omega))
  omega

/-- Corollary (Section 8, L1695): the Borel regulation number in dimension $3$ is
$\gamma_B(3) = 5$. -/
theorem gammaB_three_eq_five : gammaB 3 = 5 := by
  have hle : gammaB 3 ≤ 5 := (gammaB_le_gammaC (by omega)).trans gammaC_three_eq_five.le
  have hge : 5 ≤ gammaB 3 := five_le_gammaB_three
  omega

end ExactDim3

/-! ### 2. Higher-Dimensional Nonexistence and Main Regulation Inequality -/

section HigherDimMain

/-- Theorem 1.1 (`\label{thm:main1}`, Part 2) and Theorem 8.4 on the
Bernoulli free part: for every $n \ge 3$, $F(2^{\mathbb{Z}^n})$ admits no Borel, nondegenerate,
minimal regulated partition. -/
theorem no_borel_nondegenerate_minimal_regulated_freeSpace {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ P : Set (Set (FreeSpace n)),
      IsBorelRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsMinimalActionPartition n P :=
  no_borel_nondegenerate_minimal_regulated_freeSpace_via_segrespects hn

/-- Sharp repair of Theorem 1.1 (`\label{thm:main1}`, Part 2, L235) and Theorem 8.4
(`\label{thm:hrp}`, L1669): for every $n \ge 3$, any measurable space $X$ with a
$\mathbb{Z}^n$-action admitting a measurable, injective, $\mathbb{Z}^n$-equivariant map
$\varphi : F(2^{\mathbb{Z}^n}) \to X$ admits no Borel, nondegenerate, minimal regulated
partition. -/
theorem no_borel_nondegenerate_minimal_regulated_of_equivariant_from_freeSpace
    {n : ℕ} (hn : 3 ≤ n) {X : Type*} [MeasurableSpace X] [AddAction (Fin n → ℤ) X]
    (φ : FreeSpace n → X) (hinj : Function.Injective φ) (hmeas : Measurable φ)
    (heq : ∀ (g : Fin n → ℤ) (x : FreeSpace n), φ (g +ᵥ x) = g +ᵥ φ x) :
    ¬ ∃ P : Set (Set X),
      IsBorelRegulatedPartition n P ∧
      IsNondegenerateActionPartition n P ∧
      IsMinimalActionPartition n P := by
  rintro ⟨P, hborel, hnd, hmin⟩
  have hborel' := isBorelRegulatedPartition_def n P ▸ hborel
  have hact := isActionRegulatedPartition_def n P ▸ hborel'.1
  let P' : Set (Set (FreeSpace n)) := (Set.preimage φ '' P) \ {∅}
  have hpre_rect : ∀ {A : Set X} {x₀ : FreeSpace n},
      A ∈ P → x₀ ∈ φ ⁻¹' A →
      ∃ (x₁ : FreeSpace n) (R : GenIntRect n),
        φ ⁻¹' A = (fun g : Fin n → ℤ ↦ g +ᵥ x₁) '' R.toSet := by
    intro A x₀ hAP hx₀
    obtain ⟨y, R, rfl⟩ := hact.2.2 A hAP
    rcases hx₀ with ⟨g₀, hg₀R, hgy⟩
    dsimp only at hgy
    let x₁ : FreeSpace n := (-g₀) +ᵥ x₀
    have hφx₁ : φ x₁ = y := by
      dsimp only [x₁]
      rw [heq, ← hgy, neg_vadd_vadd]
    refine ⟨x₁, R, ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨g, hgR, hgy'⟩
      refine ⟨g, hgR, hinj ?_⟩
      rw [heq, hφx₁, hgy']
    · rintro ⟨g, hgR, rfl⟩
      refine ⟨g, hgR, ?_⟩
      rw [heq, hφx₁]
  have hact' : IsActionRegulatedPartition n P' := by
    rw [isActionRegulatedPartition_def]
    refine ⟨fun x ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun B hB ↦ ?_⟩
    · obtain ⟨A, hAP, hφxA⟩ := hact.1 (φ x)
      refine ⟨φ ⁻¹' A, ⟨⟨A, hAP, rfl⟩, ?_⟩, hφxA⟩
      intro hemp
      have : x ∈ (∅ : Set (FreeSpace n)) := hemp ▸ hφxA
      exact this
    · rcases hB₁ with ⟨⟨A₁, hA₁P, rfl⟩, _⟩
      rcases hB₂ with ⟨⟨A₂, hA₂P, rfl⟩, _⟩
      have hAne : A₁ ≠ A₂ := fun h ↦ hne (congr_arg (Set.preimage φ) h)
      exact (hact.2.1 hA₁P hA₂P hAne).preimage φ
    · rcases hB with ⟨⟨A, hAP, rfl⟩, hne_empty⟩
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      exact hpre_rect hAP hx₀
  have hborel_P' : IsBorelRegulatedPartition n P' := by
    rw [isBorelRegulatedPartition_def]
    refine ⟨hact', fun g ↦ ?_⟩
    have heq_set : {u : FreeSpace n | ∃ B ∈ P', u ∈ B ∧ g +ᵥ u ∈ B} =
        φ ⁻¹' {y : X | ∃ A ∈ P, y ∈ A ∧ g +ᵥ y ∈ A} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, P', Set.mem_sdiff, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨⟨A, hAP, rfl⟩, _⟩, hu, hgu⟩
        have hgu' : φ (g +ᵥ u) ∈ A := hgu
        rw [heq] at hgu'
        exact ⟨A, hAP, hu, hgu'⟩
      · rintro ⟨A, hAP, hφu, hφgu⟩
        refine ⟨φ ⁻¹' A, ⟨⟨A, hAP, rfl⟩, fun hemp ↦ ?_⟩, hφu, ?_⟩
        · have : u ∈ (∅ : Set (FreeSpace n)) := hemp ▸ hφu
          exact this
        · change φ (g +ᵥ u) ∈ A
          rw [heq]
          exact hφgu
    rw [heq_set]
    exact hmeas (hborel'.2 g)
  have hnd' : IsNondegenerateActionPartition n P' := by
    rw [isNondegenerateActionPartition_def]
    intro x i
    obtain ⟨g, A, hAP, hg1, hg2⟩ := (isNondegenerateActionPartition_def n P ▸ hnd) (φ x) i
    refine ⟨g, φ ⁻¹' A, ⟨⟨A, hAP, rfl⟩, fun hemp ↦ ?_⟩, ?_, ?_⟩
    · have : g +ᵥ x ∈ (∅ : Set (FreeSpace n)) :=
        hemp ▸ (by change φ (g +ᵥ x) ∈ A; rw [heq]; exact hg1)
      exact this
    · change φ (g +ᵥ x) ∈ A; rw [heq]; exact hg1
    · change φ ((Combinatorics.Grid.stdBasisVec n i + g) +ᵥ x) ∈ A; rw [heq]; exact hg2
  have hmin' : IsMinimalActionPartition n P' := by
    rw [isMinimalActionPartition_def, isGammaRegulatedAction_def]
    refine ⟨hact', fun x ↦ ?_⟩
    have horb_eq : orbitIntPartition n x P' = orbitIntPartition n (φ x) P := by
      ext R
      simp only [mem_orbitIntPartition_iff, P', Set.mem_sdiff, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨A, hAP, hpre⟩, _⟩
        have hxA : R.lower +ᵥ φ x ∈ A := by
          rw [← heq]
          change R.lower +ᵥ x ∈ φ ⁻¹' A
          rw [hpre]
          exact ⟨R.lower, R.lower_mem_toSet, rfl⟩
        obtain ⟨y, S, rfl⟩ := hact.2.2 A hAP
        rcases hxA with ⟨g₀, hg₀S, hgy⟩
        dsimp only at hgy
        let x₁ : FreeSpace n := (-g₀ + R.lower) +ᵥ x
        have hφx₁ : φ x₁ = y := by
          dsimp only [x₁]
          rw [heq, add_vadd, ← hgy, neg_vadd_vadd]
        have hpre' : φ ⁻¹' ((fun g : Fin n → ℤ ↦ g +ᵥ y) '' S.toSet) =
            (fun g : Fin n → ℤ ↦ g +ᵥ x₁) '' S.toSet := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun ⟨g, hgS, hgy'⟩ ↦ ⟨g, hgS, hinj (by rw [heq, hφx₁, hgy'])⟩,
            fun ⟨g, hgS, hgz⟩ ↦ ⟨g, hgS, by rw [← hgz, heq, hφx₁]⟩⟩
        have himg_eq : (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet =
            (fun g : Fin n → ℤ ↦ g +ᵥ x₁) '' S.toSet := hpre.symm.trans hpre'
        have hx₁_mem : S.lower +ᵥ x₁ ∈ (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet := by
          rw [himg_eq]
          exact ⟨S.lower, S.lower_mem_toSet, rfl⟩
        rcases hx₁_mem with ⟨g₁, _, hg₁_eq⟩
        dsimp only at hg₁_eq
        let shift : Fin n → ℤ := -S.lower + g₁
        have hx₁_eq : x₁ = shift +ᵥ x := by
          dsimp only [shift]
          rw [add_vadd, hg₁_eq, neg_vadd_vadd]
        have himg_eq₂ : (fun g : Fin n → ℤ ↦ g +ᵥ x) '' R.toSet =
            (fun g : Fin n → ℤ ↦ g +ᵥ x) '' (rectShift shift S).toSet := by
          rw [himg_eq, hx₁_eq]
          ext z
          simp only [Set.mem_image, mem_rectShift_toSet_iff]
          constructor
          · rintro ⟨g, hgS, rfl⟩
            exact ⟨g + shift, by simpa [add_sub_cancel_right] using hgS, add_vadd g shift x⟩
          · rintro ⟨g, hgS, rfl⟩
            exact ⟨g - shift, hgS, by rw [← add_vadd, sub_add_cancel]⟩
        have hR_eq : R = rectShift shift S := by
          refine GenIntRect.toSet_injective n (Set.image_injective.mpr ?_ himg_eq₂)
          intro a b hab
          have h0 : (-b + a) +ᵥ x = x := by
            rw [add_vadd]
            exact neg_vadd_eq_iff.mpr hab
          have heq0 := (isFreeAddAction_def n (FreeSpace n) ▸ isFreeAddAction_addFreePart n)
            (-b + a) x h0
          have := congr_arg (b + ·) heq0
          simpa [add_assoc] using this
        subst hR_eq
        have hA_eq : (fun g : Fin n → ℤ ↦ g +ᵥ y) '' S.toSet =
            (fun g : Fin n → ℤ ↦ g +ᵥ φ x) '' (rectShift shift S).toSet := by
          rw [← hφx₁, hx₁_eq, heq]
          ext z
          simp only [Set.mem_image, mem_rectShift_toSet_iff]
          constructor
          · rintro ⟨g, hgS, rfl⟩
            exact ⟨g + shift, by simpa [add_sub_cancel_right] using hgS, add_vadd g shift (φ x)⟩
          · rintro ⟨g, hgS, rfl⟩
            exact ⟨g - shift, hgS, by rw [← add_vadd, sub_add_cancel]⟩
        rwa [← hA_eq]
      · intro hR
        refine ⟨⟨(fun g : Fin n → ℤ ↦ g +ᵥ φ x) '' R.toSet, hR, ?_⟩, ?_⟩
        · ext z
          simp only [Set.mem_preimage, Set.mem_image]
          exact ⟨fun ⟨g, hgR, hgz⟩ ↦ ⟨g, hgR, hinj (by rw [heq, hgz])⟩,
            fun ⟨g, hgR, hgz⟩ ↦ ⟨g, hgR, by rw [← hgz, heq]⟩⟩
        · intro hemp
          have : R.lower +ᵥ x ∈ (∅ : Set (FreeSpace n)) :=
            hemp ▸ ⟨R.lower, R.lower_mem_toSet, rfl⟩
          exact this
    rw [horb_eq]
    exact (isGammaRegulatedAction_def n (n + 1) P ▸
      (isMinimalActionPartition_def n P ▸ hmin)).2 (φ x)
  exact no_borel_nondegenerate_minimal_regulated_freeSpace hn ⟨P', hborel_P', hnd', hmin'⟩

/-- Theorem 8.5 (`\label{mainineq}`, L1683): for every $n \ge 3$,
$n + 2 \le \gamma_B(n) \le \gamma_c(n) \le 3 \cdot 2^{n - 2}$. -/
theorem main_ineq {n : ℕ} (hn : 3 ≤ n) :
    n + 2 ≤ gammaB n ∧ gammaB n ≤ gammaC n ∧ gammaC n ≤ 3 * 2 ^ (n - 2) := by
  have hge1 : n + 1 ≤ gammaB n := add_one_le_gammaB (by omega)
  have hne : gammaB n ≠ n + 1 := by
    intro heq
    rw [gammaB_def, borelRegNum_def] at heq
    obtain ⟨P₀, hcl₀, hnd₀, hgam₀⟩ := exists_clopen_gamma_regulated (by omega : 2 ≤ n)
    have hS_ne : {γ : ℕ | ∃ P : Set (Set (FreeSpace n)),
        IsBorelRegulatedPartition n P ∧ IsNondegenerateActionPartition n P ∧
        IsGammaRegulatedAction n γ P}.Nonempty :=
      ⟨3 * 2 ^ (n - 2), P₀, hcl₀.isBorel, hnd₀, hgam₀⟩
    obtain ⟨P, hborel, hnd, hγ⟩ := Nat.sInf_mem hS_ne
    rw [heq] at hγ
    exact no_borel_nondegenerate_minimal_regulated_freeSpace hn
      ⟨P, hborel, hnd, isMinimalActionPartition_def n P ▸ hγ⟩
  exact ⟨by omega, gammaB_le_gammaC (by omega), gammaC_le_three_mul_two_pow (by omega)⟩

end HigherDimMain

/-! ### 3. Main Theorems of Section 1 (`\label{thm:main1}` and `\label{thm:main2}`) -/

section IntroMainTheorems

/-- Theorem 1.1 (`\label{thm:main1}`, Part 1, L235): for any free Borel action of $\mathbb{Z}^2$
on a Polish space $X$, there exists a Borel, nondegenerate, minimal regulated partition of $X$. -/
theorem thm_main1_part1 {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddAction (Fin 2 → ℤ) X]
    (hfree : IsFreeAddAction 2 X) (hborel : IsBorelAddAction 2 X) :
    ∃ P : Set (Set X),
      IsBorelRegulatedPartition 2 P ∧
      IsNondegenerateActionPartition 2 P ∧
      IsMinimalActionPartition 2 P :=
  exists_borel_minimal_regulated_dim2 hfree hborel

/-- Theorem 1.2 (`\label{thm:main2}`, L259): $\gamma_B(2) = \gamma_c(2) = 3$,
$n + 2 \le \gamma_B(n) \le \gamma_c(n) \le 3 \cdot 2^{n - 2}$ for all $n \ge 3$, and
$\gamma_B(3) = \gamma_c(3) = 5$. -/
theorem thm_main2_gamma :
    (gammaB 2 = 3 ∧ gammaC 2 = 3) ∧
    (∀ n : ℕ, 3 ≤ n →
      n + 2 ≤ gammaB n ∧ gammaB n ≤ gammaC n ∧ gammaC n ≤ 3 * 2 ^ (n - 2)) ∧
    (gammaB 3 = 5 ∧ gammaC 3 = 5) :=
  ⟨⟨gammaB_two, gammaC_two⟩, fun _ hn ↦ main_ineq hn,
    ⟨gammaB_three_eq_five, gammaC_three_eq_five⟩⟩

/-- Theorem 1.3 (`\label{thm:main2}`, L273): finite subrectangle extension dichotomy for minimal
locally regulated partitions ($n = 2$ positive vs. $n \ge 3$ negative). -/
theorem thm_main2_extension :
    (∀ (R : Box (Fin 2)) (P₀ : Finset (Box (Fin 2))),
      (∀ Q ∈ P₀, Q ≤ R) →
      (P₀ : Set (Box (Fin 2))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) →
      ∃ P : Finset (Box (Fin 2)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P) ∧
    (∀ (n : ℕ), 3 ≤ n → ∀ (R : Box (Fin n)),
      ∃ P₀ : Finset (Box (Fin n)),
        (∀ Q ∈ P₀, Q ≤ R) ∧
        (P₀ : Set (Box (Fin n))).PairwiseDisjoint (fun Q ↦ Box.Icc Q) ∧
        ¬ ∃ P : Finset (Box (Fin n)), IsMinimalLocallyRegulated R P ∧ P₀ ⊆ P) :=
  minimal_locally_regulated_extension_dichotomy

end IntroMainTheorems

/-! ### 4. Counterexamples to Literal Universal Polish-Space Formulations (Erratum #2) -/

section SmoothCounterexamples

private def doubleIntRect {n : ℕ} (R : GenIntRect n) : GenIntRect n where
  lower := fun i ↦ 2 * R.lower i
  upper := fun i ↦ 2 * R.upper i + 1
  le := fun i ↦ by have := R.le i; omega

private lemma intRectCube_doubleIntRect {n : ℕ} (R : GenIntRect n) :
    intRectCube (doubleIntRect R) =
      shiftBox (fun _ ↦ 1 / 2) (scaleBox 2 (by norm_num) (intRectCube R)) := by
  have hlo : (intRectCube (doubleIntRect R)).lower =
      (shiftBox (fun _ ↦ 1 / 2) (scaleBox 2 (by norm_num) (intRectCube R))).lower := by
    funext i
    simp only [intRectCube_lower, doubleIntRect, shiftBox_lower, scaleBox_lower]
    push_cast
    ring
  have hup : (intRectCube (doubleIntRect R)).upper =
      (shiftBox (fun _ ↦ 1 / 2) (scaleBox 2 (by norm_num) (intRectCube R))).upper := by
    funext i
    simp only [intRectCube_upper, doubleIntRect, shiftBox_upper, scaleBox_upper]
    push_cast
    ring
  exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]

private lemma exists_nondegenerate_minimal_regulated_int (n : ℕ) :
    ∃ Q : Set (GenIntRect n), IsMinimalRegulatedInt Q ∧ IsNondegenerateIntPartition Q := by
  obtain ⟨Q₀, hmin₀⟩ := exists_minimal_regulated_int n
  have hQ₀' := isGammaRegulatedInt_def (n + 1) Q₀ ▸ (isMinimalRegulatedInt_def Q₀ ▸ hmin₀)
  have hpart₀ := isIntRectPartition_def Q₀ ▸ hQ₀'.1
  let Q : Set (GenIntRect n) := doubleIntRect '' Q₀
  have hpart : IsIntRectPartition Q := by
    rw [isIntRectPartition_def]
    refine ⟨fun x ↦ ?_, ?_⟩
    · obtain ⟨R, hRQ₀, hxR⟩ := hpart₀.1 (fun i ↦ x i / 2)
      refine ⟨doubleIntRect R, ⟨R, hRQ₀, rfl⟩, fun i ↦ ?_⟩
      have hxi := hxR i
      dsimp only [doubleIntRect] at hxi ⊢
      omega
    · rintro _ ⟨R₁, hR₁, rfl⟩ _ ⟨R₂, hR₂, rfl⟩ hne
      have hRne : R₁ ≠ R₂ := fun h ↦ hne (congr_arg doubleIntRect h)
      change Disjoint (doubleIntRect R₁).toSet (doubleIntRect R₂).toSet
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hdisj := Set.disjoint_left.mp (hpart₀.2 hR₁ hR₂ hRne)
      exact hdisj (a := fun i ↦ x i / 2)
        (fun i ↦ by have h1 := hx₁ i; dsimp only [doubleIntRect] at h1 ⊢; omega)
        (fun i ↦ by have h2 := hx₂ i; dsimp only [doubleIntRect] at h2 ⊢; omega)
  have hmin_real : IsMinimalRegulated (inducedRealPartition Q) := by
    have hreg := isRegulatedPartition_inducedRealPartition hpart
    rw [isMinimalRegulated_iff_forall_partitionNum_eq hreg]
    intro y
    let y₀ : Fin n → ℝ := fun i ↦ (y i - 1 / 2) / 2
    have hy_map : ∀ R : GenIntRect n,
        y ∈ Box.Icc (intRectCube (doubleIntRect R)) ↔ y₀ ∈ Box.Icc (intRectCube R) := fun R ↦ by
      simp only [mem_boxIcc_iff, intRectCube_lower, intRectCube_upper, doubleIntRect, y₀]
      refine forall_congr' fun i ↦ ?_
      push_cast
      constructor <;> intro h <;> constructor <;> linarith
    have hbi_map : ∀ (R : GenIntRect n) (i : Fin n),
        boundaryIncidence (intRectCube (doubleIntRect R)) y i =
          boundaryIncidence (intRectCube R) y₀ i := fun R i ↦ by
      classical
      rw [boundaryIncidence_def, boundaryIncidence_def]
      simp only [intRectCube_lower, intRectCube_upper, doubleIntRect, y₀]
      push_cast
      have h1 : (y i = 2 * (R.lower i : ℝ) - 1 / 2) ↔
          ((y i - 1 / 2) / 2 = (R.lower i : ℝ) - 1 / 2) := by
        constructor <;> intro h <;> linarith
      have h2 : (y i = 2 * (R.upper i : ℝ) + 1 + 1 / 2) ↔
          ((y i - 1 / 2) / 2 = (R.upper i : ℝ) + 1 / 2) := by
        constructor <;> intro h <;> linarith
      simp only [h1, h2]
    have hpn_eq : partitionNum (inducedRealPartition Q) y =
        partitionNum (inducedRealPartition Q₀) y₀ := by
      rw [partitionNum_def, partitionNum_def]
      have hcb : containingBoxes (inducedRealPartition Q) y =
          (fun B ↦ shiftBox (fun _ ↦ 1 / 2) (scaleBox 2 (by norm_num) B)) ''
            containingBoxes (inducedRealPartition Q₀) y₀ := by
        ext B
        simp only [mem_containingBoxes_iff, inducedRealPartition_def, Set.mem_image, Q]
        constructor
        · rintro ⟨⟨_, ⟨R, hRQ₀, rfl⟩, rfl⟩, hyR⟩
          exact ⟨intRectCube R, ⟨⟨R, hRQ₀, rfl⟩, (hy_map R).mp hyR⟩,
            (intRectCube_doubleIntRect R).symm⟩
        · rintro ⟨_, ⟨⟨R, hRQ₀, rfl⟩, hy₀R⟩, rfl⟩
          exact ⟨⟨doubleIntRect R, ⟨R, hRQ₀, rfl⟩, intRectCube_doubleIntRect R⟩,
            by rw [← intRectCube_doubleIntRect]; exact (hy_map R).mpr hy₀R⟩
      rw [hcb, Set.ncard_image_of_injective]
      intro B₁ B₂ h
      have hlo : B₁.lower = B₂.lower := funext fun i ↦ by
        have := congr_fun (congr_arg Box.lower h) i
        simp only [shiftBox_lower, scaleBox_lower] at this
        linarith
      have hup : B₁.upper = B₂.upper := funext fun i ↦ by
        have := congr_fun (congr_arg Box.upper h) i
        simp only [shiftBox_upper, scaleBox_upper] at this
        linarith
      exact Box.ext_iff.mpr fun z ↦ by simp only [Box.mem_def, hlo, hup]
    have hbr_eq : boundaryRank (inducedRealPartition Q) y =
        boundaryRank (inducedRealPartition Q₀) y₀ := by
      rw [boundaryRank_def, boundaryRank_def]
      congr 1
      ext i
      simp only [mem_boundaryVecs_iff, isBoundaryVec_def, inducedRealPartition_def,
        Set.mem_image, Q]
      constructor
      · rintro ⟨_, ⟨_, ⟨R, hRQ₀, rfl⟩, rfl⟩, hyR, hinc⟩
        exact ⟨intRectCube R, ⟨R, hRQ₀, rfl⟩, (hy_map R).mp hyR, hbi_map R i ▸ hinc⟩
      · rintro ⟨_, ⟨R, hRQ₀, rfl⟩, hy₀R, hinc⟩
        exact ⟨intRectCube (doubleIntRect R), ⟨doubleIntRect R, ⟨R, hRQ₀, rfl⟩, rfl⟩,
          (hy_map R).mpr hy₀R, (hbi_map R i).symm ▸ hinc⟩
    rw [hpn_eq, hbr_eq]
    exact partitionNum_eq_boundaryRank_add_one_of_isMinimalRegulated
      (isMinimalRegulated_def (inducedRealPartition Q₀) ▸ hQ₀'.2) y₀
  refine ⟨Q, ?_, ?_⟩
  · rw [isMinimalRegulatedInt_def, isGammaRegulatedInt_def, ← isMinimalRegulated_def]
    exact ⟨hpart, hmin_real⟩
  · rw [isNondegenerateIntPartition_def]
    intro i
    obtain ⟨R₀, hR₀Q₀, _⟩ := hpart₀.1 0
    refine ⟨doubleIntRect R₀, ⟨R₀, hR₀Q₀, rfl⟩, ?_⟩
    dsimp only [doubleIntRect]
    have := R₀.le i
    omega

/-- Erratum #2 disproof (Theorem 8.4, L1669): literal universal quantification
over *all* free Borel $\mathbb{Z}^n$-actions on $0$-dimensional Polish spaces fails for the
smooth left-translation action on the discrete Polish space $X = \mathbb{Z}^n$. -/
theorem not_thm_hrp_general_zeroDim_polish {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [ZeroDimensionalSpace X]
        [MeasurableSpace X] [BorelSpace X] [AddAction (Fin n → ℤ) X],
        IsFreeAddAction n X → IsBorelAddAction n X →
        ¬ ∃ P : Set (Set X),
          IsBorelRegulatedPartition n P ∧
          IsNondegenerateActionPartition n P ∧
          IsMinimalActionPartition n P) := by
  intro hAll
  have _ : Fin n := ⟨0, hn⟩
  obtain ⟨Q, hmin, hnd⟩ := exists_nondegenerate_minimal_regulated_int n
  obtain ⟨_, _, hfree, _, hborel, P, _, hPborel, hPnd, hPmin⟩ :=
    exists_smooth_borel_minimal_regulated_of_int hmin hnd
  exact hAll (Fin n → ℤ) hfree hborel ⟨P, hPborel, hPnd, hPmin⟩

/-- Erratum #2 disproof (Theorem 1.1, Part 2, L235): literal universal
quantification over *all* free Borel $\mathbb{Z}^n$-actions on Polish spaces fails for the
smooth left-translation action on $X = \mathbb{Z}^n$. -/
theorem not_thm_main1_part2_general_polish {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ (X : Type) [TopologicalSpace X] [PolishSpace X]
        [MeasurableSpace X] [BorelSpace X] [AddAction (Fin n → ℤ) X],
        IsFreeAddAction n X → IsBorelAddAction n X →
        ¬ ∃ P : Set (Set X),
          IsBorelRegulatedPartition n P ∧
          IsNondegenerateActionPartition n P ∧
          IsMinimalActionPartition n P) := by
  intro hAll
  exact not_thm_hrp_general_zeroDim_polish hn fun X _ _ _ _ _ _ hfree hborel ↦
    hAll X hfree hborel

end SmoothCounterexamples

end Papers.arxiv_2603_04693
