module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08166.ChromaticHomologyBasis

import Mathlib.Tactic.FinCases

/-!
# Explicit $L$-Fuzzy Homology Computations and Counterexamples on the Bi-Chromatic Complex

This module formalizes under standard Lean axioms the constraint-system and kernel-projection
computations of $L$-fuzzy simplicial homology, level-cut reconstructions, closed-form membership
formulas, and strict-inclusion counterexamples on the planar bi-chromatic simplicial complex from
Javier Perera-Lago, Alvaro Torras-Casas, and Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology*
(`arXiv:2604.08166v1`, Section 8 Parts 2–3, Remarks 8.1–8.2, and Section 7):

1. **Dimension-$1$ value sets, constraint solvability, and $\eta_1$**
   (`fuzzyValueSet_bichromaticSimplices_one_diff_bot`, `fuzzyValueSet_bichromaticChains_one`,
   `thresholdIndexSet_bichromaticSubcomplex_one_inf`,
   `thresholdIndexSet_bichromaticSubcomplex_one_gen_zero`,
   `thresholdIndexSet_bichromaticSubcomplex_one_top`,
   `isConstraintSolution_f1_1_gen_zero_iff`, `not_constraintSolvable_f1_1_top`,
   `bichromaticFuzzyHomology_one_class_f1_1`, `bichromaticFuzzyHomology_one_smul_class_f1_1`):
   exact value sets $L(\delta_1) \setminus \{0\} = \{x \wedge y, x\}$ and
   $L(\kappa_1) = \{x \wedge y, x, 1\}$, threshold index sets $I(\ell)$, solvability of
   $S(f^1_1, I(\ell))$, and $\eta_1(k [f^1_1])$.
2. **Dimension-$0$ value sets, solvable submodules $H_0(\ell)$, cuts $\eta_0^{\ge \ell}$, and
   closed-form formula for $\eta_0$** (`fuzzyValueSet_bichromaticSimplices_zero_diff_bot`,
   `fuzzyValueSet_bichromaticChains_zero`, `solvableSubmodule_bichromatic_zero_bot`,
   `solvableSubmodule_bichromatic_zero_inf`, `solvableSubmodule_bichromatic_zero_gen_zero`,
   `solvableSubmodule_bichromatic_zero_gen_one`, `solvableSubmodule_bichromatic_zero_sup`,
   `solvableSubmodule_bichromatic_zero_top`, `cutSubmodule_bichromaticFuzzyHomology_zero_eq`,
   `bichromaticFuzzyHomology_zero_apply`, `bichromaticFuzzyHomology_zero_class_f0_1`,
   `bichromaticFuzzyHomology_zero_class_f0_2`): kernel-projection computation of $H_0(\ell)$ and
   $\eta_0^{\ge \ell}$ across all six elements of `FreeDistribLattice (Fin 2)` and the three-case
   formula for $\eta_0(\varphi_1 [f^0_1] + \varphi_2 [f^0_2])$.
3. **Strict-inclusion counterexamples and end-to-end instantiation**
   (`solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule`,
   `solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf`,
   `not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty`,
   `not_iInf_empty_le_solvableSubmodule_zero_sInf_empty`,
   `bichromatic_end_to_end_pipeline`): strict inclusions $H_0(x \vee y) \subsetneq
   \eta_0^{\ge x \vee y}$ and $H_0(x \vee y) \subsetneq H_0(x) \cap H_0(y)$, refutation of the
   unrestricted $S = \emptyset$ meet inclusion on `bichromaticComplex`, and simultaneous
   instantiation of the constraint-system and kernel-projection theorems on `bichromaticComplex`.

## Main declarations

- `Papers.arxiv_2604_08166.fuzzyValueSet_bichromaticSimplices_one_diff_bot`,
  `Papers.arxiv_2604_08166.fuzzyValueSet_bichromaticChains_one`,
  `Papers.arxiv_2604_08166.isConstraintSolution_f1_1_gen_zero_iff`,
  `Papers.arxiv_2604_08166.not_constraintSolvable_f1_1_top`,
  `Papers.arxiv_2604_08166.bichromaticFuzzyHomology_one_class_f1_1`,
  `Papers.arxiv_2604_08166.bichromaticFuzzyHomology_one_smul_class_f1_1`.
- `Papers.arxiv_2604_08166.fuzzyValueSet_bichromaticSimplices_zero_diff_bot`,
  `Papers.arxiv_2604_08166.fuzzyValueSet_bichromaticChains_zero`,
  `Papers.arxiv_2604_08166.solvableSubmodule_bichromatic_zero_gen_zero`,
  `Papers.arxiv_2604_08166.solvableSubmodule_bichromatic_zero_gen_one`,
  `Papers.arxiv_2604_08166.solvableSubmodule_bichromatic_zero_sup`,
  `Papers.arxiv_2604_08166.cutSubmodule_bichromaticFuzzyHomology_zero_eq`,
  `Papers.arxiv_2604_08166.bichromaticFuzzyHomology_zero_apply`,
  `Papers.arxiv_2604_08166.bichromaticFuzzyHomology_zero_class_f0_1`,
  `Papers.arxiv_2604_08166.bichromaticFuzzyHomology_zero_class_f0_2`.
- `Papers.arxiv_2604_08166.solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule`,
  `Papers.arxiv_2604_08166.solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf`,
  `Papers.arxiv_2604_08166.not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty`,
  `Papers.arxiv_2604_08166.not_iInf_empty_le_solvableSubmodule_zero_sInf_empty`,
  `Papers.arxiv_2604_08166.bichromatic_end_to_end_pipeline`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
- `\label{sec:example}` Part 2 (lines 1718–1781):
  `fuzzyChains_bichromaticSubcomplex_eq_top_iff`, `fuzzyChains_bichromaticSubcomplex_ne_bot`,
  `fuzzyChains_bichromaticSubcomplex_one_ne_sup`, `bichromaticFuzzyHomology_eq_top_iff`,
  `bichromaticFuzzyHomology_ne_bot`, `fuzzyValueSet_bichromaticSimplices_one_diff_bot`,
  `fuzzyValueSet_bichromaticChains_one`, `thresholdIndexSet_bichromaticSubcomplex_one_inf`,
  `thresholdIndexSet_bichromaticSubcomplex_one_gen_zero`,
  `thresholdIndexSet_bichromaticSubcomplex_one_top`,
  `constraintSolvable_f1_1_inf`, `isConstraintSolution_f1_1_gen_zero_iff`,
  `constraintSolvable_f1_1_gen_zero`, `not_constraintSolvable_f1_1_top`,
  `bichromaticFuzzyHomology_one_class_f1_1`, `bichromaticFuzzyHomology_one_smul_class_f1_1`.
- `\label{sec:example}` Part 3 (lines 1782–1881):
  `fuzzyValueSet_bichromaticSimplices_zero_diff_bot`, `fuzzyValueSet_bichromaticChains_zero`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_bot`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_inf`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_gen_zero`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_gen_one`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_sup`,
  `thresholdIndexSet_bichromaticSubcomplex_zero_top`,
  `solvableSubmodule_bichromatic_zero_bot`, `solvableSubmodule_bichromatic_zero_inf`,
  `solvableSubmodule_bichromatic_zero_gen_zero`, `solvableSubmodule_bichromatic_zero_gen_one`,
  `solvableSubmodule_bichromatic_zero_sup`, `solvableSubmodule_bichromatic_zero_top`,
  `cutSubmodule_bichromaticFuzzyHomology_zero_eq`,
  `weakCut_bichromaticFuzzyHomology_zero_eq`, `bichromaticFuzzyHomology_zero_apply`,
  `bichromaticFuzzyHomology_zero_class_f0_1`, `bichromaticFuzzyHomology_zero_class_f0_2`.
- `\label{rem:counterexample1}`,
  `\label{prop:hdl_projection}` (lines 1281–1474, 1882–1892):
  `solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule`,
  `solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf`,
  `not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty`,
  `not_iInf_empty_le_solvableSubmodule_zero_sInf_empty`,
  `bichromatic_end_to_end_pipeline`.

## Formalization Notes

- `arXiv:2604.08166v1`, Section 7, `\label{thm:hdl_properties}` item (iv) (`\label{item:hdl_meet}`,
  line 1293 vs proof line 1342): the statement writes $H_d(\bigwedge S) \supseteq
  \bigcap_{\ell \in S} H_d(\ell)$ without excluding $S = \emptyset$. On `bichromaticComplex` over
  `ℤ` and `FreeDistribLattice (Fin 2)` (satisfying $\mu^* = \Delta$ and meet-primality of $\bot$),
  $H_0(\bigwedge \emptyset) = H_0(1) = \{0\}$ whereas $\bigcap_{\ell \in \emptyset} H_0(\ell) =
  H_0 \cong \mathbb{Z}^2$ contains $[f^0_1] \ne 0$;
  `not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty` and
  `not_iInf_empty_le_solvableSubmodule_zero_sInf_empty` refute the $S = \emptyset$ instance
  directly on the Section 8 complex.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

/-! ### Dimension-$1$ Value Sets, Constraint Solvability, and $\eta_1([f^1_1])$ -/

section DimensionOneFuzzyHomology

private lemma mulVec_reindex_eval {m₁ m₂ k₁ k₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂)
    (M₁ : Matrix (Fin m₁) (Fin k₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin k₂) ℤ)
    (hM : M₁.reindex (finCongr hm) (finCongr hk) = M₂) (v : Fin k₁ → ℤ) (i : Fin m₂) :
    (M₁ *ᵥ v) (Fin.cast hm.symm i) = (M₂ *ᵥ (v ∘ (finCongr hk).symm)) i := by
  subst hm; subst hk; exact congrFun (congrArg (· *ᵥ v) hM) i

private lemma mem_empty_dual_iff_eq_top {S : Type*} (ℓ : FreeDistribLattice S) :
    OrderDual.toDual (∅ : Finset S) ∈ ℓ ↔ ℓ = ⊤ := by
  refine ⟨fun he ↦ ?_, fun h ↦ h ▸ FreeDistribLattice.mem_top _⟩
  ext A
  exact ⟨fun _ ↦ FreeDistribLattice.mem_top A,
    fun _ ↦ ℓ.isLowerSet (Finset.empty_subset (OrderDual.ofDual A)) he⟩

private lemma not_top_le_gen {S : Type*} (c : S) : ¬ (⊤ ≤ FreeDistribLattice.gen c) := by
  intro hle
  have hm : OrderDual.toDual (∅ : Finset S) ∈ FreeDistribLattice.gen c :=
    SetLike.mem_coe.mp (FreeDistribLattice.le_iff_subset.mp hle
      (SetLike.mem_coe.mpr (FreeDistribLattice.mem_top _)))
  rw [FreeDistribLattice.mem_gen_iff] at hm; simp at hm

private lemma six_elements_ne :
    let x := FreeDistribLattice.gen (0 : Fin 2)
    let y := FreeDistribLattice.gen (1 : Fin 2)
    (⊥ ≠ x ⊓ y ∧ ⊥ ≠ x ∧ ⊥ ≠ y ∧ ⊥ ≠ x ⊔ y ∧ (⊥ : FreeDistribLattice (Fin 2)) ≠ ⊤) ∧
    (x ⊓ y ≠ x ∧ x ⊓ y ≠ y ∧ x ⊓ y ≠ x ⊔ y ∧ x ⊓ y ≠ ⊤) ∧
    (x ≠ y ∧ x ≠ x ⊔ y ∧ x ≠ ⊤) ∧
    (y ≠ x ⊔ y ∧ y ≠ ⊤) ∧
    x ⊔ y ≠ ⊤ := by
  have h0 := FreeDistribLattice.nodup_six_elements_fin2
  rw [List.nodup_cons] at h0; obtain ⟨hb, h1⟩ := h0
  rw [List.nodup_cons] at h1; obtain ⟨hi, h2⟩ := h1
  rw [List.nodup_cons] at h2; obtain ⟨hx, h3⟩ := h2
  rw [List.nodup_cons] at h3; obtain ⟨hy, h4⟩ := h3
  rw [List.nodup_cons] at h4; obtain ⟨hs, _⟩ := h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hi hx hy hs
  push Not at hb hi hx hy hs
  exact ⟨hb, hi, hx, hy, hs⟩

private lemma not_gen_zero_le_inf :
    ¬ (FreeDistribLattice.gen (0 : Fin 2) ≤
        FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1) :=
  fun h ↦ FreeDistribLattice.not_gen_zero_le_gen_one_fin2 (h.trans inf_le_right)

private lemma not_sup_le_gen_zero :
    ¬ (FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 ≤
        FreeDistribLattice.gen 0) :=
  fun h ↦ FreeDistribLattice.not_gen_one_le_gen_zero_fin2 (le_sup_right.trans h)

private lemma not_sup_le_gen_one :
    ¬ (FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 ≤
        FreeDistribLattice.gen 1) :=
  fun h ↦ FreeDistribLattice.not_gen_zero_le_gen_one_fin2 (le_sup_left.trans h)

/-- In every degree `d`, a $d$-chain on `bichromaticComplex` has grade `⊤` in
`fuzzyChains bichromaticSubcomplex ℤ d` if and only if it is the zero chain. -/
theorem fuzzyChains_bichromaticSubcomplex_eq_top_iff (d : ℤ)
    (c : ChainModule bichromaticComplex ℤ d) :
    fuzzyChains bichromaticSubcomplex ℤ d c = ⊤ ↔ c = 0 := by
  refine ⟨fun htop ↦ ?_, fun hc ↦ hc ▸ (fuzzyChains bichromaticSubcomplex ℤ d).map_zero⟩
  by_contra hne
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨v, hv⟩ := Simplex.nonempty_finset s
  have hle : fuzzyChains bichromaticSubcomplex ℤ d c ≤
      FreeDistribLattice.gen (bichromaticColoring v) := by
    rw [fuzzyChains_apply]
    refine (iInf₂_le s hs).trans ?_
    rw [bichromaticSubcomplex_apply]
    exact iInf₂_le v hv
  rw [htop] at hle
  exact not_top_le_gen (bichromaticColoring v) hle

/-- No $d$-chain on `bichromaticComplex` has membership grade `⊥` in
`fuzzyChains bichromaticSubcomplex ℤ d`. -/
theorem fuzzyChains_bichromaticSubcomplex_ne_bot (d : ℤ)
    (c : ChainModule bichromaticComplex ℤ d) :
    fuzzyChains bichromaticSubcomplex ℤ d c ≠ ⊥ := by
  have huniv := fuzzySupport_fuzzyChains_eq_univ bichromaticSubcomplex ℤ d
    bichromaticSubcomplex_supportComplex (FreeDistribLattice.infPrime_bot (Fin 2))
  have hmem : c ∈ fuzzySupport (fuzzyChains bichromaticSubcomplex ℤ d).toLFuzzySet := by
    rw [huniv]; trivial
  exact (mem_fuzzySupport_iff.mp hmem).ne'

/-- In every degree `d`, a homology class `q ∈ HomologyModule bichromaticComplex ℤ d` satisfies
`bichromaticFuzzyHomology d q = ⊤` if and only if `q = 0`. -/
@[simp] theorem bichromaticFuzzyHomology_eq_top_iff (d : ℤ)
    (q : HomologyModule bichromaticComplex ℤ d) :
    bichromaticFuzzyHomology d q = ⊤ ↔ q = 0 := by
  refine ⟨fun htop ↦ ?_, fun hq ↦ hq ▸ (bichromaticFuzzyHomology d).map_zero⟩
  rw [← mem_empty_dual_iff_eq_top, bichromaticFuzzyHomology_def,
    fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains, FreeDistribLattice.mem_iSup_iff] at htop
  obtain ⟨z, hz⟩ := htop
  rw [FreeDistribLattice.mem_iSup_iff] at hz
  obtain ⟨rfl, hmem⟩ := hz
  have hz0 : z.1 = 0 :=
    (fuzzyChains_bichromaticSubcomplex_eq_top_iff d z.1).mp
      ((mem_empty_dual_iff_eq_top _).mp hmem)
  have hzeq : z = 0 := Subtype.ext hz0
  rw [hzeq, map_zero]

/-- No homology class `q ∈ HomologyModule bichromaticComplex ℤ d` has grade `⊥` under
`bichromaticFuzzyHomology d`. -/
theorem bichromaticFuzzyHomology_ne_bot (d : ℤ) (q : HomologyModule bichromaticComplex ℤ d) :
    bichromaticFuzzyHomology d q ≠ ⊥ := by
  rw [bichromaticFuzzyHomology_def]
  have huniv := fuzzySupport_fuzzyHomologyOnH_eq_univ bichromaticSubcomplex ℤ d
    bichromaticSubcomplex_supportComplex (FreeDistribLattice.infPrime_bot (Fin 2))
  have hmem : q ∈ fuzzySupport (fuzzyHomologyOnH bichromaticSubcomplex ℤ d
      bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2))).toLFuzzySet := by
    rw [huniv]; trivial
  exact (mem_fuzzySupport_iff.mp hmem).ne'

private lemma bichromaticSubcomplex_simplex1_grades (i : Fin 5) :
    bichromaticSubcomplex (Simplex.toFace (bichromaticSimplex1Equiv i)) =
      if i = 2 ∨ i = 4 then FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1
      else FreeDistribLattice.gen 0 := by
  fin_cases i
  · exact bichromaticSubcomplex_edge_01
  · exact bichromaticSubcomplex_edge_03
  · exact bichromaticSubcomplex_edge_12
  · exact bichromaticSubcomplex_edge_13
  · exact bichromaticSubcomplex_edge_23

/-- Exact non-bottom value set of $1$-simplices:
`L(δ_1) \ {⊥} = {x ⊓ y, x}` in `FreeDistribLattice (Fin 2)`. -/
theorem fuzzyValueSet_bichromaticSimplices_one_diff_bot :
    fuzzyValueSet (fuzzySimplices bichromaticSubcomplex ℤ 1) \ {⊥} =
      {FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1, FreeDistribLattice.gen 0} := by
  rw [fuzzyValueSet_fuzzySimplices_diff_bot bichromaticSubcomplex ℤ 1
    bichromaticSubcomplex_supportComplex]
  ext ℓ; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨i, rfl⟩ := bichromaticSimplex1Equiv.surjective s
    rw [bichromaticSubcomplex_simplex1_grades]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · rintro (rfl | rfl)
    · exact ⟨bichromaticSimplex1Equiv 2, bichromaticSubcomplex_edge_12⟩
    · exact ⟨bichromaticSimplex1Equiv 0, bichromaticSubcomplex_edge_01⟩

private lemma set_subset_pair_cases {α : Type*} {a b : α} {S : Set α} (hS : S ⊆ {a, b}) :
    S = ∅ ∨ S = {a} ∨ S = {b} ∨ S = {a, b} := by
  classical
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · right; right; right; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ hS hz, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
  · right; left; ext z
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hz ↦ (hS hz).resolve_right fun hzb ↦ hb (hzb ▸ hz), fun hza ↦ hza ▸ ha⟩
  · right; right; left; ext z
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hz ↦ (hS hz).resolve_left fun hza ↦ ha (hza ▸ hz), fun hzb ↦ hzb ▸ hb⟩
  · left; ext z; simp only [Set.mem_empty_iff_false, iff_false]
    intro hz; rcases hS hz with hza | hzb <;> [exact ha (hza ▸ hz); exact hb (hzb ▸ hz)]

/-- Exact value set of $1$-chains:
`L(κ_1) = {x ⊓ y, x, ⊤}` in `FreeDistribLattice (Fin 2)`. -/
theorem fuzzyValueSet_bichromaticChains_one :
    fuzzyValueSet (fuzzyChains bichromaticSubcomplex ℤ 1).toLFuzzySet =
      {FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1, FreeDistribLattice.gen 0, ⊤} := by
  rw [fuzzyValueSet_fuzzyChains_eq bichromaticSubcomplex ℤ 1 bichromaticSubcomplex_supportComplex,
    fuzzyValueSet_bichromaticSimplices_one_diff_bot]
  ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases set_subset_pair_cases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr sInf_empty)
    · exact Or.inl sInf_singleton
    · exact Or.inr (Or.inl sInf_singleton)
    · rw [sInf_pair, inf_eq_left.mpr inf_le_left]; exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨{FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1}, by simp, sInf_singleton⟩
    · exact ⟨{FreeDistribLattice.gen 0}, by simp, sInf_singleton⟩
    · exact ⟨∅, Set.empty_subset _, sInf_empty⟩

/-- No $1$-chain on `bichromaticComplex` attains grade `x ⊔ y` or `⊥`. -/
theorem fuzzyChains_bichromaticSubcomplex_one_ne_sup
    (c : ChainModule bichromaticComplex ℤ 1) :
    fuzzyChains bichromaticSubcomplex ℤ 1 c ≠
      FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 ∧
    fuzzyChains bichromaticSubcomplex ℤ 1 c ≠ ⊥ := by
  refine ⟨fun hsup ↦ ?_, fuzzyChains_bichromaticSubcomplex_ne_bot 1 c⟩
  have hmem : fuzzyChains bichromaticSubcomplex ℤ 1 c ∈
      fuzzyValueSet (fuzzyChains bichromaticSubcomplex ℤ 1).toLFuzzySet := ⟨c, rfl⟩
  rw [fuzzyValueSet_bichromaticChains_one, hsup] at hmem
  rcases hmem with h1 | h2 | h3
  · exact six_elements_ne.2.1.2.2.1 h1.symm
  · exact six_elements_ne.2.2.1.2.1 h2.symm
  · exact six_elements_ne.2.2.2.2 h3

/-- At threshold `x ⊓ y`, the $1$-simplex threshold index set `I(x ⊓ y)` is empty. -/
@[simp] theorem thresholdIndexSet_bichromaticSubcomplex_one_inf :
    thresholdIndexSet bichromaticSubcomplex 1
      (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1) = ∅ := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_one).symm.surjective k
  simp only [finCongr_symm_apply, Set.mem_empty_iff_false, iff_false, mem_thresholdIndexSet_iff,
    simplexEnum_bichromaticComplex_one, bichromaticSubcomplex_simplex1_grades, Classical.not_not]
  split_ifs
  · exact le_rfl
  · exact inf_le_left

/-- At threshold `x = FreeDistribLattice.gen 0`, `I(x)` consists of indices `2` and `4` in
`Fin 5` (`σ^1_3 = [v_1, v_2]` and `σ^1_5 = [v_2, v_3]`). -/
theorem thresholdIndexSet_bichromaticSubcomplex_one_gen_zero :
    thresholdIndexSet bichromaticSubcomplex 1 (FreeDistribLattice.gen 0) =
      {Fin.cast simplexCard_bichromaticComplex_one.symm 2,
       Fin.cast simplexCard_bichromaticComplex_one.symm 4} := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_one).symm.surjective k
  simp only [finCongr_symm_apply, mem_thresholdIndexSet_iff, simplexEnum_bichromaticComplex_one,
    bichromaticSubcomplex_simplex1_grades, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.cast_inj]
  fin_cases i <;> simp [not_gen_zero_le_inf]

/-- At threshold `⊤`, the $1$-simplex threshold index set `I(⊤)` is `Set.univ`. -/
@[simp] theorem thresholdIndexSet_bichromaticSubcomplex_one_top :
    thresholdIndexSet bichromaticSubcomplex 1 ⊤ = Set.univ := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_one).symm.surjective k
  simp only [finCongr_symm_apply, Set.mem_univ, iff_true, mem_thresholdIndexSet_iff,
    simplexEnum_bichromaticComplex_one, bichromaticSubcomplex_simplex1_grades]
  split_ifs
  · exact fun h ↦ not_top_le_gen (0 : Fin 2) (h.trans inf_le_left)
  · exact not_top_le_gen (0 : Fin 2)

/-- The constraint system `S(f^1_1, I(x ⊓ y))` is trivially solvable (empty row set). -/
theorem constraintSolvable_f1_1_inf :
    ConstraintSolvable bichromaticSimplicialReduction f1_1.1
      (thresholdIndexSet bichromaticSubcomplex 1
        (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1)) := by
  rw [thresholdIndexSet_bichromaticSubcomplex_one_inf]
  exact constraintSolvable_empty bichromaticSimplicialReduction f1_1.1

/-- Exact solution characterization of `S(f^1_1, I(x))`: `(υ, τ)` solves `S(f^1_1, I(x))` if and
only if `υ = 0` (unique solution `υ = 0`). -/
theorem isConstraintSolution_f1_1_gen_zero_iff
    (υ : Fin (bichromaticSimplicialReduction.nU 1) → ℤ)
    (τ : Fin (bichromaticSimplicialReduction.nT 1) → ℤ) :
    IsConstraintSolution bichromaticSimplicialReduction f1_1.1
      (thresholdIndexSet bichromaticSubcomplex 1 (FreeDistribLattice.gen 0)) υ τ ↔ υ = 0 := by
  have hτ0 : τ = 0 := funext fun j ↦ (Fin.cast bichromaticSimplicialReduction_nT_one j).elim0
  rw [isConstraintSolution_iff_forall, thresholdIndexSet_bichromaticSubcomplex_one_gen_zero, hτ0]
  simp only [Matrix.mulVec_zero, add_zero, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  have hrow : ∀ i : Fin 5,
      (bichromaticSimplicialReduction.UBlock 1 *ᵥ υ)
        (Fin.cast simplexCard_bichromaticComplex_one.symm i) =
      bichromaticU1 i 0 * υ (Fin.cast bichromaticSimplicialReduction_nU_one.symm 0) := by
    intro i
    rw [mulVec_reindex_eval simplexCard_bichromaticComplex_one bichromaticSimplicialReduction_nU_one
      _ _ bichromaticSimplicialReduction_UBlock_one]
    simp [Matrix.mulVec, dotProduct]
  rw [hrow 2, hrow 4, chainCoordEquiv_bichromaticComplex_one f1_1.1 2,
    chainCoordEquiv_bichromaticComplex_one f1_1.1 4, bichromaticChainEquiv_f1_1]
  have hu2 : bichromaticU1 2 0 = 1 := rfl
  have hu4 : bichromaticU1 4 0 = 1 := rfl
  have hf2 : (![1, -1, 0, 1, 0] : Fin 5 → ℤ) 2 = 0 := rfl
  have hf4 : (![1, -1, 0, 1, 0] : Fin 5 → ℤ) 4 = 0 := rfl
  rw [hu2, hu4, one_mul, hf2, hf4, neg_zero]
  constructor
  · rintro ⟨h0, _⟩
    ext j
    obtain ⟨k, rfl⟩ := (finCongr bichromaticSimplicialReduction_nU_one).symm.surjective j
    fin_cases k; exact h0
  · intro hυ; rw [hυ]; exact ⟨rfl, rfl⟩

/-- The constraint system `S(f^1_1, I(x))` is solvable (uniquely solved by `υ = 0`). -/
theorem constraintSolvable_f1_1_gen_zero :
    ConstraintSolvable bichromaticSimplicialReduction f1_1.1
      (thresholdIndexSet bichromaticSubcomplex 1 (FreeDistribLattice.gen 0)) :=
  ⟨0, 0, (isConstraintSolution_f1_1_gen_zero_iff 0 0).mpr rfl⟩

/-- The complete constraint system `S(f^1_1, I(⊤))` is unsolvable (`0 ≠ -1` in row `0`). -/
theorem not_constraintSolvable_f1_1_top :
    ¬ ConstraintSolvable bichromaticSimplicialReduction f1_1.1
      (thresholdIndexSet bichromaticSubcomplex 1 ⊤) := by
  rintro ⟨υ, τ, hsol⟩
  have hτ0 : τ = 0 := funext fun j ↦ (Fin.cast bichromaticSimplicialReduction_nT_one j).elim0
  rw [isConstraintSolution_iff_forall, thresholdIndexSet_bichromaticSubcomplex_one_top, hτ0] at hsol
  have h0 := hsol (Fin.cast simplexCard_bichromaticComplex_one.symm 0) (Set.mem_univ _)
  simp only [Matrix.mulVec_zero, add_zero] at h0
  rw [mulVec_reindex_eval simplexCard_bichromaticComplex_one bichromaticSimplicialReduction_nU_one
      _ _ bichromaticSimplicialReduction_UBlock_one,
    chainCoordEquiv_bichromaticComplex_one f1_1.1 0, bichromaticChainEquiv_f1_1] at h0
  have hlhs : (bichromaticU1 *ᵥ (υ ∘ (finCongr bichromaticSimplicialReduction_nU_one).symm)) 0 =
      0 := bichromaticU1_mulVec_zero_row _
  have hrhs : -((![1, -1, 0, 1, 0] : Fin 5 → ℤ) 0) = -1 := rfl
  rw [hlhs, hrhs] at h0; omega

/-- The generating $1$-homology class `[f^1_1]` has $L$-fuzzy membership value `x = gen 0`
(represented by the red loop `[v_0, v_1] - [v_0, v_3] + [v_1, v_3]`). -/
@[simp] theorem bichromaticFuzzyHomology_one_class_f1_1 :
    bichromaticFuzzyHomology 1 class_f1_1 = FreeDistribLattice.gen 0 := by
  rw [bichromaticFuzzyHomology_def,
    fuzzyHomologyOnH_eq_sSup_solvableSubmodule bichromaticSimplicialReduction,
    fuzzyValueSet_bichromaticChains_one]
  let x := FreeDistribLattice.gen (0 : Fin 2)
  let y := FreeDistribLattice.gen (1 : Fin 2)
  have hset : {ℓ ∈ ({x ⊓ y, x, ⊤} : Set (FreeDistribLattice (Fin 2))) |
      class_f1_1 ∈ solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 1 ℓ} =
      {x ⊓ y, x} := by
    ext ℓ
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, class_f1_1_def,
      homologyMk_mem_solvableSubmodule_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hsol⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (not_constraintSolvable_f1_1_top hsol).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, constraintSolvable_f1_1_inf⟩
      · exact ⟨Or.inr (Or.inl rfl), constraintSolvable_f1_1_gen_zero⟩
  rw [hset, sSup_pair, sup_eq_right.mpr inf_le_left]

/-- Closed-form formula for `bichromaticFuzzyHomology 1` on every $1$-homology class
`k • class_f1_1`: `⊤` when `k = 0` and `FreeDistribLattice.gen 0` when `k ≠ 0`. -/
theorem bichromaticFuzzyHomology_one_smul_class_f1_1 (k : ℤ) :
    bichromaticFuzzyHomology 1 (k • class_f1_1) =
      if k = 0 then ⊤ else FreeDistribLattice.gen 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
    refine le_antisymm ?_ ?_
    · rw [bichromaticFuzzyHomology_def,
        fuzzyHomologyOnH_eq_sSup_solvableSubmodule bichromaticSimplicialReduction,
        fuzzyValueSet_bichromaticChains_one]
      refine sSup_le ?_
      rintro ℓ ⟨rfl | rfl | rfl, hmem⟩
      · exact inf_le_left
      · exact le_rfl
      · exfalso
        have htop : bichromaticFuzzyHomology 1 (k • class_f1_1) = ⊤ := by
          rw [eq_top_iff]
          exact solvableSubmodule_le_cutSubmodule bichromaticSimplicialReduction
            bichromaticSubcomplex 1 bichromaticSubcomplex_supportComplex
            (FreeDistribLattice.infPrime_bot (Fin 2)) ⊤ hmem
        exact hk (smul_class_f1_1_eq_zero_iff.mp
          ((bichromaticFuzzyHomology_eq_top_iff 1 _).mp htop))
    · rw [← bichromaticFuzzyHomology_one_class_f1_1]
      exact (bichromaticFuzzyHomology 1).map_smul_ge k class_f1_1

end DimensionOneFuzzyHomology

/-! ### Dimension-$0$ Solvable Submodules $H_0(\ell)$, Cuts $\eta_0^{\ge \ell}$, and $\eta_0$ -/

section DimensionZeroFuzzyHomology

private lemma bichromaticSubcomplex_simplex0_grades (i : Fin 5) :
    bichromaticSubcomplex (Simplex.toFace (bichromaticSimplex0Equiv i)) =
      if i = 2 ∨ i = 4 then FreeDistribLattice.gen 1 else FreeDistribLattice.gen 0 := by
  fin_cases i
  · exact bichromaticSubcomplex_singleton_zero
  · exact bichromaticSubcomplex_singleton_one
  · exact bichromaticSubcomplex_singleton_two
  · exact bichromaticSubcomplex_singleton_three
  · exact bichromaticSubcomplex_singleton_four

/-- Exact non-bottom value set of $0$-simplices:
`L(δ_0) \ {⊥} = {x, y}` in `FreeDistribLattice (Fin 2)`. -/
theorem fuzzyValueSet_bichromaticSimplices_zero_diff_bot :
    fuzzyValueSet (fuzzySimplices bichromaticSubcomplex ℤ 0) \ {⊥} =
      {FreeDistribLattice.gen 0, FreeDistribLattice.gen 1} := by
  rw [fuzzyValueSet_fuzzySimplices_diff_bot bichromaticSubcomplex ℤ 0
    bichromaticSubcomplex_supportComplex]
  ext ℓ; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨i, rfl⟩ := bichromaticSimplex0Equiv.surjective s
    rw [bichromaticSubcomplex_simplex0_grades]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  · rintro (rfl | rfl)
    · exact ⟨bichromaticSimplex0Equiv 0, bichromaticSubcomplex_singleton_zero⟩
    · exact ⟨bichromaticSimplex0Equiv 2, bichromaticSubcomplex_singleton_two⟩

/-- Exact value set of $0$-chains:
`L(κ_0) = {x ⊓ y, x, y, ⊤}` in `FreeDistribLattice (Fin 2)`. -/
theorem fuzzyValueSet_bichromaticChains_zero :
    fuzzyValueSet (fuzzyChains bichromaticSubcomplex ℤ 0).toLFuzzySet =
      {FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1,
       FreeDistribLattice.gen 0, FreeDistribLattice.gen 1, ⊤} := by
  rw [fuzzyValueSet_fuzzyChains_eq bichromaticSubcomplex ℤ 0 bichromaticSubcomplex_supportComplex,
    fuzzyValueSet_bichromaticSimplices_zero_diff_bot]
  ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases set_subset_pair_cases hS with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr sInf_empty))
    · exact Or.inr (Or.inl sInf_singleton)
    · exact Or.inr (Or.inr (Or.inl sInf_singleton))
    · rw [sInf_pair]; exact Or.inl rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨{FreeDistribLattice.gen 0, FreeDistribLattice.gen 1}, Set.Subset.rfl, sInf_pair⟩
    · exact ⟨{FreeDistribLattice.gen 0}, by simp, sInf_singleton⟩
    · exact ⟨{FreeDistribLattice.gen 1}, by simp, sInf_singleton⟩
    · exact ⟨∅, Set.empty_subset _, sInf_empty⟩

/-- At threshold `⊥`, the $0$-simplex threshold index set `I(⊥)` is empty. -/
theorem thresholdIndexSet_bichromaticSubcomplex_zero_bot :
    thresholdIndexSet bichromaticSubcomplex 0 ⊥ = ∅ :=
  thresholdIndexSet_bot bichromaticSubcomplex 0

/-- At threshold `x ⊓ y`, the $0$-simplex threshold index set `I(x ⊓ y)` is empty. -/
@[simp] theorem thresholdIndexSet_bichromaticSubcomplex_zero_inf :
    thresholdIndexSet bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1) = ∅ := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, Set.mem_empty_iff_false, iff_false, mem_thresholdIndexSet_iff,
    simplexEnum_bichromaticComplex_zero, bichromaticSubcomplex_simplex0_grades, Classical.not_not]
  split_ifs
  · exact inf_le_right
  · exact inf_le_left

/-- At threshold `x = gen 0`, the $0$-simplex threshold index set `I(x)` consists of indices `2`
and `4` (`σ^0_3 = [v_2]` and `σ^0_5 = [v_4]`). -/
theorem thresholdIndexSet_bichromaticSubcomplex_zero_gen_zero :
    thresholdIndexSet bichromaticSubcomplex 0 (FreeDistribLattice.gen 0) =
      {Fin.cast simplexCard_bichromaticComplex_zero.symm 2,
       Fin.cast simplexCard_bichromaticComplex_zero.symm 4} := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, mem_thresholdIndexSet_iff, simplexEnum_bichromaticComplex_zero,
    bichromaticSubcomplex_simplex0_grades, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.cast_inj]
  fin_cases i <;> simp

/-- At threshold `y = gen 1`, the $0$-simplex threshold index set `I(y)` consists of indices `0`,
`1`, and `3` (`σ^0_1 = [v_0]`, `σ^0_2 = [v_1]`, and `σ^0_4 = [v_3]`). -/
theorem thresholdIndexSet_bichromaticSubcomplex_zero_gen_one :
    thresholdIndexSet bichromaticSubcomplex 0 (FreeDistribLattice.gen 1) =
      {Fin.cast simplexCard_bichromaticComplex_zero.symm 0,
       Fin.cast simplexCard_bichromaticComplex_zero.symm 1,
       Fin.cast simplexCard_bichromaticComplex_zero.symm 3} := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, mem_thresholdIndexSet_iff, simplexEnum_bichromaticComplex_zero,
    bichromaticSubcomplex_simplex0_grades, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.cast_inj]
  fin_cases i <;> simp

/-- At threshold `x ⊔ y`, the $0$-simplex threshold index set `I(x ⊔ y)` is `Set.univ`. -/
@[simp] theorem thresholdIndexSet_bichromaticSubcomplex_zero_sup :
    thresholdIndexSet bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) = Set.univ := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, Set.mem_univ, iff_true, mem_thresholdIndexSet_iff,
    simplexEnum_bichromaticComplex_zero, bichromaticSubcomplex_simplex0_grades]
  split_ifs
  · exact not_sup_le_gen_one
  · exact not_sup_le_gen_zero

/-- At threshold `⊤`, the $0$-simplex threshold index set `I(⊤)` is `Set.univ`. -/
@[simp] theorem thresholdIndexSet_bichromaticSubcomplex_zero_top :
    thresholdIndexSet bichromaticSubcomplex 0 ⊤ = Set.univ := by
  ext k
  obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
  simp only [finCongr_symm_apply, Set.mem_univ, iff_true, mem_thresholdIndexSet_iff,
    simplexEnum_bichromaticComplex_zero, bichromaticSubcomplex_simplex0_grades]
  split_ifs
  · exact not_top_le_gen (1 : Fin 2)
  · exact not_top_le_gen (0 : Fin 2)

private lemma GMatrix_zero_row_eval (υ : Fin 3 → ℤ) (φ₁ φ₂ : ℤ) (i : Fin 5) :
    (bichromaticSimplicialReduction.UBlock 0 *ᵥ
        (υ ∘ finCongr bichromaticSimplicialReduction_nU_zero) +
      bichromaticSimplicialReduction.TBlock 0 *ᵥ 0 +
      bichromaticSimplicialReduction.FBlock 0 *ᵥ
        (![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero))
      (Fin.cast simplexCard_bichromaticComplex_zero.symm i) =
    ![υ 0, υ 1, υ 2, -υ 0 - υ 1 - υ 2 + φ₁, φ₂] i := by
  rw [Matrix.mulVec_zero, add_zero, Pi.add_apply,
    mulVec_reindex_eval simplexCard_bichromaticComplex_zero bichromaticSimplicialReduction_nU_zero
      _ _ bichromaticSimplicialReduction_UBlock_zero,
    mulVec_reindex_eval simplexCard_bichromaticComplex_zero bichromaticSimplicialReduction_nF_zero
      _ _ bichromaticSimplicialReduction_FBlock_zero]
  have hυ : (υ ∘ finCongr bichromaticSimplicialReduction_nU_zero) ∘
      (finCongr bichromaticSimplicialReduction_nU_zero).symm = υ := by ext j; simp
  have hφ : (![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero) ∘
      (finCongr bichromaticSimplicialReduction_nF_zero).symm = ![φ₁, φ₂] := by ext j; simp
  rw [hυ, hφ]
  exact bichromaticU0_mulVec_add_bichromaticF0_mulVec υ φ₁ φ₂ i

private lemma mem_solvableSubmodule_zero_iff_exists_upsilon
    (ℓ : FreeDistribLattice (Fin 2)) (φ₁ φ₂ : ℤ) :
    φ₁ • class_f0_1 + φ₂ • class_f0_2 ∈
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ ↔
      ∃ υ : Fin 3 → ℤ, ∀ i : Fin 5,
        Fin.cast simplexCard_bichromaticComplex_zero.symm i ∈
          thresholdIndexSet bichromaticSubcomplex 0 ℓ →
        (![υ 0, υ 1, υ 2, -υ 0 - υ 1 - υ 2 + φ₁, φ₂] : Fin 5 → ℤ) i = 0 := by
  let e := simplicialHomologyEquiv bichromaticSimplicialReduction 0
  have he_apply : e (φ₁ • class_f0_1 + φ₂ • class_f0_2) =
      (fun i ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero i).elim0,
       ![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero) :=
    simplicialHomologyEquiv_bichromatic_zero_apply φ₁ φ₂
  have hmem_map : φ₁ • class_f0_1 + φ₂ • class_f0_2 ∈
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ ↔
      e (φ₁ • class_f0_1 + φ₂ • class_f0_2) ∈
        (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ).map
          e.toLinearMap :=
    ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hq, hqe⟩ ↦ e.injective hqe ▸ hq⟩
  rw [hmem_map, he_apply, mem_map_solvableSubmodule_simplicialHomologyEquiv_iff]
  constructor
  · rintro ⟨υ₀, τ₀, φ₀, hker, heq⟩
    have hτ₀ : τ₀ = 0 := funext fun j ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero j).elim0
    have hφ₀ : φ₀ = ![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero :=
      (Prod.mk.inj heq).2.symm
    rw [hτ₀, hφ₀, GSubmatrix_mulVec_sumElim, funext_iff, Subtype.forall] at hker
    refine ⟨υ₀ ∘ (finCongr bichromaticSimplicialReduction_nU_zero).symm, fun i hi ↦ ?_⟩
    have hcomp : (υ₀ ∘ (finCongr bichromaticSimplicialReduction_nU_zero).symm) ∘
        finCongr bichromaticSimplicialReduction_nU_zero = υ₀ := by ext j; simp
    have hval := GMatrix_zero_row_eval
      (υ₀ ∘ (finCongr bichromaticSimplicialReduction_nU_zero).symm) φ₁ φ₂ i
    rw [hcomp] at hval
    exact hval.symm.trans (hker _ hi)
  · rintro ⟨υ, hrows⟩
    refine ⟨υ ∘ finCongr bichromaticSimplicialReduction_nU_zero, 0,
      ![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero, ?_, ?_⟩
    · rw [GSubmatrix_mulVec_sumElim, funext_iff, Subtype.forall]
      intro k hk
      obtain ⟨i, rfl⟩ := (finCongr simplexCard_bichromaticComplex_zero).symm.surjective k
      change (bichromaticSimplicialReduction.UBlock 0 *ᵥ
          (υ ∘ finCongr bichromaticSimplicialReduction_nU_zero) +
        bichromaticSimplicialReduction.TBlock 0 *ᵥ 0 +
        bichromaticSimplicialReduction.FBlock 0 *ᵥ
          (![φ₁, φ₂] ∘ finCongr bichromaticSimplicialReduction_nF_zero))
        (Fin.cast simplexCard_bichromaticComplex_zero.symm i) = 0
      rw [GMatrix_zero_row_eval]
      exact hrows i hk
    · refine Prod.ext
        (funext fun j ↦ (Fin.cast bichromaticSimplicialReduction_nT_zero j).elim0) rfl

private lemma mem_span_class_f0_1_iff (φ₁ φ₂ : ℤ) :
    φ₁ • class_f0_1 + φ₂ • class_f0_2 ∈ Submodule.span ℤ ({class_f0_1} : Set _) ↔ φ₂ = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, hk⟩
    have hinj := bichromaticFreeHomology0Equiv.injective
      (show bichromaticFreeHomology0Equiv (k, 0) = bichromaticFreeHomology0Equiv (φ₁, φ₂) by
        simpa using hk)
    exact (Prod.mk.inj hinj).2.symm
  · rintro rfl; exact ⟨φ₁, by simp⟩

/-- Crisp homology span identity `Submodule.span ℤ {class_f0_1, class_f0_2} = ⊤` in degree `0`. -/
theorem span_class_f0_1_class_f0_2 :
    Submodule.span ℤ
      ({class_f0_1, class_f0_2} : Set (HomologyModule bichromaticComplex ℤ 0)) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := bichromaticFreeHomology0Equiv.surjective q
  rw [bichromaticFreeHomology0Equiv_apply]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ φ₁ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ φ₂ (Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton class_f0_2))))

/-- Solvable submodule `H_0(⊥) = ⊤` on `bichromaticComplex`. -/
theorem solvableSubmodule_bichromatic_zero_bot :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ⊥ = ⊤ :=
  solvableSubmodule_bot bichromaticSimplicialReduction bichromaticSubcomplex 0

/-- Solvable submodule `H_0(x ⊓ y) = ⊤` on `bichromaticComplex` (empty `G_{0, I(x ⊓ y)}` system). -/
@[simp] theorem solvableSubmodule_bichromatic_zero_inf :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := bichromaticFreeHomology0Equiv.surjective q
  rw [bichromaticFreeHomology0Equiv_apply, mem_solvableSubmodule_zero_iff_exists_upsilon,
    thresholdIndexSet_bichromaticSubcomplex_zero_inf]
  exact ⟨0, fun _ hi ↦ False.elim hi⟩

/-- Solvable submodule `H_0(x) = Submodule.span ℤ {class_f0_1}` computed via `ker G_{0, I(x)}`. -/
theorem solvableSubmodule_bichromatic_zero_gen_zero :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0) = Submodule.span ℤ {class_f0_1} := by
  ext q
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := bichromaticFreeHomology0Equiv.surjective q
  rw [bichromaticFreeHomology0Equiv_apply, mem_solvableSubmodule_zero_iff_exists_upsilon,
    thresholdIndexSet_bichromaticSubcomplex_zero_gen_zero, mem_span_class_f0_1_iff]
  constructor
  · rintro ⟨υ, hrows⟩; exact hrows 4 (Or.inr rfl)
  · rintro rfl
    refine ⟨0, fun i hi ↦ ?_⟩
    rcases hi with h2 | h4
    · have : i = 2 := by simpa using h2
      subst this; rfl
    · have : i = 4 := by simpa using h4
      subst this; rfl

/-- Solvable submodule `H_0(y) = ⊤` (`Submodule.span ℤ {class_f0_1, class_f0_2}`) computed via
`ker G_{0, I(y)}` with witness `υ = ![0, 0, φ₁]`. -/
theorem solvableSubmodule_bichromatic_zero_gen_one :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 1) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := bichromaticFreeHomology0Equiv.surjective q
  rw [bichromaticFreeHomology0Equiv_apply, mem_solvableSubmodule_zero_iff_exists_upsilon,
    thresholdIndexSet_bichromaticSubcomplex_zero_gen_one]
  refine ⟨![0, 0, φ₁], fun i hi ↦ ?_⟩
  rcases hi with h0 | h1 | h3
  · have : i = 0 := by simpa using h0
    subst this; rfl
  · have : i = 1 := by simpa using h1
    subst this; rfl
  · have : i = 3 := by simpa using h3
    subst this; change -(0 : ℤ) - 0 - φ₁ + φ₁ = 0; omega

/-- Solvable submodule `H_0(x ⊔ y) = ⊥` computed via `ker G_{0, I(x ⊔ y)} = {0}`. -/
@[simp] theorem solvableSubmodule_bichromatic_zero_sup :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := bichromaticFreeHomology0Equiv.surjective q
  rw [bichromaticFreeHomology0Equiv_apply, mem_solvableSubmodule_zero_iff_exists_upsilon,
    thresholdIndexSet_bichromaticSubcomplex_zero_sup] at hq
  obtain ⟨υ, hrows⟩ := hq
  have h0 : υ 0 = 0 := hrows 0 (Set.mem_univ _)
  have h1 : υ 1 = 0 := hrows 1 (Set.mem_univ _)
  have h2 : υ 2 = 0 := hrows 2 (Set.mem_univ _)
  have h3 : -υ 0 - υ 1 - υ 2 + φ₁ = 0 := hrows 3 (Set.mem_univ _)
  have h4 : φ₂ = 0 := hrows 4 (Set.mem_univ _)
  have hφ1 : φ₁ = 0 := by omega
  simp [hφ1, h4]

/-- Solvable submodule `H_0(⊤) = ⊥` computed via `ker G_{0, I(⊤)} = {0}`. -/
@[simp] theorem solvableSubmodule_bichromatic_zero_top :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ⊤ = ⊥ := by
  refine le_bot_iff.mp ((solvableSubmodule_anti bichromaticSimplicialReduction
    bichromaticSubcomplex 0
    (le_top : FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 ≤ ⊤)).trans
    solvableSubmodule_bichromatic_zero_sup.le)

/-- Complete table of `H_0(ℓ)` across all six elements of `FreeDistribLattice (Fin 2)`. -/
theorem solvableSubmodule_bichromatic_zero_eq (ℓ : FreeDistribLattice (Fin 2)) :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ =
      if ℓ = ⊤ ∨ ℓ = FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 then ⊥
      else if ℓ = FreeDistribLattice.gen 0 then Submodule.span ℤ {class_f0_1}
      else ⊤ := by
  obtain ⟨hb, hi, hx, hy, _⟩ := six_elements_ne
  rcases FreeDistribLattice.eq_six_elements_fin2 ℓ with rfl | rfl | rfl | rfl | rfl | rfl
  · split_ifs with h1 h2
    · rcases h1 with h | h
      · exact (hb.2.2.2.2 h).elim
      · exact (hb.2.2.2.1 h).elim
    · exact (hb.2.1 h2).elim
    · exact solvableSubmodule_bichromatic_zero_bot
  · split_ifs with h1 h2
    · rcases h1 with h | h
      · exact (hi.2.2.2 h).elim
      · exact (hi.2.2.1 h).elim
    · exact (hi.1 h2).elim
    · exact solvableSubmodule_bichromatic_zero_inf
  · split_ifs with h1 h2
    · rcases h1 with h | h
      · exact (hx.2.2 h).elim
      · exact (hx.2.1 h).elim
    · exact solvableSubmodule_bichromatic_zero_gen_zero
    · exact (h2 rfl).elim
  · split_ifs with h1 h2
    · rcases h1 with h | h
      · exact (hy.2 h).elim
      · exact (hy.1 h).elim
    · exact (hx.1 h2.symm).elim
    · exact solvableSubmodule_bichromatic_zero_gen_one
  · simp
  · simp

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule (gen 0)` equals
`Submodule.span ℤ {class_f0_1}`. -/
@[simp] theorem cutSubmodule_bichromaticFuzzyHomology_zero_gen_zero :
    (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 0) =
      Submodule.span ℤ {class_f0_1} := by
  refine le_antisymm ?_ ?_
  · intro q hq
    change q ∈ (fuzzyHomologyOnH bichromaticSubcomplex ℤ 0 bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2))).toLFuzzySet.weakCut
      (FreeDistribLattice.gen 0) at hq
    rw [weakCut_fuzzyHomologyOnH_eq_biUnion_biInter bichromaticSimplicialReduction,
      fuzzyValueSet_bichromaticChains_zero] at hq
    simp only [Set.mem_iUnion, Set.mem_iInter, SetLike.mem_coe, exists_prop] at hq
    obtain ⟨S, ⟨hS_sub, hle⟩, hqS⟩ := hq
    have ha0 : OrderDual.toDual ({0} : Finset (Fin 2)) ∈ sSup S :=
      SetLike.mem_coe.mp (FreeDistribLattice.le_iff_subset.mp hle
        (SetLike.mem_coe.mpr (by simp : OrderDual.toDual ({0} : Finset (Fin 2)) ∈
          FreeDistribLattice.gen (0 : Fin 2))))
    rw [FreeDistribLattice.mem_sSup_iff] at ha0
    obtain ⟨s, hsS, has⟩ := ha0
    rcases hS_sub hsS with rfl | rfl | rfl | rfl
    · rw [FreeDistribLattice.mem_inf_iff, FreeDistribLattice.mem_gen_iff,
        FreeDistribLattice.mem_gen_iff] at has
      simp at has
    · rw [← solvableSubmodule_bichromatic_zero_gen_zero]; exact hqS _ hsS
    · rw [FreeDistribLattice.mem_gen_iff] at has; simp at has
    · have hbot : q ∈ (⊥ : Submodule ℤ _) :=
        solvableSubmodule_bichromatic_zero_top ▸ hqS _ hsS
      rw [Submodule.mem_bot] at hbot; rw [hbot]; exact Submodule.zero_mem _
  · rw [← solvableSubmodule_bichromatic_zero_gen_zero, bichromaticFuzzyHomology_def]
    exact solvableSubmodule_le_cutSubmodule bichromaticSimplicialReduction
      bichromaticSubcomplex 0 bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2)) (FreeDistribLattice.gen 0)

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule (gen 1)` equals `⊤`. -/
@[simp] theorem cutSubmodule_bichromaticFuzzyHomology_zero_gen_one :
    (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 1) = ⊤ := by
  rw [eq_top_iff, ← solvableSubmodule_bichromatic_zero_gen_one, bichromaticFuzzyHomology_def]
  exact solvableSubmodule_le_cutSubmodule bichromaticSimplicialReduction
    bichromaticSubcomplex 0 bichromaticSubcomplex_supportComplex
    (FreeDistribLattice.infPrime_bot (Fin 2)) (FreeDistribLattice.gen 1)

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule (gen 0 ⊓ gen 1)` equals `⊤`. -/
@[simp] theorem cutSubmodule_bichromaticFuzzyHomology_zero_inf :
    (bichromaticFuzzyHomology 0).cutSubmodule
      (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1) = ⊤ := by
  rw [eq_top_iff, ← solvableSubmodule_bichromatic_zero_inf, bichromaticFuzzyHomology_def]
  exact solvableSubmodule_le_cutSubmodule bichromaticSimplicialReduction
    bichromaticSubcomplex 0 bichromaticSubcomplex_supportComplex
    (FreeDistribLattice.infPrime_bot (Fin 2)) _

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule ⊥` equals `⊤`. -/
theorem cutSubmodule_bichromaticFuzzyHomology_zero_bot :
    (bichromaticFuzzyHomology 0).cutSubmodule ⊥ = ⊤ := by
  ext q; simp

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule (gen 0 ⊔ gen 1)` equals
`Submodule.span ℤ {class_f0_1}`. -/
@[simp] theorem cutSubmodule_bichromaticFuzzyHomology_zero_sup :
    (bichromaticFuzzyHomology 0).cutSubmodule
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) =
      Submodule.span ℤ {class_f0_1} := by
  ext q
  simp only [LFuzzySubmodule.mem_cutSubmodule_iff, sup_le_iff]
  change q ∈ (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 0) ∧
      q ∈ (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 1) ↔ _
  rw [cutSubmodule_bichromaticFuzzyHomology_zero_gen_zero,
    cutSubmodule_bichromaticFuzzyHomology_zero_gen_one]
  simp

/-- Cut submodule `(bichromaticFuzzyHomology 0).cutSubmodule ⊤` equals `⊥`. -/
@[simp] theorem cutSubmodule_bichromaticFuzzyHomology_zero_top :
    (bichromaticFuzzyHomology 0).cutSubmodule ⊤ = ⊥ := by
  ext q
  rw [LFuzzySubmodule.mem_cutSubmodule_iff, top_le_iff, bichromaticFuzzyHomology_eq_top_iff,
    Submodule.mem_bot]

/-- Complete classification of level-cut submodules `(bichromaticFuzzyHomology 0).cutSubmodule ℓ`
across all six elements `ℓ ∈ FreeDistribLattice (Fin 2)`. -/
theorem cutSubmodule_bichromaticFuzzyHomology_zero_eq (ℓ : FreeDistribLattice (Fin 2)) :
    (bichromaticFuzzyHomology 0).cutSubmodule ℓ =
      if ℓ = ⊤ then ⊥
      else if ℓ = FreeDistribLattice.gen 0 ∨
          ℓ = FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 then
        Submodule.span ℤ {class_f0_1}
      else ⊤ := by
  obtain ⟨hb, hi, hx, hy, hs⟩ := six_elements_ne
  rcases FreeDistribLattice.eq_six_elements_fin2 ℓ with rfl | rfl | rfl | rfl | rfl | rfl
  · split_ifs with h1 h2
    · exact (hb.2.2.2.2 h1).elim
    · rcases h2 with h | h
      · exact (hb.2.1 h).elim
      · exact (hb.2.2.2.1 h).elim
    · exact cutSubmodule_bichromaticFuzzyHomology_zero_bot
  · split_ifs with h1 h2
    · exact (hi.2.2.2 h1).elim
    · rcases h2 with h | h
      · exact (hi.1 h).elim
      · exact (hi.2.2.1 h).elim
    · exact cutSubmodule_bichromaticFuzzyHomology_zero_inf
  · split_ifs with h1 h2
    · exact (hx.2.2 h1).elim
    · exact cutSubmodule_bichromaticFuzzyHomology_zero_gen_zero
    · exact (h2 (Or.inl rfl)).elim
  · split_ifs with h1 h2
    · exact (hy.2 h1).elim
    · rcases h2 with h | h
      · exact (hx.1 h.symm).elim
      · exact (hy.1 h).elim
    · exact cutSubmodule_bichromaticFuzzyHomology_zero_gen_one
  · split_ifs with h1 h2
    · exact (hs h1).elim
    · exact cutSubmodule_bichromaticFuzzyHomology_zero_sup
    · exact (h2 (Or.inr rfl)).elim
  · simp

/-- Set-level weak cuts `(bichromaticFuzzyHomology 0).toLFuzzySet.weakCut ℓ` across all six
elements `ℓ ∈ FreeDistribLattice (Fin 2)`. -/
theorem weakCut_bichromaticFuzzyHomology_zero_eq (ℓ : FreeDistribLattice (Fin 2)) :
    (bichromaticFuzzyHomology 0).toLFuzzySet.weakCut ℓ =
      ((bichromaticFuzzyHomology 0).cutSubmodule ℓ :
        Set (HomologyModule bichromaticComplex ℤ 0)) ∧
    (bichromaticFuzzyHomology 0).toLFuzzySet.weakCut ℓ =
      if ℓ = ⊤ then ({0} : Set (HomologyModule bichromaticComplex ℤ 0))
      else if ℓ = FreeDistribLattice.gen 0 ∨
          ℓ = FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 then
        (Submodule.span ℤ {class_f0_1} : Set (HomologyModule bichromaticComplex ℤ 0))
      else Set.univ := by
  have hcoe : (bichromaticFuzzyHomology 0).toLFuzzySet.weakCut ℓ =
      ((bichromaticFuzzyHomology 0).cutSubmodule ℓ : Set _) := rfl
  refine ⟨hcoe, ?_⟩
  rw [hcoe, cutSubmodule_bichromaticFuzzyHomology_zero_eq]
  split_ifs <;> simp

/-- Explicit three-case closed-form formula for `bichromaticFuzzyHomology 0` on
`HomologyModule bichromaticComplex ℤ 0`: for all `φ₁ φ₂ : ℤ`,
`η_0(φ₁ [f^0_1] + φ₂ [f^0_2])` equals `⊤` if `φ₁ = 0 ∧ φ₂ = 0`, `x ⊔ y` if `φ₂ = 0` and
`φ₁ ≠ 0`, and `y` if `φ₂ ≠ 0`. -/
theorem bichromaticFuzzyHomology_zero_apply (φ₁ φ₂ : ℤ) :
    bichromaticFuzzyHomology 0 (φ₁ • class_f0_1 + φ₂ • class_f0_2) =
      if φ₁ = 0 ∧ φ₂ = 0 then ⊤
      else if φ₂ = 0 then FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1
      else FreeDistribLattice.gen 1 := by
  let q := φ₁ • class_f0_1 + φ₂ • class_f0_2
  let ℓ := bichromaticFuzzyHomology 0 q
  have hy : FreeDistribLattice.gen 1 ≤ ℓ := by
    change q ∈ (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 1)
    rw [cutSubmodule_bichromaticFuzzyHomology_zero_gen_one]; trivial
  have hx_iff : FreeDistribLattice.gen 0 ≤ ℓ ↔ φ₂ = 0 := by
    change q ∈ (bichromaticFuzzyHomology 0).cutSubmodule (FreeDistribLattice.gen 0) ↔ φ₂ = 0
    rw [cutSubmodule_bichromaticFuzzyHomology_zero_gen_zero]
    exact mem_span_class_f0_1_iff φ₁ φ₂
  have htop_iff : ℓ = ⊤ ↔ φ₁ = 0 ∧ φ₂ = 0 := by
    rw [bichromaticFuzzyHomology_eq_top_iff]
    exact smul_class_f0_1_add_smul_class_f0_2_eq_zero_iff
  split_ifs with h00 hφ2
  · exact htop_iff.mpr h00
  · have hsup : FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 ≤ ℓ :=
      sup_le (hx_iff.mpr hφ2) hy
    have hne_top : ℓ ≠ ⊤ := mt htop_iff.mp h00
    rcases eq_or_lt_of_le hsup with heq | hlt
    · exact heq.symm
    · exact (FreeDistribLattice.covBy_sup_top_fin2.2 hlt (lt_top_iff_ne_top.mpr hne_top)).elim
  · have hnx : ¬ (FreeDistribLattice.gen 0 ≤ ℓ) := mt hx_iff.mp hφ2
    rcases FreeDistribLattice.eq_six_elements_fin2 ℓ with h | h | h | h | h | h
    · exfalso; rw [h, le_bot_iff] at hy; exact six_elements_ne.1.2.2.1 hy.symm
    · exfalso; rw [h] at hy
      exact FreeDistribLattice.not_gen_one_le_gen_zero_fin2 (hy.trans inf_le_left)
    · exact (hnx h.symm.le).elim
    · exact h
    · exact (hnx (le_sup_left.trans h.symm.le)).elim
    · exact (hnx (le_top.trans h.symm.le)).elim

/-- `bichromaticFuzzyHomology 0` evaluates on `class_f0_1 = [[v_3]]` to `gen 0 ⊔ gen 1` because
the connected component of `v_3` contains both red and blue vertices. -/
@[simp] theorem bichromaticFuzzyHomology_zero_class_f0_1 :
    bichromaticFuzzyHomology 0 class_f0_1 =
      FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 := by
  have h := bichromaticFuzzyHomology_zero_apply 1 0
  simpa using h

/-- `bichromaticFuzzyHomology 0` evaluates on `class_f0_2 = [[v_4]]` to `gen 1` because the
isolated connected component of `v_4` contains only a blue vertex. -/
@[simp] theorem bichromaticFuzzyHomology_zero_class_f0_2 :
    bichromaticFuzzyHomology 0 class_f0_2 = FreeDistribLattice.gen 1 := by
  have h := bichromaticFuzzyHomology_zero_apply 0 1
  simpa using h

end DimensionZeroFuzzyHomology

/-! ### Strict-Inclusion Counterexamples and End-to-End Pipeline Instantiation -/

section CounterexamplesAndPipeline

private lemma bot_lt_span_class_f0_1 :
    (⊥ : Submodule ℤ (HomologyModule bichromaticComplex ℤ 0)) <
      Submodule.span ℤ {class_f0_1} := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have hmem : class_f0_1 ∈ (⊥ : Submodule ℤ _) :=
    hbot ▸ Submodule.subset_span (Set.mem_singleton class_f0_1)
  rw [Submodule.mem_bot] at hmem
  exact class_f0_1_ne_zero hmem

/-- Strict inclusion `H_0(x ⊔ y) < η_0^{≥ x ⊔ y}` at `ℓ = gen 0 ⊔ gen 1`: `H_0(x ⊔ y) = ⊥` while
`(bichromaticFuzzyHomology 0).cutSubmodule (x ⊔ y) = Submodule.span ℤ {class_f0_1}` contains the
non-zero class `class_f0_1`. -/
theorem solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) <
    (bichromaticFuzzyHomology 0).cutSubmodule
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) := by
  rw [solvableSubmodule_bichromatic_zero_sup, cutSubmodule_bichromaticFuzzyHomology_zero_sup]
  exact bot_lt_span_class_f0_1

/-- Strict join-intersection inclusion `H_0(sSup {x, y}) < ⨅ ℓ ∈ {x, y}, H_0(ℓ)` for
`S = {gen 0, gen 1}`: `H_0(sSup {x, y}) = ⊥` whereas `H_0(x) ⊓ H_0(y) =
Submodule.span ℤ {class_f0_1}`. -/
theorem solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf :
    solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (sSup ({FreeDistribLattice.gen 0, FreeDistribLattice.gen 1} :
        Set (FreeDistribLattice (Fin 2)))) <
    ⨅ ℓ ∈ ({FreeDistribLattice.gen 0, FreeDistribLattice.gen 1} :
        Set (FreeDistribLattice (Fin 2))),
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ := by
  rw [sSup_pair, solvableSubmodule_bichromatic_zero_sup, iInf_pair,
    solvableSubmodule_bichromatic_zero_gen_zero, solvableSubmodule_bichromatic_zero_gen_one,
    inf_top_eq]
  exact bot_lt_span_class_f0_1

/-- Empty-subset counterexample at carrier-set level on `bichromaticComplex`: for `S = ∅`,
`⋂ ℓ ∈ ∅, H_0(ℓ) = Set.univ` is not a subset of `H_0(sInf ∅) = H_0(⊤) = {0}` (witnessed by
`class_f0_1 ≠ 0`). -/
theorem not_biInter_empty_subset_solvableSubmodule_zero_sInf_empty :
    ¬ ((⋂ ℓ ∈ (∅ : Set (FreeDistribLattice (Fin 2))),
          (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ :
            Set (HomologyModule bichromaticComplex ℤ 0))) ⊆
        (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
          (sInf (∅ : Set (FreeDistribLattice (Fin 2)))) :
          Set (HomologyModule bichromaticComplex ℤ 0))) := by
  intro hsub
  have hmem : class_f0_1 ∈ solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex
      0 (sInf (∅ : Set (FreeDistribLattice (Fin 2)))) := hsub (by simp)
  rw [sInf_empty, solvableSubmodule_bichromatic_zero_top, Submodule.mem_bot] at hmem
  exact class_f0_1_ne_zero hmem

/-- Empty-subset counterexample at `Submodule` level on `bichromaticComplex`: for `S = ∅`,
`⨅ ℓ ∈ ∅, H_0(ℓ) = ⊤` is not below `H_0(sInf ∅) = H_0(⊤) = ⊥` (witnessed by `class_f0_1 ≠ 0`). -/
theorem not_iInf_empty_le_solvableSubmodule_zero_sInf_empty :
    ¬ ((⨅ ℓ ∈ (∅ : Set (FreeDistribLattice (Fin 2))),
          solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ) ≤
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
          (sInf (∅ : Set (FreeDistribLattice (Fin 2))))) := by
  intro hle
  have hmem : class_f0_1 ∈ solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex
      0 (sInf (∅ : Set (FreeDistribLattice (Fin 2)))) := hle (by simp)
  rw [sInf_empty, solvableSubmodule_bichromatic_zero_top, Submodule.mem_bot] at hmem
  exact class_f0_1_ne_zero hmem

/-- End-to-end instantiation of the solvable-submodule, constraint-system, level-cut, and
kernel-projection pipeline on `(bichromaticComplex, bichromaticSubcomplex,
bichromaticSimplicialReduction)` over the 6-element non-linearly-ordered completely distributive
lattice `FreeDistribLattice (Fin 2)` and principal ideal domain `ℤ`. -/
theorem bichromatic_end_to_end_pipeline :
    -- 1. Genuine 6-element non-linear CDL, full support, and meet-prime bottom
    Fintype.card (FreeDistribLattice (Fin 2)) = 6 ∧
    ¬ (FreeDistribLattice.gen (0 : Fin 2) ≤ FreeDistribLattice.gen 1) ∧
    ¬ (FreeDistribLattice.gen (1 : Fin 2) ≤ FreeDistribLattice.gen 0) ∧
    bichromaticSubcomplex.supportComplex = bichromaticComplex ∧
    InfPrime (⊥ : FreeDistribLattice (Fin 2)) ∧
    -- 2. Reduction invariance, contravariant functoriality, and strict antitonicity chain
    (∀ (R' : ChainReductionData (simplicialMatrixChainComplex bichromaticComplex ℤ)) (d : ℤ)
        (ℓ : FreeDistribLattice (Fin 2)),
      solvableSubmodule R' bichromaticSubcomplex d ℓ =
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ) ∧
    Antitone (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0) ∧
    (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ⊤ <
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
        (FreeDistribLattice.gen 0) ∧
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
        (FreeDistribLattice.gen 0) <
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
        (FreeDistribLattice.gen 0 ⊓ FreeDistribLattice.gen 1)) ∧
    -- 3. Join/meet laws for H_d(ℓ), strict join inclusion, and empty-set meet counterexample
    (∀ (d : ℤ) (S : Set (FreeDistribLattice (Fin 2))),
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d (sSup S) ≤
        ⨅ ℓ ∈ S, solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ) ∧
    (∀ (d : ℤ) (S : Set (FreeDistribLattice (Fin 2))),
      (⨆ ℓ ∈ S, solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ) ≤
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d (sInf S)) ∧
    (∀ (d : ℤ) {S : Set (FreeDistribLattice (Fin 2))}, S.Nonempty →
      (⨅ ℓ ∈ S, solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ) ≤
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d (sInf S)) ∧
    (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (sSup ({FreeDistribLattice.gen 0, FreeDistribLattice.gen 1} :
        Set (FreeDistribLattice (Fin 2)))) <
      ⨅ ℓ ∈ ({FreeDistribLattice.gen 0, FreeDistribLattice.gen 1} :
          Set (FreeDistribLattice (Fin 2))),
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ) ∧
    ¬ ((⨅ ℓ ∈ (∅ : Set (FreeDistribLattice (Fin 2))),
          solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0 ℓ) ≤
        solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
          (sInf (∅ : Set (FreeDistribLattice (Fin 2))))) ∧
    -- 4. Supremum formula for η_d, cut containment (with strictness), cut reconstruction,
    --    kernel projection via GSubmatrix, and exact values on H_1 and H_0
    (∀ (d : ℤ) (q : HomologyModule bichromaticComplex ℤ d),
      bichromaticFuzzyHomology d q =
        sSup {ℓ ∈ fuzzyValueSet (fuzzyChains bichromaticSubcomplex ℤ d).toLFuzzySet |
          q ∈ solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ}) ∧
    (∀ (d : ℤ) (ℓ : FreeDistribLattice (Fin 2)),
      solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ ≤
        (bichromaticFuzzyHomology d).cutSubmodule ℓ) ∧
    (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex 0
      (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1) <
      (bichromaticFuzzyHomology 0).cutSubmodule
        (FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1)) ∧
    (∀ (d : ℤ) (ℓ : FreeDistribLattice (Fin 2)),
      (bichromaticFuzzyHomology d).toLFuzzySet.weakCut ℓ =
        ⋃ (S : Set (FreeDistribLattice (Fin 2)))
          (_ : S ⊆ fuzzyValueSet (fuzzyChains bichromaticSubcomplex ℤ d).toLFuzzySet ∧
            ℓ ≤ sSup S),
          ⋂ s ∈ S,
            (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d s :
              Set (HomologyModule bichromaticComplex ℤ d))) ∧
    (∀ (d : ℤ) (ℓ : FreeDistribLattice (Fin 2)),
      (solvableSubmodule bichromaticSimplicialReduction bichromaticSubcomplex d ℓ).map
        (simplicialHomologyEquiv bichromaticSimplicialReduction d).toLinearMap =
        (LinearMap.ker
          (GSubmatrix bichromaticSimplicialReduction bichromaticSubcomplex d ℓ).mulVecLin).map
          ((cycleCoordProj bichromaticSimplicialReduction d).comp
            (utfCoordEquiv bichromaticSimplicialReduction d).symm.toLinearMap)) ∧
    bichromaticFuzzyHomology 1 class_f1_1 = FreeDistribLattice.gen 0 ∧
    bichromaticFuzzyHomology 0 class_f0_1 =
      FreeDistribLattice.gen 0 ⊔ FreeDistribLattice.gen 1 ∧
    bichromaticFuzzyHomology 0 class_f0_2 = FreeDistribLattice.gen 1 := by
  refine ⟨FreeDistribLattice.card_fin2,
    FreeDistribLattice.not_gen_zero_le_gen_one_fin2,
    FreeDistribLattice.not_gen_one_le_gen_zero_fin2,
    bichromaticSubcomplex_supportComplex,
    FreeDistribLattice.infPrime_bot (Fin 2),
    fun R' d ℓ ↦ solvableSubmodule_eq R' bichromaticSimplicialReduction bichromaticSubcomplex d ℓ,
    solvableSubmodule_anti bichromaticSimplicialReduction bichromaticSubcomplex 0,
    ⟨?_, ?_⟩,
    fun d S ↦ solvableSubmodule_sSup_le bichromaticSimplicialReduction bichromaticSubcomplex d S,
    fun d S ↦ iSup_solvableSubmodule_le_sInf bichromaticSimplicialReduction
      bichromaticSubcomplex d S,
    fun d _ hS ↦ iInf_solvableSubmodule_le_sInf_of_nonempty bichromaticSimplicialReduction
      bichromaticSubcomplex d hS,
    solvableSubmodule_bichromatic_zero_sSup_pair_lt_biInf,
    not_iInf_empty_le_solvableSubmodule_zero_sInf_empty,
    fun d q ↦ fuzzyHomologyOnH_eq_sSup_solvableSubmodule bichromaticSimplicialReduction
      bichromaticSubcomplex d bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2)) q,
    fun d ℓ ↦ solvableSubmodule_le_cutSubmodule bichromaticSimplicialReduction
      bichromaticSubcomplex d bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2)) ℓ,
    solvableSubmodule_bichromatic_zero_sup_lt_cutSubmodule,
    fun d ℓ ↦ weakCut_fuzzyHomologyOnH_eq_biUnion_biInter bichromaticSimplicialReduction
      bichromaticSubcomplex d bichromaticSubcomplex_supportComplex
      (FreeDistribLattice.infPrime_bot (Fin 2)) ℓ,
    fun d ℓ ↦ map_solvableSubmodule_simplicialHomologyEquiv bichromaticSimplicialReduction
      bichromaticSubcomplex d ℓ,
    bichromaticFuzzyHomology_one_class_f1_1,
    bichromaticFuzzyHomology_zero_class_f0_1,
    bichromaticFuzzyHomology_zero_class_f0_2⟩
  · rw [solvableSubmodule_bichromatic_zero_top, solvableSubmodule_bichromatic_zero_gen_zero]
    exact bot_lt_span_class_f0_1
  · rw [solvableSubmodule_bichromatic_zero_gen_zero, solvableSubmodule_bichromatic_zero_inf,
      lt_top_iff_ne_top]
    intro htop
    have hmem : (0 : ℤ) • class_f0_1 + (1 : ℤ) • class_f0_2 ∈ Submodule.span ℤ {class_f0_1} :=
      htop ▸ Submodule.mem_top
    exact one_ne_zero ((mem_span_class_f0_1_iff 0 1).mp hmem)

end CounterexamplesAndPipeline

end Papers.arxiv_2604_08166
