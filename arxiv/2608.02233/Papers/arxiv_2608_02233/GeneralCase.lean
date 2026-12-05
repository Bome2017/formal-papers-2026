module

/- Source paper attribution (adapted work):
Adapted as an AI-generated Lean 4 formalization (with formalization modifications) from:
Eva Kopecká and Luděk Zajíček, "The Fréchet derivative is in the first Baire class",
arXiv:2608.02233 (v1, arXiv:2608.02233v1), https://arxiv.org/abs/2608.02233v1.
Copyright © 2026 Eva Kopecká and Luděk Zajíček. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
Section 5 disclaimer of warranties; no endorsement by the original authors is implied). -/

public import PaperLib.Topology.Baire.SigmaDiscreteMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2608_02233.BasicLemma
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import PaperLib.Topology.InfiniteDimensionalManifolds.ModelSpace
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# The Fréchet Derivative Is in the First Baire Class

This module formalizes the main theorem and $\sigma$-discrete partition construction of Eva Kopecká
and Luděk Zajíček, *The Fréchet derivative is in the first Baire class* (`arXiv:2608.02233v1`,
Section 3):

1. **$\sigma$-discrete $F_\sigma$ partitions of small derivative oscillation**: for any open subset
   $G \subseteq X$ of a real normed space $X$, any map $f : X \to Y$ into a real normed space $Y$,
   and any $\varepsilon > 0$, the differentiability locus $D = \mathrm{differentiabilitySet}(f, G)$
   admits a pairwise disjoint $\sigma$-discrete cover $\Omega$ by $\boldsymbol{\Sigma}^0_2$
   ($F_\sigma$) subsets of $D$ on each of which the extended diameter (oscillation) of the image of
   $f'$ is at most $\varepsilon$.
2. **First Baire class regularity of the Fréchet derivative**: the restricted Fréchet derivative
   $x \mapsto f'(x)$ from $D$ into $X \to_L Y$ is of the first Baire class (`IsBaireClassOne`),
   established by approximating $f'$ uniformly on $D$ by step functions constant on the nonempty
   pieces of $\sigma$-discrete $F_\sigma$ partitions of $D$, proving each step function is both
   $F_\sigma$-measurable and $\sigma$-discrete, applying the Fosgerau--Rogers--Hansell theorem, and
   passing to the uniform limit via the Rolewicz--Stegall theorem. Note that completeness of $Y$ is
   not required for any step of the proof, so the results are stated for all real normed spaces
   $X$ and $Y$ (specializing immediately to Banach codomains $Y$).
3. **Infinite-dimensional incomplete-domain witness**: an explicit non-degenerate witness
   `FrechetBaireOne.witnessMap` from the infinite-dimensional incomplete real normed space
   `TauCeti.finiteSupportL2 ℝ` into the infinite-dimensional real Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2` on the open unit ball $G = B(0, 1)$, where $D$ is nonempty and strictly
   contained in $G$, and $x \mapsto f'(x)$ on $D$ is discontinuous at $0$ yet belongs to the first
   Baire class.

## Main declarations

- `FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet`,
  `FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_fderiv_on_isOpen`: $\sigma$-discrete
  $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) partition of the Fréchet differentiability locus $D$ on an
  open set $G \subseteq X$ into pieces of derivative oscillation at most $\varepsilon$.
- `FrechetBaireOne.isBaireClassOne_fderivWithin_differentiabilitySet`,
  `FrechetBaireOne.isBaireClassOne_fderiv_on_isOpen`,
  `FrechetBaireOne.isBaireClassOne_fderiv`: first Baire class regularity of the Fréchet derivative
  on `differentiabilitySet f G`, on `{x ∈ G | DifferentiableAt ℝ f x}`, and globally on
  `{x : X | DifferentiableAt ℝ f x}`.
- `FrechetBaireOne.witnessScalarProfile`, `FrechetBaireOne.witnessMap`,
  `FrechetBaireOne.zero_mem_differentiabilitySet_witnessMap`,
  `FrechetBaireOne.differentiabilitySet_witnessMap_ssubset_ball`,
  `FrechetBaireOne.not_continuous_fderivWithin_witnessMap`,
  `FrechetBaireOne.isBaireClassOne_fderivWithin_witnessMap`,
  `FrechetBaireOne.exists_incomplete_infiniteDim_witness`: concrete infinite-dimensional
  intended-domain witness on `TauCeti.finiteSupportL2 ℝ → lp (fun _ : ℕ ↦ ℝ) 2`.

## Source correspondence

- Theorem 3.1 (`\label{main}`, `FrechB1.tex:298-302, 461-480`):
  `FrechetBaireOne.isBaireClassOne_fderivWithin_differentiabilitySet`,
  `FrechetBaireOne.isBaireClassOne_fderiv_on_isOpen`,
  `FrechetBaireOne.isBaireClassOne_fderiv`.
- Fact 3.2 (i)–(v) (`\label{discr}`, `FrechB1.tex:315-339`):
  `TopologicalSpace.IsDiscreteSetFamily.mono`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.mono`,
  `TopologicalSpace.IsDiscreteSetFamily.image_inter`,
  `TopologicalSpace.IsDiscreteSetFamily.image_preimage_subtypeVal`,
  `TopologicalSpace.IsDiscreteSetFamily.isBoldfaceSigma0_two_sUnion`,
  `TopologicalSpace.IsDiscreteSetFamily.isGδ_sUnion`,
  `TopologicalSpace.IsSigmaDiscreteSetFamily.isBoldfaceSigma0_two_sUnion`,
  `TopologicalSpace.exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt`.
- Fact 3.3 (`\label{basef}`, `FrechB1.tex:349-353`):
  `Descriptive.IsBaireOne.isBaireClassOne_of_isSigmaDiscreteMap` (together with
  `TopologicalSpace.IsFunctionBase`, `TopologicalSpace.IsSigmaDiscreteMap`, and
  `TopologicalSpace.isBaireOne_and_isSigmaDiscreteMap_of_const_on_sigmaDiscrete_cover`).
- Fact 3.4 (`\label{unif}`, `FrechB1.tex:359-364`):
  `IsBaireClassOne.of_tendstoUniformly`.
- Lemma 3.5 (`\label{partition}`, `FrechB1.tex:384-456`):
  `FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet`,
  `FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_fderiv_on_isOpen`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric PaperLib Set TopologicalSpace
open scoped ENNReal Topology

namespace FrechetBaireOne

/-! ### $\sigma$-discrete $F_\sigma$ partitions of the differentiability locus -/

section SigmaDiscretePartition

private lemma isSigmaDiscreteSetFamily_image_preimage_continuous
    {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {Ω : Set (Set Z)} (hΩ : IsSigmaDiscreteSetFamily Ω) {g : W → Z} (hg : Continuous g) :
    IsSigmaDiscreteSetFamily ((g ⁻¹' ·) '' Ω) := by
  obtain ⟨B, rfl, hB⟩ := isSigmaDiscreteSetFamily_iff.mp hΩ
  refine isSigmaDiscreteSetFamily_iff.mpr ⟨fun k ↦ (g ⁻¹' ·) '' B k, image_iUnion, fun k ↦ ?_⟩
  refine isDiscreteSetFamily_iff.mpr fun x ↦ ?_
  obtain ⟨V, hVo, hgxV, hsub⟩ := isDiscreteSetFamily_iff.mp (hB k) (g x)
  refine ⟨g ⁻¹' V, hVo.preimage hg, hgxV, ?_⟩
  rintro _ ⟨⟨F₁, hF₁, rfl⟩, y₁, hy₁V, hy₁F⟩ _ ⟨⟨F₂, hF₂, rfl⟩, y₂, hy₂V, hy₂F⟩
  exact congrArg (g ⁻¹' ·)
    (hsub ⟨hF₁, g y₁, hy₁V, hy₁F⟩ ⟨hF₂, g y₂, hy₂V, hy₂F⟩)

/-- Given an open subset `G ⊆ X` of a real normed space, an arbitrary map `f : X → Y` into a real
normed space, and `ε > 0`, the differentiability locus `differentiabilitySet f G` admits a pairwise
disjoint `σ`-discrete cover `Ω` by `𝚺⁰₂` (`F_σ`) subsets of `differentiabilitySet f G` such that on
every piece `E ∈ Ω` the extended diameter of the image of `fderivWithin ℝ f G` is at most
`ENNReal.ofReal ε`. -/
theorem exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set (Set (differentiabilitySet f G)),
      Ω.PairwiseDisjoint id ∧
      ⋃₀ Ω = Set.univ ∧
      IsSigmaDiscreteSetFamily Ω ∧
      (∀ E ∈ Ω, Descriptive.IsBoldfaceSigma0 2 E) ∧
      (∀ E ∈ Ω,
        Metric.ediam ((fun x : differentiabilitySet f G ↦ fderivWithin ℝ f G x.1) '' E) ≤
          ENNReal.ofReal ε) := by
  classical
  let D := differentiabilitySet f G
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (12 / ε)
  let n : ℕ+ := ⟨n₀ + 1, Nat.succ_pos n₀⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn_le : 12 / (n : ℝ) ≤ ε := by
    have hlt_n : 12 / ε < (n : ℝ) := hn₀.trans (by exact_mod_cast Nat.lt_succ_self n₀)
    have hmul : 12 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlt_n
    exact ((div_lt_iff₀ hn_pos).mpr (by linarith)).le
  let pnatSucc : ℕ → ℕ+ := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  choose ℬ hℬ_sd hℬ_open hℬ_cov hℬ_diam using fun m : ℕ+ ↦
    exists_isSigmaDiscreteSetFamily_isOpen_ediam_lt X (ε := 1 / (2 * (m : ℝ))) (by positivity)
  choose B hB_eq hB_disc using fun m : ℕ+ ↦ isSigmaDiscreteSetFamily_iff.mp (hℬ_sd m)
  let AStar : ℕ → Set D := fun r ↦
    match r with
    | 0 => ∅
    | k + 1 => (Subtype.val : D → X) ⁻¹' closure (approxDiffSet f G n (pnatSucc k))
  have hAStar_closed (r : ℕ) : IsClosed (AStar r) := by
    cases r with
    | zero => exact isClosed_empty
    | succ k => exact isClosed_closure.preimage continuous_subtype_val
  have hAStar_mono : Monotone AStar := by
    refine monotone_nat_of_le_succ fun r ↦ ?_
    cases r with
    | zero => exact empty_subset _
    | succ k =>
      have hle : pnatSucc k ≤ pnatSucc (k + 1) := Nat.le_succ (k + 1)
      exact preimage_mono (closure_mono (approxDiffSet_mono f G hle))
  have hAStar_ex (x : D) : ∃ k : ℕ, x ∈ AStar (k + 1) := by
    have hxD : x.1 ∈ differentiabilitySet f G := x.2
    rw [differentiabilitySet_eq_iUnion_approxDiffSet hG f n, mem_iUnion] at hxD
    obtain ⟨m, hxm⟩ := hxD
    refine ⟨m.1 - 1, ?_⟩
    have hm_eq : pnatSucc (m.1 - 1) = m := Subtype.ext (Nat.sub_add_cancel m.pos)
    change x.1 ∈ closure (approxDiffSet f G n (pnatSucc (m.1 - 1)))
    rw [hm_eq]
    exact subset_closure hxm
  have hAStar_first (x : D) : ∃ k : ℕ, x ∈ AStar (k + 1) \ AStar k := by
    rcases hk : Nat.find (hAStar_ex x) with _ | k'
    · exact ⟨0, hk ▸ Nat.find_spec (hAStar_ex x), notMem_empty x⟩
    · have hlt : k' < Nat.find (hAStar_ex x) := hk ▸ Nat.lt_succ_self k'
      exact ⟨k' + 1, hk ▸ Nat.find_spec (hAStar_ex x), Nat.find_min (hAStar_ex x) hlt⟩
  have hAStar_disj {k₁ k₂ : ℕ} {x : D}
      (hx₁ : x ∈ AStar (k₁ + 1) \ AStar k₁) (hx₂ : x ∈ AStar (k₂ + 1) \ AStar k₂) :
      k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim (hx₂.2 (hAStar_mono (Nat.succ_le_of_lt hlt) hx₁.1))
    · rfl
    · exact False.elim (hx₁.2 (hAStar_mono (Nat.succ_le_of_lt hgt) hx₂.1))
  let Ω_raw : ℕ → ℕ → Set (Set D) := fun k i ↦
    (fun U : Set X ↦ ((Subtype.val : D → X) ⁻¹' U) ∩ AStar (k + 1)) '' B (pnatSucc k) i
  have hΩ_raw_disc (k i : ℕ) : IsDiscreteSetFamily (Ω_raw k i) := by
    have heq : Ω_raw k i =
        (fun V : Set D ↦ V ∩ AStar (k + 1)) ''
          (((Subtype.val : D → X) ⁻¹' ·) '' B (pnatSucc k) i) := by
      ext Z
      simp only [Ω_raw, mem_image, exists_exists_and_eq_and]
    rw [heq]
    exact ((hB_disc (pnatSucc k) i).image_preimage_subtypeVal D).image_inter (AStar (k + 1))
  have hB_sub_ℬ {m : ℕ+} {i : ℕ} {U : Set X} (hU : U ∈ B m i) : U ∈ ℬ m := by
    rw [hB_eq m]
    exact mem_iUnion.mpr ⟨i, hU⟩
  have hΩ_raw_Fσ (k i : ℕ) : ∀ Z ∈ Ω_raw k i, Descriptive.IsBoldfaceSigma0 2 Z := by
    rintro _ ⟨U, hUB, rfl⟩
    have hUo : IsOpen ((Subtype.val : D → X) ⁻¹' U) :=
      (hℬ_open (pnatSucc k) U (hB_sub_ℬ hUB)).preimage continuous_subtype_val
    have hAc : Descriptive.IsBoldfaceSigma0 2 (AStar (k + 1)) :=
      (Descriptive.isBoldfacePi0_one_iff.mpr (hAStar_closed (k + 1))).isBoldfaceSigma0_succ
    exact hUo.isBoldfaceSigma0_two.inter hAc
  have hΩ_raw_Gδ (k i : ℕ) : ∀ Z ∈ Ω_raw k i, IsGδ Z := by
    rintro _ ⟨U, hUB, rfl⟩
    have hUo : IsOpen ((Subtype.val : D → X) ⁻¹' U) :=
      (hℬ_open (pnatSucc k) U (hB_sub_ℬ hUB)).preimage continuous_subtype_val
    exact hUo.isGδ.inter (hAStar_closed (k + 1)).isGδ
  let S : ℕ → ℕ → Set D := fun k i ↦ ⋃₀ (Ω_raw k i)
  have hS_pi0 (k i : ℕ) : Descriptive.IsBoldfacePi0 2 (S k i) :=
    Descriptive.isBoldfacePi0_two_iff_isGδ.mpr
      ((hΩ_raw_disc k i).isGδ_sUnion (hΩ_raw_Gδ k i))
  let SHat : ℕ → ℕ → Set D := fun k i ↦
    Nat.rec ∅ (fun j acc ↦ acc ∪ S k j) i
  have hSHat_pi0 (k i : ℕ) : Descriptive.IsBoldfacePi0 2 (SHat k i) := by
    induction i with
    | zero => exact Descriptive.IsBoldfacePi0.empty
    | succ j ih => exact ih.union (hS_pi0 k j)
  have hSHat_mem (k i : ℕ) (x : D) : x ∈ SHat k i ↔ ∃ j < i, x ∈ S k j := by
    induction i with
    | zero => simp [SHat]
    | succ j ih =>
      change x ∈ SHat k j ∪ S k j ↔ ∃ l < j + 1, x ∈ S k l
      rw [mem_union, ih]
      constructor
      · rintro (⟨l, hlj, hxl⟩ | hxj)
        · exact ⟨l, Nat.lt_succ_of_lt hlj, hxl⟩
        · exact ⟨j, Nat.lt_succ_self j, hxj⟩
      · rintro ⟨l, hlj, hxl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlj with hlt | rfl
        · exact Or.inl ⟨l, hlt, hxl⟩
        · exact Or.inr hxl
  have hS_ex {k : ℕ} {x : D} (hx : x ∈ AStar (k + 1)) : ∃ i : ℕ, x ∈ S k i := by
    have hx_univ : x.1 ∈ ⋃₀ (ℬ (pnatSucc k)) := (hℬ_cov (pnatSucc k)).symm ▸ mem_univ x.1
    obtain ⟨U, hUℬ, hxU⟩ := mem_sUnion.mp hx_univ
    rw [hB_eq (pnatSucc k), mem_iUnion] at hUℬ
    obtain ⟨i, hUB⟩ := hUℬ
    exact ⟨i, mem_sUnion.mpr ⟨_, mem_image_of_mem _ hUB, hxU, hx⟩⟩
  have hS_first {k : ℕ} {x : D} (hx : x ∈ AStar (k + 1)) : ∃ i : ℕ, x ∈ S k i \ SHat k i := by
    let i := Nat.find (hS_ex hx)
    refine ⟨i, Nat.find_spec (hS_ex hx), ?_⟩
    rw [hSHat_mem]
    rintro ⟨j, hji, hxj⟩
    exact Nat.find_min (hS_ex hx) hji hxj
  have hS_disj {k i₁ i₂ : ℕ} {x : D}
      (hx₁ : x ∈ S k i₁ \ SHat k i₁) (hx₂ : x ∈ S k i₂ \ SHat k i₂) :
      i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact False.elim (hx₂.2 ((hSHat_mem k i₂ x).mpr ⟨i₁, hlt, hx₁.1⟩))
    · rfl
    · exact False.elim (hx₁.2 ((hSHat_mem k i₁ x).mpr ⟨i₂, hgt, hx₂.1⟩))
  let Ω_tilde : ℕ → ℕ → Set (Set D) := fun k i ↦
    (fun Z : Set D ↦ Z \ (SHat k i ∪ AStar k)) '' Ω_raw k i
  let Ω : Set (Set D) := ⋃ k : ℕ, ⋃ i : ℕ, Ω_tilde k i
  refine ⟨Ω, ?_, ?_, ?_, ?_, ?_⟩
  · intro E₁ hE₁ E₂ hE₂ hne
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨k₁, i₁, Z₁, hZ₁, rfl⟩ := by simpa only [Ω, Ω_tilde, mem_iUnion, mem_image] using hE₁
    obtain ⟨k₂, i₂, Z₂, hZ₂, rfl⟩ := by simpa only [Ω, Ω_tilde, mem_iUnion, mem_image] using hE₂
    have hZ₁_sub : Z₁ ⊆ AStar (k₁ + 1) := by
      rcases hZ₁ with ⟨_, _, rfl⟩
      exact inter_subset_right
    have hZ₂_sub : Z₂ ⊆ AStar (k₂ + 1) := by
      rcases hZ₂ with ⟨_, _, rfl⟩
      exact inter_subset_right
    have hk_eq : k₁ = k₂ := hAStar_disj
      ⟨hZ₁_sub hx₁.1, fun h ↦ hx₁.2 (Or.inr h)⟩
      ⟨hZ₂_sub hx₂.1, fun h ↦ hx₂.2 (Or.inr h)⟩
    subst hk_eq
    have hi_eq : i₁ = i₂ := hS_disj
      ⟨mem_sUnion_of_mem hx₁.1 hZ₁, fun h ↦ hx₁.2 (Or.inl h)⟩
      ⟨mem_sUnion_of_mem hx₂.1 hZ₂, fun h ↦ hx₂.2 (Or.inl h)⟩
    subst hi_eq
    have hZ_eq : Z₁ = Z₂ := by
      by_contra hZ_ne
      exact Set.disjoint_left.mp ((hΩ_raw_disc k₁ i₁).pairwiseDisjoint hZ₁ hZ₂ hZ_ne) hx₁.1 hx₂.1
    exact hne (congrArg (fun Z ↦ Z \ (SHat k₁ i₁ ∪ AStar k₁)) hZ_eq)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, hxk_in, hxk_not⟩ := hAStar_first x
    obtain ⟨i, hxi_in, hxi_not⟩ := hS_first hxk_in
    obtain ⟨Z, hZ, hxZ⟩ := mem_sUnion.mp hxi_in
    refine mem_sUnion.mpr ⟨Z \ (SHat k i ∪ AStar k), ?_, hxZ, ?_⟩
    · exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, mem_image_of_mem _ hZ⟩⟩
    · rintro (hSH | hAS)
      · exact hxi_not hSH
      · exact hxk_not hAS
  · exact IsSigmaDiscreteSetFamily.iUnion_nat fun k ↦
      IsSigmaDiscreteSetFamily.iUnion_nat fun i ↦
        ((hΩ_raw_disc k i).image_diff (SHat k i ∪ AStar k)).isSigmaDiscreteSetFamily
  · intro E hE
    obtain ⟨k, i, Z, hZ, rfl⟩ := by simpa only [Ω, Ω_tilde, mem_iUnion, mem_image] using hE
    have hZ_Fσ : Descriptive.IsBoldfaceSigma0 2 Z := hΩ_raw_Fσ k i Z hZ
    have hSH_Fσ : Descriptive.IsBoldfaceSigma0 2 (SHat k i)ᶜ :=
      (hSHat_pi0 k i).isBoldfaceSigma0_compl
    have hAS_Fσ : Descriptive.IsBoldfaceSigma0 2 (AStar k)ᶜ :=
      (hAStar_closed k).isOpen_compl.isBoldfaceSigma0_two
    rw [Set.sdiff_eq, Set.compl_union]
    exact hZ_Fσ.inter (hSH_Fσ.inter hAS_Fσ)
  · intro E hE
    obtain ⟨k, i, Z, hZ, rfl⟩ := by simpa only [Ω, Ω_tilde, mem_iUnion, mem_image] using hE
    rcases hZ with ⟨U, hUB, rfl⟩
    let m : ℕ+ := pnatSucc k
    have hUℬ : U ∈ ℬ m := hB_sub_ℬ hUB
    have himg_eq :
        (fun x : D ↦ fderivWithin ℝ f G x.1) ''
          ((((Subtype.val : D → X) ⁻¹' U) ∩ AStar (k + 1)) \ (SHat k i ∪ AStar k)) =
        (fderivWithin ℝ f G) '' ((Subtype.val : D → X) ''
          ((((Subtype.val : D → X) ⁻¹' U) ∩ AStar (k + 1)) \ (SHat k i ∪ AStar k))) := by
      rw [Set.image_image]
    have hsub :
        (Subtype.val : D → X) ''
          ((((Subtype.val : D → X) ⁻¹' U) ∩ AStar (k + 1)) \ (SHat k i ∪ AStar k)) ⊆
        differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m) := by
      rintro _ ⟨x, ⟨⟨hxU, hxCl⟩, -⟩, rfl⟩
      exact ⟨⟨x.2, hxU⟩, hxCl⟩
    rw [himg_eq]
    calc
      Metric.ediam ((fderivWithin ℝ f G) '' ((Subtype.val : D → X) ''
          ((((Subtype.val : D → X) ⁻¹' U) ∩ AStar (k + 1)) \ (SHat k i ∪ AStar k))))
        ≤ Metric.ediam ((fderivWithin ℝ f G) ''
            (differentiabilitySet f G ∩ U ∩ closure (approxDiffSet f G n m))) :=
          Metric.ediam_mono (image_mono hsub)
      _ ≤ ENNReal.ofReal (12 / (n : ℝ)) :=
          ediam_image_fderivWithin_le_of_isOpen hG f n m (hℬ_open m U hUℬ) (hℬ_diam m U hUℬ)
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hn_le

/-- Open-domain `fderiv` formulation of
`FrechetBaireOne.exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet` on
`{x ∈ G | DifferentiableAt ℝ f x}`. -/
theorem exists_isSigmaDiscreteSetFamily_partition_fderiv_on_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set (Set {x ∈ G | DifferentiableAt ℝ f x}),
      Ω.PairwiseDisjoint id ∧
      ⋃₀ Ω = Set.univ ∧
      IsSigmaDiscreteSetFamily Ω ∧
      (∀ E ∈ Ω, Descriptive.IsBoldfaceSigma0 2 E) ∧
      (∀ E ∈ Ω,
        Metric.ediam ((fun x : {x ∈ G | DifferentiableAt ℝ f x} ↦ fderiv ℝ f x.1) '' E) ≤
          ENNReal.ofReal ε) := by
  obtain ⟨Ω₀, hdisj, hcov, hsd, hFσ, hdiam⟩ :=
    exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet hG f hε
  let e : differentiabilitySet f G ≃ₜ {x ∈ G | DifferentiableAt ℝ f x} :=
    Homeomorph.setCongr (differentiabilitySet_eq_of_isOpen hG f)
  refine ⟨(e.symm ⁻¹' ·) '' Ω₀, ?_, ?_,
    isSigmaDiscreteSetFamily_image_preimage_continuous hsd e.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro y hy₁ hy₂
    have hE_eq : E₁ = E₂ := by
      by_contra hE_ne
      exact Set.disjoint_left.mp (hdisj hE₁ hE₂ hE_ne) hy₁ hy₂
    exact hne (congrArg (e.symm ⁻¹' ·) hE_eq)
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨E, hE, hyE⟩ := mem_sUnion.mp (hcov ▸ mem_univ (e.symm y))
    exact mem_sUnion.mpr ⟨e.symm ⁻¹' E, mem_image_of_mem _ hE, hyE⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact (hFσ E hE).preimage e.symm.continuous
  · rintro _ ⟨E, hE, rfl⟩
    have himg :
        (fun y : {x ∈ G | DifferentiableAt ℝ f x} ↦ fderiv ℝ f y.1) '' (e.symm ⁻¹' E) =
          (fun x : differentiabilitySet f G ↦ fderivWithin ℝ f G x.1) '' E := by
      ext L
      simp only [mem_image]
      constructor
      · rintro ⟨y, hyE, rfl⟩
        refine ⟨e.symm y, hyE, ?_⟩
        exact fderivWithin_of_isOpen hG y.2.1
      · rintro ⟨x, hxE, rfl⟩
        refine ⟨e x, ?_, ?_⟩
        · simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hxE
        · exact (fderivWithin_eq_fderiv_of_mem_differentiabilitySet hG x.2).symm
    rw [himg]
    exact hdiam E hE

end SigmaDiscretePartition

/-! ### First Baire class regularity of the Fréchet derivative -/

section MainTheorem

/-- For any open subset `G ⊆ X` of a real normed space and any map `f : X → Y` into a real normed
space, the Fréchet derivative `x ↦ fderivWithin ℝ f G x.1` restricted to
`differentiabilitySet f G` belongs to the first Baire class (`IsBaireClassOne`). -/
theorem isBaireClassOne_fderivWithin_differentiabilitySet
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) :
    IsBaireClassOne
      (fun x : differentiabilitySet f G ↦ fderivWithin ℝ f G x.1) := by
  classical
  let D := differentiabilitySet f G
  let df : D → (X →L[ℝ] Y) := fun x ↦ fderivWithin ℝ f G x.1
  choose Ω hΩ_disj hΩ_cov hΩ_sd hΩ_Fσ hΩ_diam using fun k : ℕ ↦
    exists_isSigmaDiscreteSetFamily_partition_differentiabilitySet hG f
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  let Ω' : ℕ → Set (Set D) := fun k ↦ {E ∈ Ω k | E.Nonempty}
  have hx_ex (k : ℕ) (x : D) : ∃ E : Ω' k, x ∈ E.1 := by
    obtain ⟨E, hEΩ, hxE⟩ := mem_sUnion.mp (hΩ_cov k ▸ mem_univ x)
    exact ⟨⟨E, hEΩ, ⟨x, hxE⟩⟩, hxE⟩
  let rep (k : ℕ) (E : Ω' k) : D := E.2.2.some
  have hrep_mem (k : ℕ) (E : Ω' k) : rep k E ∈ E.1 := E.2.2.some_mem
  let φ : ℕ → D → (X →L[ℝ] Y) := fun k x ↦ df (rep k (Classical.choose (hx_ex k x)))
  have hφ_eq_on (k : ℕ) {B : Set D} (hB : B ∈ Ω' k) {x : D} (hxB : x ∈ B) :
      φ k x = df (rep k ⟨B, hB⟩) := by
    let E₀ : Ω' k := Classical.choose (hx_ex k x)
    have hxE₀ : x ∈ E₀.1 := Classical.choose_spec (hx_ex k x)
    have hE₀_eq : E₀ = ⟨B, hB⟩ := by
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hΩ_disj k E₀.2.1 hB.1 hne) hxE₀ hxB
    exact congrArg (fun E ↦ df (rep k E)) hE₀_eq
  have hφ_b1 (k : ℕ) : IsBaireClassOne (φ k) := by
    have hcov' : ⋃₀ (Ω' k) = Set.univ :=
      eq_univ_of_forall fun x ↦
        let ⟨E, hxE⟩ := hx_ex k x
        mem_sUnion.mpr ⟨E.1, E.2, hxE⟩
    have hsd' : IsSigmaDiscreteSetFamily (Ω' k) := (hΩ_sd k).mono (sep_subset _ _)
    have hFσ' : ∀ B ∈ Ω' k, Descriptive.IsBoldfaceSigma0 2 B :=
      fun B hB ↦ hΩ_Fσ k B hB.1
    have hconst : ∀ B ∈ Ω' k, ∀ x ∈ B, ∀ y ∈ B, φ k x = φ k y :=
      fun B hB x hxB y hyB ↦ (hφ_eq_on k hB hxB).trans (hφ_eq_on k hB hyB).symm
    obtain ⟨hborel, hsd_map⟩ :=
      isBaireOne_and_isSigmaDiscreteMap_of_const_on_sigmaDiscrete_cover hsd' hFσ' hcov' hconst
    exact hborel.isBaireClassOne_of_isSigmaDiscreteMap hsd_map
  have hφ_norm (k : ℕ) (x : D) : ‖φ k x - df x‖ ≤ 1 / ((k : ℝ) + 1) := by
    let E₀ : Ω' k := Classical.choose (hx_ex k x)
    have hxE₀ : x ∈ E₀.1 := Classical.choose_spec (hx_ex k x)
    have hed : edist (φ k x) (df x) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem
        (mem_image_of_mem df (hrep_mem k E₀))
        (mem_image_of_mem df hxE₀)).trans (hΩ_diam k E₀.1 E₀.2.1)
    rw [edist_dist, dist_eq_norm] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  refine IsBaireClassOne.of_tendstoUniformly hφ_b1
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨N, fun k hk x ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact (hφ_norm k x).trans_lt (hmono.trans_lt hN)

/-- For any open subset `G ⊆ X` of a real normed space and any map `f : X → Y` into a real normed
space, the Fréchet derivative `x ↦ fderiv ℝ f x.1` restricted to `{x ∈ G | DifferentiableAt ℝ f x}`
belongs to the first Baire class (`IsBaireClassOne`). -/
theorem isBaireClassOne_fderiv_on_isOpen
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Set X} (hG : IsOpen G) (f : X → Y) :
    IsBaireClassOne (fun x : {x ∈ G | DifferentiableAt ℝ f x} ↦ fderiv ℝ f x.1) := by
  let e : {x ∈ G | DifferentiableAt ℝ f x} ≃ₜ differentiabilitySet f G :=
    (Homeomorph.setCongr (differentiabilitySet_eq_of_isOpen hG f)).symm
  have heq :
      (fun x : {x ∈ G | DifferentiableAt ℝ f x} ↦ fderiv ℝ f x.1) =
        (fun y : differentiabilitySet f G ↦ fderivWithin ℝ f G y.1) ∘ e := by
    funext x
    change fderiv ℝ f x.1 = fderivWithin ℝ f G x.1
    exact (fderivWithin_of_isOpen hG x.2.1).symm
  rw [heq]
  exact (isBaireClassOne_fderivWithin_differentiabilitySet hG f).comp_continuous e.continuous

/-- For any map `f : X → Y` between real normed spaces, the Fréchet derivative `x ↦ fderiv ℝ f x.1`
restricted to `{x : X | DifferentiableAt ℝ f x}` belongs to the first Baire class
(`IsBaireClassOne`). -/
theorem isBaireClassOne_fderiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) :
    IsBaireClassOne (fun x : {x : X | DifferentiableAt ℝ f x} ↦ fderiv ℝ f x.1) := by
  have huniv : {x : X | DifferentiableAt ℝ f x} =
      {x ∈ (Set.univ : Set X) | DifferentiableAt ℝ f x} := by
    ext x
    simp
  let e : {x : X | DifferentiableAt ℝ f x} ≃ₜ
      {x ∈ (Set.univ : Set X) | DifferentiableAt ℝ f x} :=
    Homeomorph.setCongr huniv
  exact (isBaireClassOne_fderiv_on_isOpen isOpen_univ f).comp_continuous e.continuous

end MainTheorem

/-! ### Infinite-dimensional incomplete-domain witness -/

section Witness

/-- Auxiliary real profile `t ↦ (if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)) + |t - 1 / 2|`,
combining an everywhere-differentiable function whose derivative oscillates near `0` with a sharp
corner at `t = 1 / 2`. -/
noncomputable def witnessScalarProfile (t : ℝ) : ℝ :=
  (if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)) + |t - 1 / 2|

/-- Definitional equation for `FrechetBaireOne.witnessScalarProfile`. -/
theorem witnessScalarProfile_def :
    witnessScalarProfile =
      fun t ↦ (if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)) + |t - 1 / 2| := by
  rfl

/-- Pointwise evaluation of `FrechetBaireOne.witnessScalarProfile`. -/
@[simp, grind =]
theorem witnessScalarProfile_apply (t : ℝ) :
    witnessScalarProfile t =
      (if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)) + |t - 1 / 2| := by
  rfl

/-- Infinite-dimensional witness map `TauCeti.finiteSupportL2 ℝ → lp (fun _ : ℕ ↦ ℝ) 2` sending
`x` to `witnessScalarProfile (x.1 0) • lp.single 2 0 1`. -/
noncomputable def witnessMap (x : TauCeti.finiteSupportL2 ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  witnessScalarProfile (x.1 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional equation for `FrechetBaireOne.witnessMap`. -/
theorem witnessMap_def :
    witnessMap = fun x ↦ witnessScalarProfile (x.1 0) • lp.single 2 0 (1 : ℝ) := by
  rfl

/-- Pointwise evaluation of `FrechetBaireOne.witnessMap`. -/
@[simp, grind =]
theorem witnessMap_apply (x : TauCeti.finiteSupportL2 ℝ) :
    witnessMap x = witnessScalarProfile (x.1 0) • lp.single 2 0 (1 : ℝ) := by
  rfl

private noncomputable def sqSinInv (t : ℝ) : ℝ :=
  if t = 0 then 0 else t ^ 2 * Real.sin (1 / t)

private lemma witnessScalarProfile_eq_add (t : ℝ) :
    witnessScalarProfile t = sqSinInv t + |t - 1 / 2| :=
  rfl

private lemma hasDerivAt_sqSinInv_zero : HasDerivAt sqSinInv 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_) ?_
  · by_cases ht : t = 0
    · simp [ht]
    · have hval : t⁻¹ • (sqSinInv (0 + t) - sqSinInv 0) = t * Real.sin (1 / t) := by
        simp only [sqSinInv, zero_add, ht, ↓reduceIte, sub_zero, smul_eq_mul]
        field_simp [ht]
      rw [hval, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sin_le_one (1 / t))
  · exact tendsto_norm_zero.mono_left nhdsWithin_le_nhds

private lemma hasDerivAt_sqSinInv_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt sqSinInv (2 * t * Real.sin (1 / t) - Real.cos (1 / t)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
    simpa only [one_div] using hasDerivAt_inv ht
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s)) (Real.cos (1 / t) * (-(t ^ 2)⁻¹)) t :=
    (Real.hasDerivAt_sin (1 / t)).comp t hinv
  have hmul : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin (1 / s))
      (2 * t * Real.sin (1 / t) + t ^ 2 * (Real.cos (1 / t) * (-(t ^ 2)⁻¹))) t :=
    hpow.mul hsin
  have hval : 2 * t * Real.sin (1 / t) + t ^ 2 * (Real.cos (1 / t) * (-(t ^ 2)⁻¹)) =
      2 * t * Real.sin (1 / t) - Real.cos (1 / t) := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp [ht2]
    ring
  rw [hval] at hmul
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with s hs
  exact ite_eq_right hs

private lemma hasDerivAt_abs_sub_half_of_lt {t : ℝ} (ht : t < 1 / 2) :
    HasDerivAt (fun s : ℝ ↦ |s - 1 / 2|) (-1) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 / 2 - s) (0 - 1) t :=
    (hasDerivAt_const t (1 / 2 : ℝ)).fun_sub (hasDerivAt_id t)
  rw [zero_sub] at hlin
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_gt' (1 / 2 : ℝ)).mem_nhds ht] with s hs
  rw [abs_of_neg (by linarith : s - 1 / 2 < 0)]
  ring

private lemma hasDerivAt_witnessScalarProfile_zero :
    HasDerivAt witnessScalarProfile (-1) 0 := by
  have h := hasDerivAt_sqSinInv_zero.fun_add
    (hasDerivAt_abs_sub_half_of_lt (by norm_num : (0 : ℝ) < 1 / 2))
  rwa [zero_add] at h

private lemma not_differentiableAt_witnessScalarProfile_half :
    ¬ DifferentiableAt ℝ witnessScalarProfile (1 / 2) := by
  intro hdiff
  have hsq : DifferentiableAt ℝ sqSinInv (1 / 2) :=
    (hasDerivAt_sqSinInv_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)).differentiableAt
  have habs_sub : DifferentiableAt ℝ (fun s : ℝ ↦ |s - 1 / 2|) (1 / 2) := by
    have heq : (fun s : ℝ ↦ |s - 1 / 2|) = fun s ↦ witnessScalarProfile s - sqSinInv s := by
      ext s
      rw [witnessScalarProfile_eq_add]
      ring
    rw [heq]
    exact hdiff.sub hsq
  have hshift : DifferentiableAt ℝ (fun h : ℝ ↦ h + 1 / 2) 0 :=
    differentiableAt_id.add (differentiableAt_const (1 / 2))
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hcomp : DifferentiableAt ℝ ((fun s : ℝ ↦ |s - 1 / 2|) ∘ (fun h : ℝ ↦ h + 1 / 2)) 0 := by
      refine DifferentiableAt.comp 0 ?_ hshift
      simpa using habs_sub
    have hfun : ((fun s : ℝ ↦ |s - 1 / 2|) ∘ (fun h : ℝ ↦ h + 1 / 2)) = (abs : ℝ → ℝ) := by
      ext h
      simp
    rwa [hfun] at hcomp
  exact not_differentiableAt_abs_zero habs

private noncomputable def coordZeroCLM : TauCeti.finiteSupportL2 ℝ →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp (TauCeti.finiteSupportL2 ℝ).subtypeL

private noncomputable def eZeroEll2 : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 0 (1 : ℝ)

private noncomputable def eZeroFinL2 : TauCeti.finiteSupportL2 ℝ :=
  ⟨eZeroEll2, TopologicalSpace.single_mem_finiteSupportL2 0 1⟩

private lemma norm_eZeroEll2 : ‖eZeroEll2‖ = 1 := by
  simp [eZeroEll2]

private lemma norm_eZeroFinL2 : ‖eZeroFinL2‖ = 1 :=
  norm_eZeroEll2

private lemma coordZeroCLM_eZeroFinL2 : coordZeroCLM eZeroFinL2 = 1 := by
  simp [coordZeroCLM, eZeroFinL2, eZeroEll2]

private lemma hasFDerivAt_witnessMap_of_hasDerivAt
    {x : TauCeti.finiteSupportL2 ℝ} {c : ℝ}
    (hg : HasDerivAt witnessScalarProfile c (x.1 0)) :
    HasFDerivAt witnessMap (c • ((ContinuousLinearMap.id ℝ ℝ).smulRight eZeroEll2).comp
      coordZeroCLM) x := by
  let L : ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := (ContinuousLinearMap.id ℝ ℝ).smulRight eZeroEll2
  have hcoord : coordZeroCLM x = x.1 0 := rfl
  have hcomp1 : HasFDerivAt (witnessScalarProfile ∘ coordZeroCLM)
      ((ContinuousLinearMap.toSpanSingleton ℝ c).comp coordZeroCLM) x :=
    (hcoord ▸ hg.hasFDerivAt).comp x coordZeroCLM.hasFDerivAt
  have hcomp2 : HasFDerivAt (L ∘ (witnessScalarProfile ∘ coordZeroCLM))
      (L.comp ((ContinuousLinearMap.toSpanSingleton ℝ c).comp coordZeroCLM)) x :=
    L.hasFDerivAt.comp x hcomp1
  have hfun : (L ∘ (witnessScalarProfile ∘ coordZeroCLM)) = witnessMap := by
    ext y n
    simp [L, coordZeroCLM, eZeroEll2]
  have hlin : L.comp ((ContinuousLinearMap.toSpanSingleton ℝ c).comp coordZeroCLM) =
      c • (L.comp coordZeroCLM) := by
    ext y n
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, L, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rwa [hfun, hlin] at hcomp2

/-- The origin `0` belongs to `differentiabilitySet witnessMap (Metric.ball 0 1)`. -/
theorem zero_mem_differentiabilitySet_witnessMap :
    (0 : TauCeti.finiteSupportL2 ℝ) ∈
      differentiabilitySet witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) := by
  rw [mem_differentiabilitySet_iff]
  refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
  have h0 : ((0 : TauCeti.finiteSupportL2 ℝ).1 0) = 0 := rfl
  have hf := hasFDerivAt_witnessMap_of_hasDerivAt (x := 0)
    (by simpa only [h0] using hasDerivAt_witnessScalarProfile_zero)
  exact hf.differentiableAt.differentiableWithinAt

/-- The differentiability locus of `FrechetBaireOne.witnessMap` on the open unit ball
`Metric.ball 0 1` is strictly contained in `Metric.ball 0 1` (failing differentiability at
`(1 / 2) • e₀`). -/
theorem differentiabilitySet_witnessMap_ssubset_ball :
    differentiabilitySet witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) ⊂
      Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1 := by
  refine ssubset_iff_subset_not_subset.mpr ⟨differentiabilitySet_subset _ _, fun hsub ↦ ?_⟩
  let xHalf : TauCeti.finiteSupportL2 ℝ := (1 / 2 : ℝ) • eZeroFinL2
  have hxHalf_ball : xHalf ∈ Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroFinL2]
    norm_num
  have hdiffAt : DifferentiableAt ℝ witnessMap xHalf :=
    differentiableAt_of_mem_differentiabilitySet Metric.isOpen_ball (hsub hxHalf_ball)
  let emb : ℝ →L[ℝ] TauCeti.finiteSupportL2 ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight eZeroFinL2
  have hemb_half : emb (1 / 2 : ℝ) = xHalf := by
    simp [emb, xHalf]
  have hcomp : DifferentiableAt ℝ
      ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) ∘ witnessMap ∘ emb) (1 / 2 : ℝ) := by
    refine (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).differentiableAt.comp (1 / 2 : ℝ) ?_
    refine DifferentiableAt.comp (1 / 2 : ℝ) ?_ emb.differentiableAt
    rwa [hemb_half]
  have hcomp_eq : ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) ∘ witnessMap ∘ emb) =
      witnessScalarProfile := by
    ext t
    simp [emb, eZeroFinL2, eZeroEll2]
  rw [hcomp_eq] at hcomp
  exact not_differentiableAt_witnessScalarProfile_half hcomp

/-- On `differentiabilitySet witnessMap (Metric.ball 0 1)`, the Fréchet derivative map
`x ↦ fderivWithin ℝ witnessMap (Metric.ball 0 1) x.1` is not continuous. -/
theorem not_continuous_fderivWithin_witnessMap :
    ¬ Continuous
      (fun x : differentiabilitySet witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) ↦
        fderivWithin ℝ witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) x.1) := by
  intro hcont
  let G : Set (TauCeti.finiteSupportL2 ℝ) := Metric.ball 0 1
  let D := differentiabilitySet witnessMap G
  let df : D → (TauCeti.finiteSupportL2 ℝ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun x ↦ fderivWithin ℝ witnessMap G x.1
  let tseq : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  have ht_pos (k : ℕ) : 0 < tseq k := by
    dsimp only [tseq]
    have hpi : 0 < Real.pi := by linarith [Real.pi_gt_three]
    positivity
  have ht_lt_half (k : ℕ) : tseq k < 1 / 2 := by
    dsimp only [tseq]
    have hden : (2 : ℝ) < 2 * Real.pi * ((k : ℝ) + 1) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [Real.pi_gt_three]
    rw [ ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hden
  have hderiv_seq (k : ℕ) : HasDerivAt witnessScalarProfile (-2) (tseq k) := by
    have h1 := hasDerivAt_sqSinInv_of_ne_zero (ht_pos k).ne'
    have h2 := hasDerivAt_abs_sub_half_of_lt (ht_lt_half k)
    have hrec : 1 / tseq k = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [tseq]
      push_cast
      rw [one_div, inv_inv]
      ring
    have hsin0 : Real.sin (1 / tseq k) = 0 := by
      rw [hrec]
      simpa using Real.sin_add_nat_mul_two_pi (0 : ℝ) (k + 1)
    have hcos1 : Real.cos (1 / tseq k) = 1 := by
      rw [hrec]
      exact Real.cos_nat_mul_two_pi (k + 1)
    have hsum := h1.fun_add h2
    have hval : (2 * tseq k * Real.sin (1 / tseq k) - Real.cos (1 / tseq k)) + (-1) = -2 := by
      rw [hsin0, hcos1]
      ring
    rwa [hval] at hsum
  let xseq : ℕ → TauCeti.finiteSupportL2 ℝ := fun k ↦ tseq k • eZeroFinL2
  have hxseq_ball (k : ℕ) : xseq k ∈ G := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (ht_pos k).le,
      norm_eZeroFinL2, mul_one]
    exact (ht_lt_half k).trans (by norm_num)
  have hxseq_coord (k : ℕ) : (xseq k).1 0 = tseq k := by
    simp [xseq, eZeroFinL2, eZeroEll2]
  have hxseq_fderiv (k : ℕ) : HasFDerivAt witnessMap
      ((-2 : ℝ) • ((ContinuousLinearMap.id ℝ ℝ).smulRight eZeroEll2).comp coordZeroCLM)
      (xseq k) :=
    hasFDerivAt_witnessMap_of_hasDerivAt (by rw [hxseq_coord k]; exact hderiv_seq k)
  have hxseq_mem (k : ℕ) : xseq k ∈ D :=
    mem_differentiabilitySet_iff.mpr
      ⟨hxseq_ball k, (hxseq_fderiv k).differentiableAt.differentiableWithinAt⟩
  let zseq : ℕ → D := fun k ↦ ⟨xseq k, hxseq_mem k⟩
  let z₀ : D := ⟨0, zero_mem_differentiabilitySet_witnessMap⟩
  have ht_tend : Tendsto tseq atTop (𝓝 0) := by
    have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlin : Tendsto (fun k : ℕ ↦ 2 * Real.pi * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop hpi_pos
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact hlin.inv_tendsto_atTop
  have hz_tend : Tendsto zseq atTop (𝓝 z₀) := by
    rw [tendsto_subtype_rng]
    simpa [zseq, xseq, z₀] using ht_tend.smul_const eZeroFinL2
  have hdf_z0 : df z₀ eZeroFinL2 = (-1 : ℝ) • eZeroEll2 := by
    have h0 : ((0 : TauCeti.finiteSupportL2 ℝ).1 0) = 0 := rfl
    have hf0 := hasFDerivAt_witnessMap_of_hasDerivAt (x := 0)
      (by simpa only [h0] using hasDerivAt_witnessScalarProfile_zero)
    have heq : df z₀ = fderiv ℝ witnessMap 0 :=
      fderivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    rw [heq, hf0.fderiv]
    simp [coordZeroCLM_eZeroFinL2]
  have hdf_zk (k : ℕ) : df (zseq k) eZeroFinL2 = (-2 : ℝ) • eZeroEll2 := by
    have heq : df (zseq k) = fderiv ℝ witnessMap (xseq k) :=
      fderivWithin_of_isOpen Metric.isOpen_ball (hxseq_ball k)
    rw [heq, (hxseq_fderiv k).fderiv]
    simp [coordZeroCLM_eZeroFinL2]
  have heval_cont : Continuous (fun z : D ↦ df z eZeroFinL2) :=
    (ContinuousLinearMap.apply ℝ (lp (fun _ : ℕ ↦ ℝ) 2) eZeroFinL2).continuous.comp hcont
  have hlim1 : Tendsto (fun k : ℕ ↦ df (zseq k) eZeroFinL2) atTop (𝓝 (df z₀ eZeroFinL2)) :=
    (heval_cont.tendsto z₀).comp hz_tend
  simp only [hdf_zk, hdf_z0] at hlim1
  have heq_vec : (-2 : ℝ) • eZeroEll2 = (-1 : ℝ) • eZeroEll2 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := (-2 : ℝ) • eZeroEll2)) hlim1
  have heq_coord : ((-2 : ℝ) • eZeroEll2) 0 = ((-1 : ℝ) • eZeroEll2) 0 :=
    congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) heq_vec
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, eZeroEll2, lp.single_apply,
    Pi.single_eq_same, mul_one] at heq_coord
  norm_num at heq_coord

/-- On `differentiabilitySet witnessMap (Metric.ball 0 1)`, the Fréchet derivative map
`x ↦ fderivWithin ℝ witnessMap (Metric.ball 0 1) x.1` belongs to the first Baire class
(`IsBaireClassOne`). -/
theorem isBaireClassOne_fderivWithin_witnessMap :
    IsBaireClassOne
      (fun x : differentiabilitySet witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) ↦
        fderivWithin ℝ witnessMap (Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1) x.1) :=
  isBaireClassOne_fderivWithin_differentiabilitySet Metric.isOpen_ball witnessMap

/-- Combined infinite-dimensional non-vacuity benchmark: `TauCeti.finiteSupportL2 ℝ` is an
incomplete, infinite-dimensional real normed space, `lp (fun _ : ℕ ↦ ℝ) 2` is a complete,
infinite-dimensional real Banach space, and `witnessMap` on the proper nonempty open unit ball
`Metric.ball 0 1` has a nonempty proper differentiability locus on which the Fréchet derivative is
discontinuous yet of the first Baire class. -/
theorem exists_incomplete_infiniteDim_witness :
    ¬ CompleteSpace (TauCeti.finiteSupportL2 ℝ) ∧
    ¬ FiniteDimensional ℝ (TauCeti.finiteSupportL2 ℝ) ∧
    CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (G : Set (TauCeti.finiteSupportL2 ℝ))
      (f : TauCeti.finiteSupportL2 ℝ → lp (fun _ : ℕ ↦ ℝ) 2),
      IsOpen G ∧
      G.Nonempty ∧
      G ≠ Set.univ ∧
      (differentiabilitySet f G).Nonempty ∧
      differentiabilitySet f G ⊂ G ∧
      ¬ Continuous (fun x : differentiabilitySet f G ↦ fderivWithin ℝ f G x.1) ∧
      IsBaireClassOne (fun x : differentiabilitySet f G ↦ fderivWithin ℝ f G x.1) := by
  refine ⟨TauCeti.not_completeSpace_finiteSupportL2 ℝ,
    TopologicalSpace.not_module_finite_finiteSupportL2,
    inferInstance,
    TopologicalSpace.not_finiteDimensional_ell2Space,
    Metric.ball 0 1, witnessMap,
    Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    ?_,
    ⟨0, zero_mem_differentiabilitySet_witnessMap⟩,
    differentiabilitySet_witnessMap_ssubset_ball,
    not_continuous_fderivWithin_witnessMap,
    isBaireClassOne_fderivWithin_witnessMap⟩
  intro huniv
  have hmem : eZeroFinL2 ∈ Metric.ball (0 : TauCeti.finiteSupportL2 ℝ) 1 :=
    huniv.symm ▸ mem_univ eZeroFinL2
  rw [Metric.mem_ball, dist_zero_right, norm_eZeroFinL2] at hmem
  exact lt_irrefl (1 : ℝ) hmem

end Witness

end FrechetBaireOne
