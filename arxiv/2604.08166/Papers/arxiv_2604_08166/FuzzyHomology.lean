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

public import Papers.arxiv_2604_08166.SimplicialHomology
public import Papers.arxiv_2604_08166.FuzzySubmodules

import Mathlib.Tactic.FinCases

/-!
# $L$-Fuzzy Simplicial Homology, Support Invariance, and Value Sets

This module formalizes $L$-fuzzy simplicial homology in Section 6 of Javier Perera-Lago,
Alvaro Torras-Casas, and Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology*
(`arXiv:2604.08166v1`), under standard Lean axioms (importing and re-exporting the crisp
simplicial homology foundations from `Papers.arxiv_2604_08166.SimplicialHomology`):

1. **$L$-fuzzy simplices, chains, cycles, boundaries, and structural properties**
   (`fuzzySimplices`, `fuzzyChains`, `fuzzyCycles`, `fuzzyBoundaries`): $L$-fuzzy submodules
   $\kappa_d = \langle \delta_d \rangle$, $\zeta_d = \kappa_d \cap \partial_d^{-1}(\{0\}_1)$, and
   $\beta_d = \kappa_d \cap \partial_{d+1}(\kappa_{d+1})$, basis-coordinate meet formulas, support
   inclusions $\zeta_d^* \subseteq Z_d$ and $\beta_d^* \subseteq B_d$, submodule inclusions
   $\beta_d \le \zeta_d \le \kappa_d$, and exact crisp-support equalities $\kappa_d^* = C_d$,
   $\zeta_d^* = Z_d$, and $\beta_d^* = B_d$ under full support and meet-primality of $\bot$.
2. **$L$-fuzzy simplicial homology, support-complex invariance, crisp recovery, and value sets**
   (`fuzzyHomology`, `fuzzyHomologySupportEquiv`, `fuzzyHomologyOnH`, `fuzzyHomologyEquivOnH`):
   the quotient $L$-fuzzy submodule $\eta_d = \zeta_d / \beta_d$, canonical isomorphism
   $\eta'_d \cong \eta_d$ with the restriction to the support subcomplex $\Delta' = \mu^*$,
   realization on $H_d$ with coset-join formulas when $\mu^* = \Delta$ and $\bot$ is meet-prime,
   constant-$\top$ specialization over `Bool`, finiteness and lattice-closure laws for
   $L(\delta_d)$, $L(\kappa_d)$, and $L(\eta_d)$, and a concrete bichromatic $0$-homology benchmark
   over `FreeDistribLattice (Fin 2)`.

## Main declarations

- `Papers.arxiv_2604_08166.fuzzySimplices`, `Papers.arxiv_2604_08166.fuzzyChains`,
  `Papers.arxiv_2604_08166.fuzzyCycles`, `Papers.arxiv_2604_08166.fuzzyBoundaries`,
  `Papers.arxiv_2604_08166.fuzzyBoundaryMap`, `Papers.arxiv_2604_08166.fuzzyBoundaryNext`.
- `Papers.arxiv_2604_08166.fuzzyHomology`, `Papers.arxiv_2604_08166.fuzzyHomologySupportEquiv`,
  `Papers.arxiv_2604_08166.fuzzyHomologyOnH`, `Papers.arxiv_2604_08166.fuzzyHomologyEquivOnH`.
- `Papers.arxiv_2604_08166.fuzzyValueSet_fuzzySimplices_diff_bot`,
  `Papers.arxiv_2604_08166.fuzzyValueSet_fuzzyChains_eq`,
  `Papers.arxiv_2604_08166.fuzzyValueSet_fuzzyHomologyOnH_subset`,
  `Papers.arxiv_2604_08166.bichromaticEdgeZeroHomology_eq`.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2604.08166v1`):

- `\label{def:chainsubmodules}`, `\label{prop:chains_submodules_properties}` (lines 791–834):
  `fuzzySimplices`, `fuzzyChains`, `fuzzyCycles`, `fuzzyCycles_eq_inf_ofSubmodule`,
  `fuzzyCycles_toLFuzzySet_eq_inf_crispIndicator`, `fuzzyBoundaries`, `fuzzySimplices_basis_eq`,
  `fuzzyChains_apply`, `fuzzyChains_apply_eq_biInf_fuzzySimplices`, `fuzzyChains_sum_basis_apply`,
  `fuzzySupport_fuzzyCycles_subset`, `fuzzySupport_fuzzyBoundaries_subset`,
  `fuzzyBoundaries_le_fuzzyCycles`, `fuzzyCycles_le_fuzzyChains`, `fuzzyCycles_apply_of_mem`,
  `fuzzyCycles_apply_of_notMem`, `fuzzySupport_fuzzyChains_eq_univ`, `fuzzySupport_fuzzyCycles_eq`,
  `supportSpan_fuzzyCycles_eq`, `fuzzySupport_fuzzyBoundaries_eq`, `supportSpan_fuzzyBoundaries_eq`.
- `\label{def:eta}`, `\label{prop:supportcomplex}` (lines 837–865): `fuzzyHomology`,
  `fuzzyChains_eq_bot_of_notMem_range_chainInclusion`, `fuzzyChains_restrictToSupport`,
  `fuzzyCycles_restrictToSupport`, `fuzzyBoundaries_restrictToSupport`,
  `supportSpan_fuzzyCycles_eq_map_restrictToSupport`,
  `supportSpan_fuzzyBoundaries_eq_map_restrictToSupport`, `fuzzyHomologySupportEquiv`.
- `\label{prop:generalize}`, `\label{rem:Lsets}` (lines 868–909):
  `fuzzyHomologyOnH`, `fuzzyHomologyEquivOnH`, `fuzzyHomologyOnH_apply_eq_biSup_fuzzyCycles`,
  `fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains`, `fuzzyHomologyOnH_mk_apply_ambient_fuzzyChains`,
  `fuzzySupport_fuzzyHomologyOnH_eq_univ`, `fuzzyHomologyOnH_bool_apply`,
  `fuzzyHomologyOnH_bool_eq_top`, `fuzzyValueSet_fuzzySimplices_diff_bot`,
  `fuzzyValueSet_fuzzyChains_eq`, `fuzzyValueSet_fuzzyHomologyOnH_subset`,
  `finite_fuzzyValueSet_fuzzySimplices`, `finite_fuzzyValueSet_fuzzyChains`,
  `finite_fuzzyValueSet_fuzzyHomologyOnH`, `fuzzyValueSet_fuzzyChains_of_completeLinearOrder`,
  `fuzzyValueSet_fuzzyHomologyOnH_subset_of_completeLinearOrder`, `bichromaticEdgeZeroHomology_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_08166

open scoped Papers.arxiv_2604_08166 Papers.arxiv_2604_08166.Simplex

/-! ### $L$-Fuzzy Simplices, Chains, Cycles, Boundaries, and Structural Properties -/

section FuzzyChainSubmodules

section UnorderedChains

variable {V L : Type*} [CompletelyDistribLattice L] {Δ : PreAbstractSimplicialComplex V}

/-- The $L$-fuzzy subset `δ_d` of $d$-simplices in `ChainModule Δ D d` associated to
`μ : LFuzzySubcomplex Δ L`, assigning `μ (Simplex.toFace s)` to `chainBasis Δ D d s` and `⊥`
elsewhere. -/
noncomputable def fuzzySimplices (μ : LFuzzySubcomplex Δ L) (D : Type*) [Semiring D] (d : ℤ) :
    FuzzySet.LFuzzySet L (ChainModule Δ D d) :=
  ⨆ s : Simplex Δ d, fuzzySingleton (chainBasis Δ D d s) (μ (Simplex.toFace s))

lemma fuzzySimplices_def (μ : LFuzzySubcomplex Δ L) (D : Type*) [Semiring D] (d : ℤ) :
    fuzzySimplices μ D d =
      ⨆ s : Simplex Δ d, fuzzySingleton (chainBasis Δ D d s) (μ (Simplex.toFace s)) := rfl

/-- The $L$-fuzzy submodule `κ_d = ⟨δ_d⟩` of $d$-chains generated by `fuzzySimplices μ D d`. -/
noncomputable def fuzzyChains (μ : LFuzzySubcomplex Δ L) (D : Type*) [Semiring D] (d : ℤ) :
    LFuzzySubmodule D (ChainModule Δ D d) L := LFuzzySubmodule.span D (fuzzySimplices μ D d)

lemma fuzzyChains_def (μ : LFuzzySubcomplex Δ L) (D : Type*) [Semiring D] (d : ℤ) :
    fuzzyChains μ D d = LFuzzySubmodule.span D (fuzzySimplices μ D d) := rfl

/-- Over `[Nontrivial D]`, `fuzzySimplices μ D d` evaluates on `chainBasis Δ D d s` to
`μ (Simplex.toFace s)`. -/
@[simp, grind =] theorem fuzzySimplices_basis_eq (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [Semiring D] [Nontrivial D] (d : ℤ) (s : Simplex Δ d) :
    fuzzySimplices μ D d (chainBasis Δ D d s) = μ (Simplex.toFace s) := by
  rw [fuzzySimplices_def, FuzzySet.LFuzzySet.iSup_apply]
  refine le_antisymm (iSup_le fun t ↦ ?_)
    (le_iSup_of_le s (fuzzySingleton_self (chainBasis Δ D d s) (μ (Simplex.toFace s))).ge)
  by_cases hts : t = s
  · subst hts; exact (fuzzySingleton_self _ _).le
  · rw [fuzzySingleton_of_ne _ fun h ↦ hts ((chainBasis Δ D d).injective h.symm)]; exact bot_le

theorem fuzzySimplices_of_notMem_range (μ : LFuzzySubcomplex Δ L) (D : Type*) [Semiring D]
    (d : ℤ) {c : ChainModule Δ D d} (hc : c ∉ Set.range (chainBasis Δ D d)) :
    fuzzySimplices μ D d c = ⊥ := by
  rw [fuzzySimplices_def, FuzzySet.LFuzzySet.iSup_apply]
  exact iSup_eq_bot.mpr fun s ↦ fuzzySingleton_of_ne _ fun h ↦ hc ⟨s, h.symm⟩

/-- Support-meet formula `fuzzyChains μ D d c = ⨅ s ∈ c.support, μ (Simplex.toFace s)`. -/
@[simp, grind =] theorem fuzzyChains_apply (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (c : ChainModule Δ D d) :
    fuzzyChains μ D d c = ⨅ s ∈ c.support, μ (Simplex.toFace s) := by
  simpa only [fuzzyChains_def, fuzzySimplices_def, chainBasis_repr_apply] using
    LFuzzySubmodule.span_iSup_fuzzySingleton_basis_apply (chainBasis Δ D d)
      (fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) c

/-- Coordinate-meet formula in terms of `fuzzySimplices` over `[Nontrivial D]`. -/
theorem fuzzyChains_apply_eq_biInf_fuzzySimplices (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] [Nontrivial D] (d : ℤ) (c : ChainModule Δ D d) :
    fuzzyChains μ D d c = ⨅ s ∈ c.support, fuzzySimplices μ D d (chainBasis Δ D d s) := by
  rw [fuzzyChains_apply]
  exact iInf_congr fun s ↦ iInf_congr fun _ ↦ (fuzzySimplices_basis_eq μ D d s).symm

/-- Finite-basis coordinate-meet formula `κ_d(∑ s, c_s σ_s) = ⨅_{c_s ≠ 0} δ_d(σ_s) =
⨅_{c_s ≠ 0} μ(σ_s)`. -/
theorem fuzzyChains_sum_basis_apply (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    [Nontrivial D] (d : ℤ) [Fintype (Simplex Δ d)] (coeff : Simplex Δ d → D) :
    fuzzyChains μ D d (∑ s : Simplex Δ d, coeff s • chainBasis Δ D d s) =
      (⨅ (s : Simplex Δ d) (_ : coeff s ≠ 0), fuzzySimplices μ D d (chainBasis Δ D d s)) ∧
    fuzzyChains μ D d (∑ s : Simplex Δ d, coeff s • chainBasis Δ D d s) =
      ⨅ (s : Simplex Δ d) (_ : coeff s ≠ 0), μ (Simplex.toFace s) := by
  have h₂ : fuzzyChains μ D d (∑ s : Simplex Δ d, coeff s • chainBasis Δ D d s) =
      ⨅ (s : Simplex Δ d) (_ : coeff s ≠ 0), μ (Simplex.toFace s) := by
    rw [fuzzyChains_def, fuzzySimplices_def]
    exact LFuzzySubmodule.span_iSup_fuzzySingleton_sum (chainBasis Δ D d).linearIndependent
      (fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) coeff
  exact ⟨h₂.trans (iInf_congr fun s ↦ iInf_congr fun _ ↦ (fuzzySimplices_basis_eq μ D d s).symm),
    h₂⟩

/-- Under full support `μ.supportComplex = Δ` and meet-primality `InfPrime (⊥ : L)`, every
$d$-chain has strictly positive grade (`κ_d^* = Set.univ`). -/
theorem fuzzySupport_fuzzyChains_eq_univ (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzySupport (fuzzyChains μ D d).toLFuzzySet = Set.univ := by
  rw [fuzzyChains_def, fuzzySimplices_def]
  refine LFuzzySubmodule.fuzzySupport_span_iSup_fuzzySingleton_basis_eq_univ
    (chainBasis Δ D d) h0 fun s ↦ ?_
  rw [← LFuzzySubcomplex.coe_mem_supportComplex_faces_iff, hfull]; exact s.2.1

/-- Outside `LinearMap.range (chainInclusion μ.supportComplex_le D d)`, `fuzzyChains μ D d`
vanishes (`= ⊥`). -/
theorem fuzzyChains_eq_bot_of_notMem_range_chainInclusion (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) {c : ChainModule Δ D d}
    (hc : c ∉ LinearMap.range (chainInclusion μ.supportComplex_le D d)) :
    fuzzyChains μ D d c = ⊥ := by
  rw [mem_range_chainInclusion_iff] at hc; push Not at hc; obtain ⟨s, hs, hnot⟩ := hc
  have hbot : μ (Simplex.toFace s) = ⊥ := by
    rw [← not_bot_lt_iff]
    exact fun hlt ↦
      hnot ((LFuzzySubcomplex.coe_mem_supportComplex_faces_iff (σ := Simplex.toFace s)).mpr hlt)
  rw [fuzzyChains_apply, eq_bot_iff]; exact (iInf₂_le s hs).trans hbot.le

/-- For any subcomplex `h : Δ' ≤ Δ`, `fuzzyChains (μ.restrict h) D d` equals the preimage of
`fuzzyChains μ D d` along `chainInclusion h D d`. -/
theorem fuzzyChains_restrict {Δ' : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyChains (μ.restrict h) D d = (fuzzyChains μ D d).comap (chainInclusion h D d) := by
  ext c'
  rw [LFuzzySubmodule.comap_apply, fuzzyChains_apply, fuzzyChains_apply, support_chainInclusion]
  refine le_antisymm
    (le_iInf₂ fun s hs ↦ by obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs; exact iInf₂_le s' hs')
    (le_iInf₂ fun s' hs' ↦
      iInf₂_le (Simplex.mapLe h s') (Finset.mem_map.mpr ⟨s', hs', rfl⟩))

/-- Pullback identity `κ'_d = κ_d|_{C'_d}` on `μ.supportComplex`. -/
theorem fuzzyChains_restrictToSupport (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyChains μ.restrictToSupport D d =
      (fuzzyChains μ D d).comap (chainInclusion μ.supportComplex_le D d) :=
  fuzzyChains_restrict μ.supportComplex_le μ D d

end UnorderedChains

section CyclesAndBoundaries

variable {V L : Type*} [LinearOrder V] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V}

/-- The $L$-fuzzy submodule `ζ_d = κ_d ∩ ∂_d⁻¹({0}_⊤)` of $d$-cycles of `μ`. -/
noncomputable def fuzzyCycles (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    LFuzzySubmodule D (ChainModule Δ D d) L :=
  fuzzyChains μ D d ⊓
    (⊥ : LFuzzySubmodule D (ChainModule Δ D (d - 1)) L).comap (boundaryMap Δ D d)

lemma fuzzyCycles_def (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyCycles μ D d =
      fuzzyChains μ D d ⊓
        (⊥ : LFuzzySubmodule D (ChainModule Δ D (d - 1)) L).comap (boundaryMap Δ D d) := rfl

theorem comap_bot_boundaryMap_eq_ofSubmodule (D : Type*) [CommRing D] (d : ℤ) :
    (⊥ : LFuzzySubmodule D (ChainModule Δ D (d - 1)) L).comap (boundaryMap Δ D d) =
      LFuzzySubmodule.ofSubmodule (cycleSubmodule Δ D d) := by
  ext c; by_cases hc : c ∈ cycleSubmodule Δ D d
  · rw [LFuzzySubmodule.comap_apply, mem_cycleSubmodule_iff.mp hc, LFuzzySubmodule.map_zero,
      LFuzzySubmodule.ofSubmodule_apply_of_mem hc]
  · rw [LFuzzySubmodule.comap_apply,
      LFuzzySubmodule.bot_apply_of_ne_zero (mt mem_cycleSubmodule_iff.mpr hc),
      LFuzzySubmodule.ofSubmodule_apply_of_notMem hc]

/-- Equivalent characterization `ζ_d = κ_d ⊓ (Z_d)_⊤` as `LFuzzySubmodule`s. -/
theorem fuzzyCycles_eq_inf_ofSubmodule (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : fuzzyCycles μ D d =
      fuzzyChains μ D d ⊓ LFuzzySubmodule.ofSubmodule (cycleSubmodule Δ D d) := by
  rw [fuzzyCycles_def, comap_bot_boundaryMap_eq_ofSubmodule]

/-- Underlying $L$-fuzzy subset identity `ζ_d = κ_d ⊓ crispIndicator Z_d ⊤`. -/
theorem fuzzyCycles_toLFuzzySet_eq_inf_crispIndicator (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) :
    (fuzzyCycles μ D d).toLFuzzySet =
      (fuzzyChains μ D d).toLFuzzySet ⊓
        crispIndicator (cycleSubmodule Δ D d : Set (ChainModule Δ D d)) ⊤ := by
  rw [fuzzyCycles_eq_inf_ofSubmodule, LFuzzySubmodule.toLFuzzySet_inf,
    LFuzzySubmodule.toLFuzzySet_ofSubmodule]

/-- The $L$-fuzzy submodule `β_d = κ_d ∩ ∂_{d+1}(κ_{d+1})` of $d$-boundaries of `μ`. -/
noncomputable def fuzzyBoundaries (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    LFuzzySubmodule D (ChainModule Δ D d) L :=
  fuzzyChains μ D d ⊓ (fuzzyChains μ D (d + 1)).map (boundaryNext Δ D d)

lemma fuzzyBoundaries_def (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyBoundaries μ D d =
      fuzzyChains μ D d ⊓ (fuzzyChains μ D (d + 1)).map (boundaryNext Δ D d) := rfl

/-- `boundaryMap` is a homomorphism of $L$-fuzzy chain submodules `κ_d → κ_{d-1}`. -/
noncomputable def fuzzyBoundaryMap (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    LFuzzyLinearMap (fuzzyChains μ D d) (fuzzyChains μ D (d - 1)) where
  toLinearMap := boundaryMap Δ D d
  le_map_apply' c := by
    by_cases hd : 0 < d
    · rw [fuzzyChains_apply, fuzzyChains_apply]; refine le_iInf₂ fun t ht ↦ ?_
      have hc : boundaryMap Δ D d c =
          ∑ s ∈ c.support, c s • boundaryMap Δ D d (Finsupp.single s 1) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        rw [Finsupp.sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : Finsupp.single s (c s) = c s • Finsupp.single s (1 : D) := by simp
        rw [hs, map_smul]
      have hne : (∑ s ∈ c.support, c s • boundaryMap Δ D d (Finsupp.single s 1)) t ≠ 0 := by
        rw [← hc]; exact Finsupp.mem_support_iff.mp ht
      rw [Finsupp.finsetSum_apply] at hne
      obtain ⟨s, hs, hst⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Finsupp.smul_apply, boundaryMap_single_one Δ D hd s, Finsupp.finsetSum_apply] at hst
      have hsum_ne : (∑ j : Fin (d.toNat + 1),
          ((-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) (1 : D)) t) ≠ 0 :=
        fun hz ↦ hst (by rw [hz, smul_zero])
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have htj : t = simplexFace hd s j := by
        by_contra hne_t
        have hzero : ((-1 : D) ^ (j : ℕ) • Finsupp.single (simplexFace hd s j) (1 : D)) t = 0 := by
          rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne_t, smul_zero]
        exact hj hzero
      have hsub : (Simplex.toFace t : Finset V) ⊆ (Simplex.toFace s : Finset V) := by
        rw [Simplex.coe_toFace, Simplex.coe_toFace, htj]; exact simplexFace_subset hd s j
      exact (iInf₂_le s hs).trans (μ.antitone_faces hsub)
    · rw [boundaryMap_of_nonpos Δ D (not_lt.mp hd), LinearMap.zero_apply,
        LFuzzySubmodule.map_zero]; exact le_top

/-- `boundaryNext` is a homomorphism of $L$-fuzzy chain submodules `κ_{d+1} → κ_d`. -/
noncomputable def fuzzyBoundaryNext (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    LFuzzyLinearMap (fuzzyChains μ D (d + 1)) (fuzzyChains μ D d) where
  toLinearMap := boundaryNext Δ D d
  le_map_apply' c := by
    refine ((fuzzyBoundaryMap μ D (d + 1)).le_map_apply c).trans ?_
    rw [boundaryNext_def, LinearMap.comp_apply, LinearEquiv.coe_coe, fuzzyChains_apply,
      fuzzyChains_apply]
    refine le_iInf₂ fun s hs ↦ ?_
    let s' : Simplex Δ (d + 1 - 1) := (Simplex.castEquiv (add_sub_cancel_right d 1)).symm s
    have hs' : s' ∈ (boundaryMap Δ D (d + 1) c).support := by
      rw [Finsupp.mem_support_iff]
      have hval : (chainDegreeCast Δ D (add_sub_cancel_right d 1)
          (boundaryMap Δ D (d + 1) c)) s = (boundaryMap Δ D (d + 1) c) s' :=
        DFunLike.congr_fun
          (Finsupp.domLCongr_apply (Simplex.castEquiv (add_sub_cancel_right d 1))
            (boundaryMap Δ D (d + 1) c)) s
      exact hval ▸ Finsupp.mem_support_iff.mp hs
    exact iInf₂_le s' hs'

@[simp, grind =] theorem fuzzyCycles_apply_of_mem (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) {z : ChainModule Δ D d} (hz : z ∈ cycleSubmodule Δ D d) :
    fuzzyCycles μ D d z = fuzzyChains μ D d z := by
  rw [fuzzyCycles_eq_inf_ofSubmodule, LFuzzySubmodule.inf_apply,
    LFuzzySubmodule.ofSubmodule_apply_of_mem hz, inf_top_eq]

@[simp, grind =] theorem fuzzyCycles_apply_of_notMem (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) {c : ChainModule Δ D d} (hc : c ∉ cycleSubmodule Δ D d) :
    fuzzyCycles μ D d c = ⊥ := by
  rw [fuzzyCycles_eq_inf_ofSubmodule, LFuzzySubmodule.inf_apply,
    LFuzzySubmodule.ofSubmodule_apply_of_notMem hc, inf_bot_eq]

@[simp, grind =] theorem fuzzyBoundaries_apply_of_notMem (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) {c : ChainModule Δ D d} (hc : c ∉ boundarySubmodule Δ D d) :
    fuzzyBoundaries μ D d c = ⊥ := by
  rw [fuzzyBoundaries_def, LFuzzySubmodule.inf_apply, LFuzzySubmodule.map_apply_eq_biSup]
  have hbot : (⨆ (a : ChainModule Δ D (d + 1)) (_ : boundaryNext Δ D d a = c),
      fuzzyChains μ D (d + 1) a) = ⊥ := by
    rw [iSup_eq_bot]; intro a; rw [iSup_eq_bot]; intro ha; exact (hc ⟨a, ha⟩).elim
  rw [hbot, inf_bot_eq]

/-- Support inclusion `ζ_d^* ⊆ Z_d`. -/
theorem fuzzySupport_fuzzyCycles_subset (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : fuzzySupport (fuzzyCycles μ D d).toLFuzzySet ⊆
      (cycleSubmodule Δ D d : Set (ChainModule Δ D d)) := by
  intro c hc; by_contra hnot
  rw [mem_fuzzySupport_iff, fuzzyCycles_apply_of_notMem μ D d hnot] at hc; exact lt_irrefl ⊥ hc

/-- Support inclusion `β_d^* ⊆ B_d`. -/
theorem fuzzySupport_fuzzyBoundaries_subset (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : fuzzySupport (fuzzyBoundaries μ D d).toLFuzzySet ⊆
      (boundarySubmodule Δ D d : Set (ChainModule Δ D d)) := by
  intro c hc; by_contra hnot
  rw [mem_fuzzySupport_iff, fuzzyBoundaries_apply_of_notMem μ D d hnot] at hc; exact lt_irrefl ⊥ hc

theorem supportSpan_fuzzyCycles_le (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    (fuzzyCycles μ D d).supportSpan ≤ cycleSubmodule Δ D d :=
  Submodule.span_le.mpr (fuzzySupport_fuzzyCycles_subset μ D d)

theorem supportSpan_fuzzyBoundaries_le (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : (fuzzyBoundaries μ D d).supportSpan ≤ boundarySubmodule Δ D d :=
  Submodule.span_le.mpr (fuzzySupport_fuzzyBoundaries_subset μ D d)

/-- Inclusion `ζ_d ≤ κ_d` of $L$-fuzzy cycles into $L$-fuzzy chains. -/
theorem fuzzyCycles_le_fuzzyChains (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyCycles μ D d ≤ fuzzyChains μ D d := inf_le_left

/-- Inclusion `β_d ≤ ζ_d` of $L$-fuzzy boundaries into $L$-fuzzy cycles. -/
theorem fuzzyBoundaries_le_fuzzyCycles (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : fuzzyBoundaries μ D d ≤ fuzzyCycles μ D d := by
  intro c; by_cases hc : c ∈ boundarySubmodule Δ D d
  · rw [fuzzyCycles_apply_of_mem μ D d (boundarySubmodule_le_cycleSubmodule Δ D d hc),
      fuzzyBoundaries_def]; exact inf_le_left
  · rw [fuzzyBoundaries_apply_of_notMem μ D d hc]; exact bot_le

/-- Under full support `μ.supportComplex = Δ` and `InfPrime (⊥ : L)`, `ζ_d^* = Z_d`. -/
theorem fuzzySupport_fuzzyCycles_eq (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzySupport (fuzzyCycles μ D d).toLFuzzySet =
      (cycleSubmodule Δ D d : Set (ChainModule Δ D d)) := by
  refine Set.Subset.antisymm (fuzzySupport_fuzzyCycles_subset μ D d) fun z hz ↦ ?_
  rw [mem_fuzzySupport_iff, fuzzyCycles_apply_of_mem μ D d hz]
  have huniv := fuzzySupport_fuzzyChains_eq_univ μ D d hfull h0
  have hmem : z ∈ fuzzySupport (fuzzyChains μ D d).toLFuzzySet := by rw [huniv]; trivial
  exact mem_fuzzySupport_iff.mp hmem

/-- Under full support `μ.supportComplex = Δ` and `InfPrime (⊥ : L)`, `⟨ζ_d^*⟩ = Z_d`. -/
theorem supportSpan_fuzzyCycles_eq (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    (fuzzyCycles μ D d).supportSpan = cycleSubmodule Δ D d := by
  rw [LFuzzySubmodule.supportSpan_def, fuzzySupport_fuzzyCycles_eq μ D d hfull h0,
    Submodule.span_eq]

/-- Under full support `μ.supportComplex = Δ` and `InfPrime (⊥ : L)`, `β_d^* = B_d`. -/
theorem fuzzySupport_fuzzyBoundaries_eq (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzySupport (fuzzyBoundaries μ D d).toLFuzzySet =
      (boundarySubmodule Δ D d : Set (ChainModule Δ D d)) := by
  obtain ⟨_, hprime⟩ := infPrime_bot_iff.mp h0
  refine Set.Subset.antisymm (fuzzySupport_fuzzyBoundaries_subset μ D d) ?_
  rintro b ⟨a, rfl⟩
  rw [mem_fuzzySupport_iff, fuzzyBoundaries_def, LFuzzySubmodule.inf_apply, bot_lt_iff_ne_bot]
  have hb_pos : ⊥ < fuzzyChains μ D d (boundaryNext Δ D d a) := by
    have huniv := fuzzySupport_fuzzyChains_eq_univ μ D d hfull h0
    have hmem : boundaryNext Δ D d a ∈ fuzzySupport (fuzzyChains μ D d).toLFuzzySet := by
      rw [huniv]; trivial
    exact mem_fuzzySupport_iff.mp hmem
  have ha_pos : ⊥ < fuzzyChains μ D (d + 1) a := by
    have huniv := fuzzySupport_fuzzyChains_eq_univ μ D (d + 1) hfull h0
    have hmem : a ∈ fuzzySupport (fuzzyChains μ D (d + 1)).toLFuzzySet := by rw [huniv]; trivial
    exact mem_fuzzySupport_iff.mp hmem
  have hmap_pos : ⊥ < (fuzzyChains μ D (d + 1)).map (boundaryNext Δ D d)
      (boundaryNext Δ D d a) := by
    rw [LFuzzySubmodule.map_apply_eq_biSup]
    exact ha_pos.trans_le (le_iSup_of_le a (le_iSup_of_le rfl le_rfl))
  intro heq; rcases hprime _ _ heq with h₁ | h₂
  · exact (bot_lt_iff_ne_bot.mp hb_pos) h₁
  · exact (bot_lt_iff_ne_bot.mp hmap_pos) h₂

/-- Under full support `μ.supportComplex = Δ` and `InfPrime (⊥ : L)`, `⟨β_d^*⟩ = B_d`. -/
theorem supportSpan_fuzzyBoundaries_eq (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    (fuzzyBoundaries μ D d).supportSpan = boundarySubmodule Δ D d := by
  rw [LFuzzySubmodule.supportSpan_def, fuzzySupport_fuzzyBoundaries_eq μ D d hfull h0,
    Submodule.span_eq]

end CyclesAndBoundaries

end FuzzyChainSubmodules

/-! ### $L$-Fuzzy Simplicial Homology and Support-Complex Invariance -/

section FuzzyHomologyAndSupportInvariance

lemma supportSpan_eq_map_of_comap_of_eq_bot {D M' M L : Type*} [Ring D]
    [AddCommGroup M'] [AddCommGroup M] [Module D M'] [Module D M] [CompletelyDistribLattice L]
    {f : M' →ₗ[D] M} {ξ' : LFuzzySubmodule D M' L} {ξ : LFuzzySubmodule D M L}
    (hcomap : ξ' = ξ.comap f) (hbot : ∀ m : M, m ∉ LinearMap.range f → ξ m = ⊥) :
    ξ.supportSpan = ξ'.supportSpan.map f := by
  rw [LFuzzySubmodule.supportSpan_def, LFuzzySubmodule.supportSpan_def, Submodule.map_span]
  congr 1; ext m; simp only [mem_fuzzySupport_iff, Set.mem_image]
  refine ⟨fun hpos ↦ ?_, fun ⟨m', hpos, hm'⟩ ↦ hm' ▸ by
    rwa [hcomap, LFuzzySubmodule.comap_apply] at hpos⟩
  have hmem : m ∈ LinearMap.range f := by
    by_contra hnot
    rw [hbot m hnot] at hpos
    exact lt_irrefl ⊥ hpos
  obtain ⟨m', rfl⟩ := hmem; exact ⟨m', by rwa [hcomap, LFuzzySubmodule.comap_apply], rfl⟩

/-- General quotient isomorphism `ν'.quotient μ' ≃ ν.quotient μ` induced by an injective linear map
`f : M' →ₗ[D] M` when `ν' = ν.comap f`, `μ' = μ.comap f`, and `ν, μ` vanish outside
`LinearMap.range f`. -/
noncomputable def quotientEquivOfComapInjective {D M' M L : Type*} [Ring D]
    [AddCommGroup M'] [AddCommGroup M] [Module D M'] [Module D M] [CompletelyDistribLattice L]
    {f : M' →ₗ[D] M} (hf : Function.Injective f) {ν' μ' : LFuzzySubmodule D M' L}
    {ν μ : LFuzzySubmodule D M L} (hν : ν' = ν.comap f)
    (hν_bot : ∀ m : M, m ∉ LinearMap.range f → ν m = ⊥) (hμ : μ' = μ.comap f)
    (hμ_bot : ∀ m : M, m ∉ LinearMap.range f → μ m = ⊥) :
    LFuzzyLinearEquiv (ν'.quotient μ') (ν.quotient μ) := by
  have hspan_ν := supportSpan_eq_map_of_comap_of_eq_bot hν hν_bot
  have hspan_μ := supportSpan_eq_map_of_comap_of_eq_bot hμ hμ_bot
  let eMap : ν'.supportSpan ≃ₗ[D] ν'.supportSpan.map f :=
    LinearEquiv.ofBijective (f.submoduleMap ν'.supportSpan) ⟨by
      intro x y hxy; exact Subtype.ext (hf (congrArg Subtype.val hxy)), by
      rintro ⟨y, hy⟩; obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩
  let eZ : ν'.supportSpan ≃ₗ[D] ν.supportSpan := eMap.trans (LinearEquiv.ofEq _ _ hspan_ν.symm)
  have heZ_val : ∀ x : ν'.supportSpan, (eZ x : M) = f x.1 := fun _ ↦ rfl
  let eQ : LFuzzyQuotientCarrier ν' μ' ≃ₗ[D] LFuzzyQuotientCarrier ν μ :=
    Submodule.Quotient.equiv (μ'.supportSpan.comap ν'.supportSpan.subtype)
      (μ.supportSpan.comap ν.supportSpan.subtype) eZ (by
        ext y; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hy ↦ ⟨eZ.symm y, ?_, eZ.apply_symm_apply y⟩⟩
        · rw [← heq]
          change (eZ x : M) ∈ μ.supportSpan
          rw [heZ_val x, hspan_μ]; exact Submodule.mem_map_of_mem hx
        · have hy_val : (eZ (eZ.symm y) : M) ∈ μ.supportSpan := by
            simpa only [eZ.apply_symm_apply] using hy
          rw [heZ_val, hspan_μ, Submodule.mem_map] at hy_val
          obtain ⟨w, hw, hfw⟩ := hy_val; exact hf hfw ▸ hw)
  refine ⟨eQ, fun q' ↦ ?_⟩
  obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  have heQ_mk : eQ (Submodule.Quotient.mk z') = Submodule.Quotient.mk (eZ z') := rfl
  change ν'.quotient μ' (Submodule.Quotient.mk z') = ν.quotient μ (eQ (Submodule.Quotient.mk z'))
  rw [heQ_mk, LFuzzySubmodule.quotient_mk_apply_subtype, LFuzzySubmodule.quotient_mk_apply_subtype]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w' ↦ iSup_le fun hw' ↦ ?_
    have hdiff : (eZ w' : M) - (eZ z' : M) ∈ μ.supportSpan := by
      rw [heZ_val w', heZ_val z', ← map_sub, hspan_μ]; exact Submodule.mem_map_of_mem hw'
    have hgrade : ν'.toLFuzzySet.memGrade w'.1 = ν.toLFuzzySet.memGrade (eZ w').1 := by
      have hc := congrArg (fun ξ : LFuzzySubmodule D M' L ↦ ξ w'.1) hν
      simpa only [LFuzzySubmodule.comap_apply, heZ_val w'] using hc
    rw [hgrade]; exact le_iSup_of_le (eZ w') (le_iSup_of_le hdiff le_rfl)
  · refine iSup_le fun w ↦ iSup_le fun hw ↦ ?_
    let w' : ν'.supportSpan := eZ.symm w
    have hw_eq : eZ w' = w := eZ.apply_symm_apply w
    have hdiff' : (w' : M') - (z' : M') ∈ μ'.supportSpan := by
      rw [← hw_eq, heZ_val w', heZ_val z', ← map_sub, hspan_μ, Submodule.mem_map] at hw
      obtain ⟨u, hu, hfu⟩ := hw; exact hf hfu ▸ hu
    have hgrade : ν.toLFuzzySet.memGrade w.1 = ν'.toLFuzzySet.memGrade w'.1 := by
      rw [← hw_eq, heZ_val w']
      have hc := congrArg (fun ξ : LFuzzySubmodule D M' L ↦ ξ w'.1) hν
      simpa only [LFuzzySubmodule.comap_apply] using hc.symm
    rw [hgrade]; exact le_iSup_of_le w' (le_iSup_of_le hdiff' le_rfl)

variable {V L : Type*} [LinearOrder V] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V}

/-- The $L$-fuzzy $d$-homology `η_d = ζ_d / β_d` of `μ : LFuzzySubcomplex Δ L` with coefficients
in `D`, realized on `LFuzzyQuotientCarrier (fuzzyCycles μ D d) (fuzzyBoundaries μ D d)`. -/
noncomputable def fuzzyHomology (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    LFuzzySubmodule D (LFuzzyQuotientCarrier (fuzzyCycles μ D d) (fuzzyBoundaries μ D d)) L :=
  (fuzzyCycles μ D d).quotient (fuzzyBoundaries μ D d)

lemma fuzzyHomology_def (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyHomology μ D d = (fuzzyCycles μ D d).quotient (fuzzyBoundaries μ D d) := rfl

theorem fuzzyCycles_eq_bot_of_notMem_range_chainInclusion (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) {c : ChainModule Δ D d}
    (hc : c ∉ LinearMap.range (chainInclusion μ.supportComplex_le D d)) :
    fuzzyCycles μ D d c = ⊥ :=
  le_bot_iff.mp ((fuzzyCycles_le_fuzzyChains μ D d c).trans
    (fuzzyChains_eq_bot_of_notMem_range_chainInclusion μ D d hc).le)

theorem fuzzyBoundaries_eq_bot_of_notMem_range_chainInclusion (μ : LFuzzySubcomplex Δ L)
    (D : Type*) [CommRing D] (d : ℤ) {c : ChainModule Δ D d}
    (hc : c ∉ LinearMap.range (chainInclusion μ.supportComplex_le D d)) :
    fuzzyBoundaries μ D d c = ⊥ :=
  le_bot_iff.mp (((fuzzyBoundaries_le_fuzzyCycles μ D d c).trans
    (fuzzyCycles_le_fuzzyChains μ D d c)).trans
    (fuzzyChains_eq_bot_of_notMem_range_chainInclusion μ D d hc).le)

/-- For any subcomplex `h : Δ' ≤ Δ`, `fuzzyCycles (μ.restrict h) D d` equals the preimage of
`fuzzyCycles μ D d` along `chainInclusion h D d`. -/
theorem fuzzyCycles_restrict {Δ' : PreAbstractSimplicialComplex V} (h : Δ' ≤ Δ)
    (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyCycles (μ.restrict h) D d = (fuzzyCycles μ D d).comap (chainInclusion h D d) := by
  ext c'; rw [LFuzzySubmodule.comap_apply]; by_cases hc' : c' ∈ cycleSubmodule Δ' D d
  · have hc : chainInclusion h D d c' ∈ cycleSubmodule Δ D d :=
      (chainInclusion_mem_cycleSubmodule_iff h D d c').mpr hc'
    rw [fuzzyCycles_apply_of_mem _ D d hc', fuzzyCycles_apply_of_mem _ D d hc]
    exact congrArg (fun ν : LFuzzySubmodule D _ L ↦ ν c') (fuzzyChains_restrict h μ D d)
  · have hc : chainInclusion h D d c' ∉ cycleSubmodule Δ D d :=
      mt (chainInclusion_mem_cycleSubmodule_iff h D d c').mp hc'
    rw [fuzzyCycles_apply_of_notMem _ D d hc', fuzzyCycles_apply_of_notMem _ D d hc]

/-- Pullback identity `ζ'_d = ζ_d|_{C'_d}` on `μ.supportComplex`. -/
theorem fuzzyCycles_restrictToSupport (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ) :
    fuzzyCycles μ.restrictToSupport D d =
      (fuzzyCycles μ D d).comap (chainInclusion μ.supportComplex_le D d) :=
  fuzzyCycles_restrict μ.supportComplex_le μ D d

/-- Pullback identity `β'_d = β_d|_{C'_d}` on `μ.supportComplex` (without any meet-primality
assumption). -/
theorem fuzzyBoundaries_restrictToSupport (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : fuzzyBoundaries μ.restrictToSupport D d =
      (fuzzyBoundaries μ D d).comap (chainInclusion μ.supportComplex_le D d) := by
  let hle := μ.supportComplex_le; ext c'
  rw [LFuzzySubmodule.comap_apply, fuzzyBoundaries_def, fuzzyBoundaries_def,
    LFuzzySubmodule.inf_apply, LFuzzySubmodule.inf_apply]
  have hκ : fuzzyChains μ.restrictToSupport D d c' =
      fuzzyChains μ D d (chainInclusion hle D d c') :=
    congrArg (fun ν : LFuzzySubmodule D _ L ↦ ν c') (fuzzyChains_restrictToSupport μ D d)
  rw [hκ]; congr 1; rw [LFuzzySubmodule.map_apply_eq_biSup, LFuzzySubmodule.map_apply_eq_biSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun a' ↦ iSup_le fun ha' ↦ ?_
    have hcomm : boundaryNext Δ D d (chainInclusion hle D (d + 1) a') =
        chainInclusion hle D d c' := by
      have hc := LinearMap.congr_fun (boundaryNext_comp_chainInclusion hle D d) a'
      simp only [LinearMap.coe_comp, Function.comp_apply] at hc; rw [hc, ha']
    have hval : fuzzyChains μ.restrictToSupport D (d + 1) a' =
        fuzzyChains μ D (d + 1) (chainInclusion hle D (d + 1) a') :=
      congrArg (fun ν : LFuzzySubmodule D _ L ↦ ν a') (fuzzyChains_restrictToSupport μ D (d + 1))
    rw [hval]; exact le_iSup_of_le (chainInclusion hle D (d + 1) a') (le_iSup_of_le hcomm le_rfl)
  · refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    by_cases hmem : a ∈ LinearMap.range (chainInclusion hle D (d + 1))
    · obtain ⟨a', rfl⟩ := hmem
      have hc := LinearMap.congr_fun (boundaryNext_comp_chainInclusion hle D d) a'
      simp only [LinearMap.coe_comp, Function.comp_apply] at hc
      have ha' : boundaryNext μ.supportComplex D d a' = c' :=
        chainInclusion_injective hle D d (hc.symm.trans ha)
      have hval : fuzzyChains μ.restrictToSupport D (d + 1) a' =
          fuzzyChains μ D (d + 1) (chainInclusion hle D (d + 1) a') :=
        congrArg (fun ν : LFuzzySubmodule D _ L ↦ ν a') (fuzzyChains_restrictToSupport μ D (d + 1))
      rw [← hval]; exact le_iSup_of_le a' (le_iSup_of_le ha' le_rfl)
    · rw [fuzzyChains_eq_bot_of_notMem_range_chainInclusion μ D (d + 1) hmem]; exact bot_le

/-- Support-span comparison `⟨ζ_d^*⟩ = (⟨(ζ'_d)^*⟩).map ι_d` for `μ' = μ.restrictToSupport`. -/
theorem supportSpan_fuzzyCycles_eq_map_restrictToSupport (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) :
    (fuzzyCycles μ D d).supportSpan =
      (fuzzyCycles μ.restrictToSupport D d).supportSpan.map
        (chainInclusion μ.supportComplex_le D d) :=
  supportSpan_eq_map_of_comap_of_eq_bot (fuzzyCycles_restrictToSupport μ D d)
    fun _ ↦ fuzzyCycles_eq_bot_of_notMem_range_chainInclusion μ D d

/-- Support-span comparison `⟨β_d^*⟩ = (⟨(β'_d)^*⟩).map ι_d` for `μ' = μ.restrictToSupport`. -/
theorem supportSpan_fuzzyBoundaries_eq_map_restrictToSupport (μ : LFuzzySubcomplex Δ L)
    (D : Type*) [CommRing D] (d : ℤ) :
    (fuzzyBoundaries μ D d).supportSpan =
      (fuzzyBoundaries μ.restrictToSupport D d).supportSpan.map
        (chainInclusion μ.supportComplex_le D d) :=
  supportSpan_eq_map_of_comap_of_eq_bot (fuzzyBoundaries_restrictToSupport μ D d)
    fun _ ↦ fuzzyBoundaries_eq_bot_of_notMem_range_chainInclusion μ D d

/-- Canonical isomorphism `η'_d ≃ η_d` of $L$-fuzzy $d$-homology submodules between
`μ.restrictToSupport` on `Δ' = μ.supportComplex` and `μ` on `Δ`, preserving every homology coset
and its $L$-fuzzy membership grade without requiring meet-primality of `⊥ : L`. -/
noncomputable def fuzzyHomologySupportEquiv (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) : LFuzzyLinearEquiv (fuzzyHomology μ.restrictToSupport D d) (fuzzyHomology μ D d) :=
  quotientEquivOfComapInjective (chainInclusion_injective μ.supportComplex_le D d)
    (fuzzyCycles_restrictToSupport μ D d)
    (fun _ ↦ fuzzyCycles_eq_bot_of_notMem_range_chainInclusion μ D d)
    (fuzzyBoundaries_restrictToSupport μ D d)
    (fun _ ↦ fuzzyBoundaries_eq_bot_of_notMem_range_chainInclusion μ D d)

end FuzzyHomologyAndSupportInvariance

/-! ### Full-Support Meet-Prime Realization on $H_d$, Crisp Generalization, and Value Sets -/

section FullSupportHomologyAndValueSets

section UnorderedValueSets

variable {V L : Type*} [CompletelyDistribLattice L] {Δ : PreAbstractSimplicialComplex V}

/-- Under `[Nontrivial D]` and `μ.supportComplex = Δ`, the non-zero value set
`fuzzyValueSet (fuzzySimplices μ D d) \ {⊥}` equals
`Set.range (fun s : Simplex Δ d ↦ μ (Simplex.toFace s))`. -/
theorem fuzzyValueSet_fuzzySimplices_diff_bot (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    [Nontrivial D] (d : ℤ) (hfull : μ.supportComplex = Δ) :
    fuzzyValueSet (fuzzySimplices μ D d) \ {⊥} =
      Set.range (fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) := by
  ext ℓ; simp only [Set.mem_sdiff, mem_fuzzyValueSet_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨c, rfl⟩, hne⟩
    by_cases hc : c ∈ Set.range (chainBasis Δ D d)
    · obtain ⟨s, rfl⟩ := hc; exact ⟨s, (fuzzySimplices_basis_eq μ D d s).symm⟩
    · exact (hne (fuzzySimplices_of_notMem_range μ D d hc)).elim
  · rintro ⟨s, rfl⟩
    have hpos : ⊥ < μ (Simplex.toFace s) := by
      rw [← LFuzzySubcomplex.coe_mem_supportComplex_faces_iff, hfull]; exact s.2.1
    exact ⟨⟨chainBasis Δ D d s, fuzzySimplices_basis_eq μ D d s⟩, hpos.ne'⟩

/-- For finite complexes `[Finite Δ.faces]` over `[Nontrivial D]` with `μ.supportComplex = Δ`,
`L(κ_d) = {sInf S | S ⊆ L(δ_d) \ {⊥}}`. -/
theorem fuzzyValueSet_fuzzyChains_eq [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] [Nontrivial D] (d : ℤ) (hfull : μ.supportComplex = Δ) :
    fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet =
      {ℓ : L | ∃ S ⊆ fuzzyValueSet (fuzzySimplices μ D d) \ {⊥}, sInf S = ℓ} := by
  rw [fuzzyValueSet_fuzzySimplices_diff_bot μ D d hfull]
  ext ℓ; simp only [mem_fuzzyValueSet_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) '' (c.support : Set (Simplex Δ d)),
      fun _ ⟨s, _, heq⟩ ↦ heq ▸ ⟨s, rfl⟩, ?_⟩
    rw [sInf_image, fuzzyChains_apply]; rfl
  · rintro ⟨S, hS, rfl⟩; classical
    let _ := Fintype.ofFinite (Simplex Δ d)
    let F : Finset (Simplex Δ d) := Finset.univ.filter fun s ↦ μ (Simplex.toFace s) ∈ S
    let c : ChainModule Δ D d := ∑ s ∈ F, Finsupp.single s (1 : D)
    have hsupp : c.support = F := by
      ext s; rw [Finsupp.mem_support_iff]
      change (∑ t ∈ F, Finsupp.single t (1 : D)) s ≠ 0 ↔ s ∈ F; rw [Finsupp.finsetSum_apply]
      by_cases hs : s ∈ F
      · rw [Finset.sum_eq_single s (fun t _ hts ↦ Finsupp.single_eq_of_ne (Ne.symm hts))
          (fun hnot ↦ (hnot hs).elim)]; simp [hs]
      · rw [Finset.sum_eq_zero fun t ht ↦
            Finsupp.single_eq_of_ne (fun hst : s = t ↦ hs (hst.symm ▸ ht))]
        simp [hs]
    refine ⟨c, ?_⟩; rw [fuzzyChains_apply, hsupp]
    refine le_antisymm (le_sInf fun x hx ↦ ?_)
      (le_iInf₂ fun s hs ↦ sInf_le (Finset.mem_filter.mp hs).2)
    obtain ⟨s, rfl⟩ := hS hx; exact iInf₂_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hx⟩)

/-- When `Δ` has finitely many faces, `fuzzyValueSet (fuzzySimplices μ D d)` is finite. -/
theorem finite_fuzzyValueSet_fuzzySimplices [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L)
    (D : Type*) [Semiring D] (d : ℤ) : (fuzzyValueSet (fuzzySimplices μ D d)).Finite := by
  refine ((Set.finite_range (fun s : Simplex Δ d ↦ μ (Simplex.toFace s))).powerset.image
    sSup).subset ?_
  rintro _ ⟨c, rfl⟩
  let S : Set L :=
    (fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) '' {s : Simplex Δ d | chainBasis Δ D d s = c}
  refine ⟨S, fun _ ⟨s, _, heq⟩ ↦ heq ▸ ⟨s, rfl⟩, le_antisymm ?_ ?_⟩
  · refine sSup_le ?_; rintro _ ⟨s, rfl, rfl⟩
    rw [fuzzySimplices_def, FuzzySet.LFuzzySet.iSup_apply]
    exact le_iSup_of_le s (fuzzySingleton_self (chainBasis Δ D d s) (μ (Simplex.toFace s))).ge
  · rw [fuzzySimplices_def, FuzzySet.LFuzzySet.iSup_apply]; refine iSup_le fun s ↦ ?_
    by_cases hs : chainBasis Δ D d s = c
    · subst hs; rw [fuzzySingleton_self]; exact le_sSup ⟨s, rfl, rfl⟩
    · rw [fuzzySingleton_of_ne _ (Ne.symm hs)]; exact bot_le

/-- When `Δ` has finitely many faces, `fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet` is finite. -/
theorem finite_fuzzyValueSet_fuzzyChains [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L)
    (D : Type*) [CommRing D] (d : ℤ) :
    (fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet).Finite := by
  refine ((Set.finite_range (fun s : Simplex Δ d ↦ μ (Simplex.toFace s))).powerset.image
    sInf).subset ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨(fun s : Simplex Δ d ↦ μ (Simplex.toFace s)) '' (c.support : Set (Simplex Δ d)),
    fun _ ⟨s, _, heq⟩ ↦ heq ▸ ⟨s, rfl⟩, ?_⟩
  rw [sInf_image, fuzzyChains_apply]; rfl

private lemma sInf_mem_of_finite_nonempty {L' : Type*} [CompleteLinearOrder L'] {S : Set L'}
    (hfin : S.Finite) (hne : S.Nonempty) : sInf S ∈ S := by
  classical
  have hFne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  suffices ∀ F : Finset L', F.Nonempty → sInf (F : Set L') ∈ (F : Set L') by
    simpa only [Set.Finite.coe_toFinset] using this hfin.toFinset hFne
  intro F; induction F using Finset.induction with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a F _ ih =>
    intro _; rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    · rw [Finset.coe_insert, sInf_insert]
      rcases le_total a (sInf (F : Set L')) with hle | hle
      · rw [inf_eq_left.mpr hle]; exact Set.mem_insert a _
      · rw [inf_eq_right.mpr hle]; exact Set.mem_insert_of_mem a (ih hF)

private lemma sSup_mem_of_finite_nonempty {L' : Type*} [CompleteLinearOrder L'] {S : Set L'}
    (hfin : S.Finite) (hne : S.Nonempty) : sSup S ∈ S := by
  classical
  have hFne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  suffices ∀ F : Finset L', F.Nonempty → sSup (F : Set L') ∈ (F : Set L') by
    simpa only [Set.Finite.coe_toFinset] using this hfin.toFinset hFne
  intro F; induction F using Finset.induction with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a F _ ih =>
    intro _; rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    · rw [Finset.coe_insert, sSup_insert]
      rcases le_total a (sSup (F : Set L')) with hle | hle
      · rw [sup_eq_right.mpr hle]; exact Set.mem_insert_of_mem a (ih hF)
      · rw [sup_eq_left.mpr hle]; exact Set.mem_insert a _

/-- Over a totally ordered completely distributive lattice (`[CompleteLinearOrder L']`) on a finite
complex with `μ.supportComplex = Δ`, `L(κ_d) = (L(δ_d) \ {⊥}) ∪ {⊤}`. -/
theorem fuzzyValueSet_fuzzyChains_of_completeLinearOrder {L' : Type*} [CompleteLinearOrder L']
    [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L') (D : Type*) [CommRing D] [Nontrivial D] (d : ℤ)
    (hfull : μ.supportComplex = Δ) :
    fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet =
      (fuzzyValueSet (fuzzySimplices μ D d) \ {⊥}) ∪ {⊤} := by
  rw [fuzzyValueSet_fuzzyChains_eq μ D d hfull]
  have hfin_δ : (fuzzyValueSet (fuzzySimplices μ D d) \ {⊥}).Finite :=
    (finite_fuzzyValueSet_fuzzySimplices μ D d).sdiff
  ext ℓ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; constructor
  · rintro ⟨S, hS, rfl⟩; rcases S.eq_empty_or_nonempty with rfl | hne
    · exact Or.inr sInf_empty
    · exact Or.inl (hS (sInf_mem_of_finite_nonempty (hfin_δ.subset hS) hne))
  · rintro (hℓ | rfl)
    · exact ⟨{ℓ}, Set.singleton_subset_iff.mpr hℓ, sInf_singleton⟩
    · exact ⟨∅, Set.empty_subset _, sInf_empty⟩

end UnorderedValueSets

section OrderedHomologyOnH

variable {V L : Type*} [LinearOrder V] [CompletelyDistribLattice L]
  {Δ : PreAbstractSimplicialComplex V}

/-- When `μ.supportComplex = Δ` and `⊥ : L` is meet-prime, `fuzzyHomology μ D d` transports
canonically to an $L$-fuzzy submodule `η_d ∈ ℱℳ(H_d, L)` on `HomologyModule Δ D d`. -/
noncomputable def fuzzyHomologyOnH (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D] (d : ℤ)
    (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    LFuzzySubmodule D (HomologyModule Δ D d) L :=
  (fuzzyCycles μ D d).quotientOfSupportSpanEq (fuzzyBoundaries μ D d)
    (supportSpan_fuzzyCycles_eq μ D d hfull h0)
    (supportSpan_fuzzyBoundaries_eq μ D d hfull h0)

/-- Canonical `LFuzzyLinearEquiv` identifying `fuzzyHomology μ D d` with
`fuzzyHomologyOnH μ D d hfull h0`. -/
noncomputable def fuzzyHomologyEquivOnH (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    LFuzzyLinearEquiv (fuzzyHomology μ D d) (fuzzyHomologyOnH μ D d hfull h0) :=
  (fuzzyCycles μ D d).quotientEquivOfEq (fuzzyBoundaries μ D d)
    (supportSpan_fuzzyCycles_eq μ D d hfull h0)
    (supportSpan_fuzzyBoundaries_eq μ D d hfull h0)

/-- Coset-join formula on `HomologyModule Δ D d` in terms of `fuzzyCycles`:
`η_d(q) = ⨆ (z : Z_d) (_ : [z] = q), ζ_d(z)`. -/
theorem fuzzyHomologyOnH_apply_eq_biSup_fuzzyCycles (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L))
    (q : HomologyModule Δ D d) :
    fuzzyHomologyOnH μ D d hfull h0 q =
      ⨆ (z : cycleSubmodule Δ D d) (_ : homologyMk Δ D d z = q), fuzzyCycles μ D d z :=
  LFuzzySubmodule.quotientOfSupportSpanEq_apply (fuzzyCycles μ D d) (fuzzyBoundaries μ D d)
    (supportSpan_fuzzyCycles_eq μ D d hfull h0)
    (supportSpan_fuzzyBoundaries_eq μ D d hfull h0) q

/-- Coset-join formula on `HomologyModule Δ D d` in terms of `fuzzyChains`:
`η_d(q) = ⨆ (z : Z_d) (_ : [z] = q), κ_d(z)`. -/
theorem fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L))
    (q : HomologyModule Δ D d) :
    fuzzyHomologyOnH μ D d hfull h0 q =
      ⨆ (z : cycleSubmodule Δ D d) (_ : homologyMk Δ D d z = q), fuzzyChains μ D d z := by
  rw [fuzzyHomologyOnH_apply_eq_biSup_fuzzyCycles]
  exact iSup_congr fun z ↦ iSup_congr fun _ ↦ fuzzyCycles_apply_of_mem μ D d z.2

/-- Ambient coset-join formula for `[h] = h + B_d` in terms of `fuzzyCycles`. -/
theorem fuzzyHomologyOnH_mk_apply_ambient_fuzzyCycles (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L))
    (h : cycleSubmodule Δ D d) :
    fuzzyHomologyOnH μ D d hfull h0 (homologyMk Δ D d h) =
      ⨆ (z : ChainModule Δ D d) (_ : z - (h : ChainModule Δ D d) ∈ boundarySubmodule Δ D d),
        fuzzyCycles μ D d z :=
  LFuzzySubmodule.quotientOfSupportSpanEq_mk_apply (fuzzyCycles μ D d) (fuzzyBoundaries μ D d)
    (supportSpan_fuzzyCycles_eq μ D d hfull h0)
    (supportSpan_fuzzyBoundaries_eq μ D d hfull h0)
    (boundarySubmodule_le_cycleSubmodule Δ D d) h

/-- Ambient coset-join formula for `[h] = h + B_d` in terms of `fuzzyChains`. -/
theorem fuzzyHomologyOnH_mk_apply_ambient_fuzzyChains (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L))
    (h : cycleSubmodule Δ D d) :
    fuzzyHomologyOnH μ D d hfull h0 (homologyMk Δ D d h) =
      ⨆ (z : ChainModule Δ D d) (_ : z - (h : ChainModule Δ D d) ∈ boundarySubmodule Δ D d),
        fuzzyChains μ D d z := by
  rw [fuzzyHomologyOnH_mk_apply_ambient_fuzzyCycles]
  refine iSup_congr fun z ↦ iSup_congr fun hz ↦ ?_
  have hz_mem : z ∈ cycleSubmodule Δ D d := by
    have hsum := (cycleSubmodule Δ D d).add_mem (boundarySubmodule_le_cycleSubmodule Δ D d hz) h.2
    simpa only [sub_add_cancel] using hsum
  exact fuzzyCycles_apply_of_mem μ D d hz_mem

/-- Under full support `μ.supportComplex = Δ` and `InfPrime (⊥ : L)`, the support of
`fuzzyHomologyOnH μ D d hfull h0` is the entire crisp homology module (`η_d^* = H_d`). -/
theorem fuzzySupport_fuzzyHomologyOnH_eq_univ (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzySupport (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet = Set.univ := by
  ext q; simp only [mem_fuzzySupport_iff, Set.mem_univ, iff_true]
  obtain ⟨z, rfl⟩ := homologyMk_surjective Δ D d q
  rw [fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains]
  have huniv := fuzzySupport_fuzzyChains_eq_univ μ D d hfull h0
  have hpos : ⊥ < fuzzyChains μ D d z := by
    have hmem : (z : ChainModule Δ D d) ∈ fuzzySupport (fuzzyChains μ D d).toLFuzzySet := by
      rw [huniv]; trivial
    exact mem_fuzzySupport_iff.mp hmem
  exact hpos.trans_le (le_iSup_of_le z (le_iSup_of_le rfl le_rfl))

/-- Crisp homology recovery over `Bool`: when `μ : LFuzzySubcomplex Δ Bool` has full support
`μ.supportComplex = Δ`, `fuzzyHomologyOnH` assigns `true` (`⊤`) to every homology class in `H_d`. -/
@[simp, grind =] theorem fuzzyHomologyOnH_bool_apply (μ : LFuzzySubcomplex Δ Bool) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (q : HomologyModule Δ D d) :
    fuzzyHomologyOnH μ D d hfull infPrime_bot_bool q = true := by
  have huniv := fuzzySupport_fuzzyHomologyOnH_eq_univ μ D d hfull infPrime_bot_bool
  have hpos : (⊥ : Bool) < fuzzyHomologyOnH μ D d hfull infPrime_bot_bool q := by
    have hmem : q ∈ fuzzySupport (fuzzyHomologyOnH μ D d hfull infPrime_bot_bool).toLFuzzySet := by
      rw [huniv]; trivial
    exact mem_fuzzySupport_iff.mp hmem
  cases hval : fuzzyHomologyOnH μ D d hfull infPrime_bot_bool q
  · rw [hval] at hpos; exact absurd hpos (lt_irrefl _)
  · rfl

/-- Over `Bool` with `μ.supportComplex = Δ`, `fuzzyHomologyOnH` equals `⊤` on `H_d`. -/
theorem fuzzyHomologyOnH_bool_eq_top (μ : LFuzzySubcomplex Δ Bool) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) :
    fuzzyHomologyOnH μ D d hfull infPrime_bot_bool = ⊤ := by
  ext q; exact fuzzyHomologyOnH_bool_apply μ D d hfull q

/-- Strengthened non-empty coset-join inclusion
`L(η_d) ⊆ {sSup S | S ⊆ L(κ_d) ∧ S.Nonempty}`. -/
theorem fuzzyValueSet_fuzzyHomologyOnH_subset_nonempty (μ : LFuzzySubcomplex Δ L) (D : Type*)
    [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzyValueSet (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet ⊆
      {ℓ : L | ∃ S ⊆ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet,
        S.Nonempty ∧ sSup S = ℓ} := by
  rintro _ ⟨q, rfl⟩
  let S : Set L := (fun z : cycleSubmodule Δ D d ↦ fuzzyChains μ D d z) ''
    {z : cycleSubmodule Δ D d | homologyMk Δ D d z = q}
  obtain ⟨z₀, hz₀⟩ := homologyMk_surjective Δ D d q
  refine ⟨S, fun _ ⟨z, _, heq⟩ ↦ heq ▸ ⟨z.1, rfl⟩, ⟨fuzzyChains μ D d z₀, ⟨z₀, hz₀, rfl⟩⟩, ?_⟩
  rw [sSup_image, fuzzyHomologyOnH_apply_eq_biSup_fuzzyChains]; rfl

/-- Join-closure inclusion `L(η_d) ⊆ {sSup S | S ⊆ L(κ_d)}`. -/
theorem fuzzyValueSet_fuzzyHomologyOnH_subset (μ : LFuzzySubcomplex Δ L) (D : Type*) [CommRing D]
    (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    fuzzyValueSet (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet ⊆
      {ℓ : L | ∃ S ⊆ fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet, sSup S = ℓ} :=
  fun _ hℓ ↦
    let ⟨S, hS, _, heq⟩ := fuzzyValueSet_fuzzyHomologyOnH_subset_nonempty μ D d hfull h0 hℓ
    ⟨S, hS, heq⟩

/-- When `Δ` has finitely many faces, `fuzzyValueSet (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet`
is finite. -/
theorem finite_fuzzyValueSet_fuzzyHomologyOnH [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L)
    (D : Type*) [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) (h0 : InfPrime (⊥ : L)) :
    (fuzzyValueSet (fuzzyHomologyOnH μ D d hfull h0).toLFuzzySet).Finite :=
  ((finite_fuzzyValueSet_fuzzyChains μ D d).powerset.image sSup).subset fun _ hℓ ↦
    let ⟨S, hS, heq⟩ := fuzzyValueSet_fuzzyHomologyOnH_subset μ D d hfull h0 hℓ
    ⟨S, hS, heq⟩

/-- Over a nontrivial complete linear order `[CompleteLinearOrder L'] [Nontrivial L']` on a finite
complex with `μ.supportComplex = Δ`, `L(η_d) ⊆ L(κ_d)`. -/
theorem fuzzyValueSet_fuzzyHomologyOnH_subset_of_completeLinearOrder {L' : Type*}
    [CompleteLinearOrder L'] [Nontrivial L'] [Finite Δ.faces] (μ : LFuzzySubcomplex Δ L')
    (D : Type*) [CommRing D] (d : ℤ) (hfull : μ.supportComplex = Δ) :
    fuzzyValueSet
        (fuzzyHomologyOnH μ D d hfull infPrime_bot_of_completeLinearOrder).toLFuzzySet ⊆
      fuzzyValueSet (fuzzyChains μ D d).toLFuzzySet := by
  intro ℓ hℓ
  obtain ⟨S, hS, hne, rfl⟩ :=
    fuzzyValueSet_fuzzyHomologyOnH_subset_nonempty μ D d hfull
      infPrime_bot_of_completeLinearOrder hℓ
  exact hS (sSup_mem_of_finite_nonempty ((finite_fuzzyValueSet_fuzzyChains μ D d).subset hS) hne)

end OrderedHomologyOnH

end FullSupportHomologyAndValueSets

/-! ### Benchmark Sanity Check: Bichromatic Edge $0$-Homology over `FreeDistribLattice (Fin 2)` -/

section BichromaticEdgeBenchmark

/-- The full $1$-simplex on two vertices `Fin 2` (`{0}`, `{1}`, and `{0, 1}`). -/
def bichromaticEdgeComplex : PreAbstractSimplicialComplex (Fin 2) :=
  (⊤ : AbstractSimplicialComplex (Fin 2)).toPreAbstractSimplicialComplex

instance instFiniteBichromaticEdgeFaces : Finite bichromaticEdgeComplex.faces :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- Chromatic `FreeDistribLattice (Fin 2)`-fuzzy subcomplex on `bichromaticEdgeComplex` assigning
`gen 0` to `{0}`, `gen 1` to `{1}`, and `gen 0 ⊓ gen 1` to `{0, 1}`. -/
abbrev bichromaticEdgeFuzzySubcomplex :
    LFuzzySubcomplex bichromaticEdgeComplex (FreeDistribLattice (Fin 2)) :=
  chromaticSubcomplex bichromaticEdgeComplex id

/-- Vertex $0$-simplex `{0}` of `bichromaticEdgeComplex`. -/
def bichromaticVertexZero : Simplex bichromaticEdgeComplex 0 :=
  ⟨{0}, Finset.singleton_nonempty 0, rfl⟩
/-- Vertex $0$-simplex `{1}` of `bichromaticEdgeComplex`. -/
def bichromaticVertexOne : Simplex bichromaticEdgeComplex 0 :=
  ⟨{1}, Finset.singleton_nonempty 1, rfl⟩
/-- Connecting $1$-simplex `{0, 1}` of `bichromaticEdgeComplex` in incoming degree `0 + 1`. -/
def bichromaticEdgeSimplex : Simplex bichromaticEdgeComplex (0 + 1) :=
  ⟨{0, 1}, ⟨0, by decide⟩, by decide⟩
/-- Crisp $0$-cycle `[0] ∈ Z_0(bichromaticEdgeComplex; ℤ)` generating $H_0$. -/
noncomputable def bichromaticVertexZeroCycle : cycleSubmodule bichromaticEdgeComplex ℤ 0 :=
  ⟨Finsupp.single bichromaticVertexZero 1, by simp⟩

/-- Over `ℤ` and `FreeDistribLattice (Fin 2)`, the $0$-homology class `[v_0]` of
`bichromaticEdgeFuzzySubcomplex` has exact membership grade `gen 0 ⊔ gen 1`, which strictly exceeds
both generator grades and lies outside `fuzzyValueSet (fuzzyChains _ ℤ 0).toLFuzzySet`. -/
theorem bichromaticEdgeZeroHomology_eq :
    fuzzyHomologyOnH bichromaticEdgeFuzzySubcomplex ℤ 0
        (supportComplex_chromaticSubcomplex bichromaticEdgeComplex id)
        (FreeDistribLattice.infPrime_bot (Fin 2))
        (homologyMk bichromaticEdgeComplex ℤ 0 bichromaticVertexZeroCycle) =
      FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 ∧
    FreeDistribLattice.gen (0 : Fin 2) ⊔ FreeDistribLattice.gen 1 ∉
      fuzzyValueSet (fuzzyChains bichromaticEdgeFuzzySubcomplex ℤ 0).toLFuzzySet := by
  let μ := bichromaticEdgeFuzzySubcomplex
  let g0 := FreeDistribLattice.gen (0 : Fin 2); let g1 := FreeDistribLattice.gen (1 : Fin 2)
  have hv0_grade : μ (Simplex.toFace bichromaticVertexZero) = g0 := by
    simp [μ, bichromaticEdgeFuzzySubcomplex, bichromaticVertexZero, Simplex.coe_toFace, g0]
  have hv1_grade : μ (Simplex.toFace bichromaticVertexOne) = g1 := by
    simp [μ, bichromaticEdgeFuzzySubcomplex, bichromaticVertexOne, Simplex.coe_toFace, g1]
  have hs0_cases : ∀ s : Simplex bichromaticEdgeComplex 0,
      s = bichromaticVertexZero ∨ s = bichromaticVertexOne := by
    intro s; obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (Simplex.card_nat s)
    fin_cases v <;> [exact Or.inl (Simplex.ext hv); exact Or.inr (Simplex.ext hv)]
  have hs1_eq : ∀ s : Simplex bichromaticEdgeComplex (0 + 1), s = bichromaticEdgeSimplex := by
    intro s; apply Simplex.ext
    have hcard : s.1.card = 2 := by have := s.2.2; omega
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    change s.1 = ({0, 1} : Finset (Fin 2)); rw [← huniv]; exact Finset.eq_univ_of_card s.1 hcard
  have hbdry_edge : boundaryNext bichromaticEdgeComplex ℤ 0
      (Finsupp.single bichromaticEdgeSimplex 1) =
      Finsupp.single bichromaticVertexOne 1 - Finsupp.single bichromaticVertexZero 1 := by
    have hd01 : (0 : ℤ) < 0 + 1 := by decide
    rw [boundaryNext_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      boundaryMap_single_one _ ℤ hd01 bichromaticEdgeSimplex, map_sum]
    change ∑ x : Fin 2, chainDegreeCast bichromaticEdgeComplex ℤ (add_sub_cancel_right 0 1)
      ((-1 : ℤ) ^ (x : ℕ) • Finsupp.single (simplexFace hd01 bichromaticEdgeSimplex x) 1) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
      map_neg, chainDegreeCast_single, ← sub_eq_add_neg]
    let emb :=
      ({0, 1} : Finset (Fin 2)).orderEmbOfFin (by decide : ({0, 1} : Finset (Fin 2)).card = 2)
    have hemb : ⇑emb = id := (Finset.orderEmbOfFin_unique (by decide)
      (fun i : Fin 2 ↦ by fin_cases i <;> decide) (fun _ _ h ↦ h)).symm
    congr 2 <;> apply Simplex.ext
    · change ({0, 1} : Finset (Fin 2)).erase (emb 0) = {1}
      rw [congrFun hemb 0]; decide
    · change ({0, 1} : Finset (Fin 2)).erase (emb 1) = {0}
      rw [congrFun hemb 1]; decide
  refine ⟨?_, ?_⟩
  · rw [fuzzyHomologyOnH_mk_apply_ambient_fuzzyChains]; refine le_antisymm ?_ ?_
    · refine iSup_le fun z ↦ iSup_le fun ⟨a, ha⟩ ↦ ?_
      let aug : ChainModule bichromaticEdgeComplex ℤ 0 →ₗ[ℤ] ℤ :=
        Finsupp.linearCombination ℤ (fun _ ↦ (1 : ℤ))
      have haug_bdry : aug (boundaryNext bichromaticEdgeComplex ℤ 0 a) = 0 := by
        have ha_eq : a = a bichromaticEdgeSimplex • Finsupp.single bichromaticEdgeSimplex 1 := by
          ext s; rw [hs1_eq s]; simp
        rw [ha_eq, map_smul, hbdry_edge, map_smul, map_sub]; simp [aug]
      have hz_ne : z ≠ 0 := by
        intro hz0; rw [hz0, zero_sub] at ha
        have h1 : aug bichromaticVertexZeroCycle.1 = 1 := by simp [aug, bichromaticVertexZeroCycle]
        have h0 : -aug bichromaticVertexZeroCycle.1 = 0 := by rw [← map_neg, ← ha, haug_bdry]
        omega
      obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hz_ne; rw [fuzzyChains_apply]
      rcases hs0_cases s with rfl | rfl
      · exact (iInf₂_le bichromaticVertexZero hs).trans (hv0_grade.le.trans le_sup_left)
      · exact (iInf₂_le bichromaticVertexOne hs).trans (hv1_grade.le.trans le_sup_right)
    · refine sup_le ?_ ?_
      · have hmem0 : (bichromaticVertexZeroCycle : ChainModule bichromaticEdgeComplex ℤ 0) -
            (bichromaticVertexZeroCycle : ChainModule bichromaticEdgeComplex ℤ 0) ∈
            boundarySubmodule bichromaticEdgeComplex ℤ 0 := by
          rw [sub_self]; exact (boundarySubmodule bichromaticEdgeComplex ℤ 0).zero_mem
        have hgrade0 : fuzzyChains μ ℤ 0 bichromaticVertexZeroCycle.1 = g0 := by
          change fuzzyChains μ ℤ 0 (Finsupp.single bichromaticVertexZero (1 : ℤ)) = g0
          rw [fuzzyChains_apply, Finsupp.support_single, Finset.iInf_singleton, hv0_grade]
          exact one_ne_zero
        exact hgrade0.symm.le.trans (le_iSup_of_le _ (le_iSup_of_le hmem0 le_rfl))
      · have hmem1 : Finsupp.single bichromaticVertexOne (1 : ℤ) -
            (bichromaticVertexZeroCycle : ChainModule bichromaticEdgeComplex ℤ 0) ∈
            boundarySubmodule bichromaticEdgeComplex ℤ 0 :=
          ⟨Finsupp.single bichromaticEdgeSimplex 1, hbdry_edge⟩
        have hgrade1 : fuzzyChains μ ℤ 0 (Finsupp.single bichromaticVertexOne (1 : ℤ)) = g1 := by
          rw [fuzzyChains_apply, Finsupp.support_single, Finset.iInf_singleton, hv1_grade]
          exact one_ne_zero
        exact hgrade1.symm.le.trans (le_iSup_of_le _ (le_iSup_of_le hmem1 le_rfl))
  · rw [fuzzyValueSet_fuzzyChains_eq μ ℤ 0
      (supportComplex_chromaticSubcomplex bichromaticEdgeComplex id),
      fuzzyValueSet_fuzzySimplices_diff_bot μ ℤ 0
        (supportComplex_chromaticSubcomplex bichromaticEdgeComplex id)]
    rintro ⟨S, hS, heq⟩
    have hsub : S ⊆ ({g0, g1} : Set (FreeDistribLattice (Fin 2))) := by
      intro x hx; obtain ⟨s, rfl⟩ := hS hx
      rcases hs0_cases s with rfl | rfl
      · exact Set.mem_insert_iff.mpr (Or.inl hv0_grade)
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hv1_grade)
    have hmem0 : OrderDual.toDual ({0} : Finset (Fin 2)) ∈ g0 ⊔ g1 := by simp [g0]
    have hmem1 : OrderDual.toDual ({1} : Finset (Fin 2)) ∈ g0 ⊔ g1 := by simp [g1]
    rw [← heq, FreeDistribLattice.mem_sInf_iff] at hmem0 hmem1
    by_cases hg0 : g0 ∈ S
    · have h := hmem1 g0 hg0; simp [g0] at h
    · by_cases hg1 : g1 ∈ S
      · have h := hmem0 g1 hg1; simp [g1] at h
      · have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          rcases hsub hx with rfl | rfl <;> [exact hg0 hx; exact hg1 hx]
        rw [hemp, sInf_empty] at heq
        have he : OrderDual.toDual (∅ : Finset (Fin 2)) ∈ (⊤ : FreeDistribLattice (Fin 2)) :=
          FreeDistribLattice.mem_top _
        rw [heq] at he; simp at he

end BichromaticEdgeBenchmark

end Papers.arxiv_2604_08166
