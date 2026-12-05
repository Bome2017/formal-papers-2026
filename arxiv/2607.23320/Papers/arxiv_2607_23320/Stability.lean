module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Adly, "Support profiles of
   full-capacity Pareto spectra of order three", arXiv:2607.23320 (arXiv:2607.23320v1),
   https://arxiv.org/abs/2607.23320. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2607_23320.Classification
public import Papers.arxiv_2607_23320.Realizations.Profile153
public import Papers.arxiv_2607_23320.Realizations.Profile243
public import Papers.arxiv_2607_23320.Realizations.Profile252

import PaperLib.FieldTheory.IsAlgClosed.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Open Regular Realizations, Zariski Separation, and Intrinsic Profiles (`arXiv:2607.23320v1`, §7)

Formalizes Section 7 of Samir Adly (`arXiv:2607.23320v1`) under standard Lean axioms:

- Full-capacity corollaries (`isFullCapacity_matrixA153`, `isFullCapacity_matrixA243`,
  `isFullCapacity_matrixA252Family`, `isFullCapacity_matrixA252`) and the regular Pareto capacity
  identity `regularParetoCapacity 3 = paretoCapacity 3 = 9`.
- **Proposition 7.1**: local persistence of regular full-capacity
  assigned profiles (`exists_open_nhds_same_detailedAssignedProfile`), open neighborhood persistence
  around `matrixA252Family s` without `1`-principal simplicity (Remark 7.2), and nonempty
  Euclidean-open sets of regular realizations for each classified detailed profile
  (`exists_open_regular_realization`).
- **Proposition 7.3** and Remark 7.4: explicit resultant
  polynomial `principalResultantPoly` over the `21` unordered pairs of distinct nonempty supports
  in `Fin 3`, principal Zariski-open and Euclidean-open dense set `principalSpectrumSepSet` on
  which distinct nonempty principal submatrices have disjoint complex spectra and every Pareto
  eigenvalue has a unique producing support, plus strictness inside spectrally separable matrices
  (`matrixA252Family_notMem_principalSpectrumSepSet`).
- **Theorem 7.5**: pairwise disjoint nonempty Euclidean-open sets
  `O p ⊆ Matrix (Fin 3) (Fin 3) ℝ` on which every matrix is full-capacity, has `9` regular Pareto
  eigenvalues, is spectrally separable, and has intrinsic detailed support profile `p`.

## Main declarations

- `Papers.arxiv_2607_23320.isFullCapacity_matrixA153`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixA243`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixA252Family`,
  `Papers.arxiv_2607_23320.isFullCapacity_matrixA252`
- `Papers.arxiv_2607_23320.regularParetoCapacity_three`,
  `Papers.arxiv_2607_23320.regularParetoCapacity_three_eq_paretoCapacity_three`
- `Papers.arxiv_2607_23320.exists_open_nhds_same_detailedAssignedProfile`,
  `Papers.arxiv_2607_23320.exists_open_nhds_matrixA252Family`,
  `Papers.arxiv_2607_23320.exists_open_regular_realization`
- `Papers.arxiv_2607_23320.distinctSupportPairs`,
  `Papers.arxiv_2607_23320.submatrixResultantPoly`,
  `Papers.arxiv_2607_23320.principalResultantPoly`,
  `Papers.arxiv_2607_23320.principalSpectrumSepSet`
- `Papers.arxiv_2607_23320.matrixA153_mem_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.matrixA243_mem_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.matrixA252Family_notMem_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.isOpen_zariski_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.isOpen_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.dense_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.disjoint_complex_spectrum_of_mem_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.isSpectrallySeparable_of_mem_principalSpectrumSepSet`,
  `Papers.arxiv_2607_23320.exists_zariski_open_euclidean_open_dense_spectrally_separable`
- `Papers.arxiv_2607_23320.exists_intrinsic_open_profile_sets`

## Source correspondence

- `support_profiles_ArXiv.tex:1829-1845`: `isFullCapacity_matrixA153`, `isFullCapacity_matrixA243`,
  `isFullCapacity_matrixA252Family`, `isFullCapacity_matrixA252`, `regularParetoCapacity_three`,
  `regularParetoCapacity_three_eq_paretoCapacity_three`.
-  (`support_profiles_ArXiv.tex:1875-1920`) and Remark 7.2
  (`1922-1936`): `exists_open_nhds_same_detailedAssignedProfile`,
  `exists_open_nhds_matrixA252Family`, `exists_open_regular_realization`.
-  (`support_profiles_ArXiv.tex:1958-2017`) and Remark 7.4
  (`2019-2032`): `distinctSupportPairs`, `submatrixResultantPoly`, `principalResultantPoly`,
  `principalSpectrumSepSet`, `matrixA153_mem_principalSpectrumSepSet`,
  `matrixA252Family_notMem_principalSpectrumSepSet`, `isOpen_zariski_principalSpectrumSepSet`,
  `isOpen_principalSpectrumSepSet`, `dense_principalSpectrumSepSet`,
  `disjoint_complex_spectrum_of_mem_principalSpectrumSepSet`,
  `isSpectrallySeparable_of_mem_principalSpectrumSepSet`,
  `exists_zariski_open_euclidean_open_dense_spectrally_separable`.
-  (`support_profiles_ArXiv.tex:2037-2078`):
  `exists_intrinsic_open_profile_sets`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23320

open Matrix Polynomial

/-! ### 1. Full-capacity realizations and regular Pareto capacity `c_3^{\mathrm{reg}} = 9` -/

/-- `matrixA153` is a full-capacity `3 × 3` real matrix (`|Π(A_{153})| = c_3 = 9`). -/
theorem isFullCapacity_matrixA153 : IsFullCapacity matrixA153 :=
  (isFullCapacity_three_iff _).mpr ncard_paretoSpectrum_matrixA153

/-- `matrixA243` is a full-capacity `3 × 3` real matrix (`|Π(A_{243})| = c_3 = 9`). -/
theorem isFullCapacity_matrixA243 : IsFullCapacity matrixA243 :=
  (isFullCapacity_three_iff _).mpr ncard_paretoSpectrum_matrixA243

/-- For every `s > 1 + √2`, `matrixA252Family s` is a full-capacity `3 × 3` real matrix. -/
theorem isFullCapacity_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    IsFullCapacity (matrixA252Family s) :=
  (isFullCapacity_three_iff _).mpr (ncard_paretoSpectrum_matrixA252Family hs)

/-- The integer realization `matrixA252` is a full-capacity `3 × 3` real matrix. -/
theorem isFullCapacity_matrixA252 : IsFullCapacity matrixA252 :=
  (isFullCapacity_three_iff _).mpr ncard_paretoSpectrum_matrixA252

/-- The regular Pareto capacity in order `3` equals `9` (`support_profiles_ArXiv.tex:1840`). -/
theorem regularParetoCapacity_three : regularParetoCapacity 3 = 9 :=
  le_antisymm
    ((regularParetoCapacity_le_paretoCapacity 3).trans_eq paretoCapacity_three)
    (ncard_regularParetoSpectrum_matrixA153 ▸
      ncard_regularParetoSpectrum_le_regularParetoCapacity matrixA153)

/-- Equality `c_3^{\mathrm{reg}} = c_3` of regular and unrestricted Pareto capacities in order `3`
(`support_profiles_ArXiv.tex:1840`). -/
theorem regularParetoCapacity_three_eq_paretoCapacity_three :
    regularParetoCapacity 3 = paretoCapacity 3 := by
  rw [regularParetoCapacity_three, paretoCapacity_three]

/-! ### 2. Open regular realizations (Proposition 7.1 and Remark 7.2) -/

private lemma regularlyProducesPareto_assigned_of_spectrallySeparable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hsep : IsSpectrallySeparable A)
    (hreg_eq : A.regularParetoSpectrum = A.paretoSpectrum) (τ : AssignedSupportMap A)
    (μ : A.paretoSpectrum) :
    A.RegularlyProducesPareto (τ μ) μ.1 := by
  have hmem_reg : μ.1 ∈ A.regularParetoSpectrum := by
    rw [hreg_eq]
    exact μ.2
  obtain ⟨K, hK_reg⟩ := A.isRegularParetoEigenvalue_iff.mp
    (A.mem_regularParetoSpectrum_iff.mp hmem_reg)
  obtain ⟨J₀, _, huniq⟩ := (isSpectrallySeparable_def A).mp hsep μ.1 μ.2
  have hτK : τ μ = K :=
    (huniq (τ μ) (τ.producesPareto μ)).trans (huniq K hK_reg.producesPareto).symm
  exact hτK ▸ hK_reg

/-- Local supportwise stability of full-capacity regular assigned profiles in order `3`
(core neighborhood argument of Proposition 7.1, `support_profiles_ArXiv.tex:1887-1920`): if `A` is
full-capacity and every Pareto eigenvalue `μ ∈ Π(A)` is regularly produced by its assigned support
`τ(μ)`, then `A` has an open neighborhood `V` on which every `B ∈ V` is full-capacity, satisfies
`B.regularParetoSpectrum = B.paretoSpectrum` with cardinality `9`, and admits an assigned support
map `τB` with the exact same detailed profile as `(A, τ)`. -/
theorem exists_open_nhds_same_detailedAssignedProfile {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsFullCapacity A) (τ : AssignedSupportMap A)
    (hreg : ∀ μ : A.paretoSpectrum, A.RegularlyProducesPareto (τ μ) μ.1) :
    ∃ V : Set (Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen V ∧ A ∈ V ∧
        ∀ B ∈ V, IsFullCapacity B ∧
          B.regularParetoSpectrum = B.paretoSpectrum ∧
          B.regularParetoSpectrum.ncard = 9 ∧
          ∃ τB : AssignedSupportMap B,
            detailedAssignedProfile B τB = detailedAssignedProfile A τ := by
  classical
  let _ : Fintype A.paretoSpectrum := A.finite_paretoSpectrum.fintype
  have hcardA : Fintype.card A.paretoSpectrum = 9 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (isFullCapacity_three_iff A).mp hA]
  choose V₀ ψ hV₀_open hAV₀ hψA hψ_cont hψ_reg using
    fun μ : A.paretoSpectrum ↦ A.exists_open_nhds_regularlyProducesPareto (hreg μ)
  let V₁ : Set (Matrix (Fin 3) (Fin 3) ℝ) := ⋂ μ : A.paretoSpectrum, V₀ μ
  have hV₁_open : IsOpen V₁ := isOpen_iInter_of_finite hV₀_open
  have hAV₁ : A ∈ V₁ := Set.mem_iInter.mpr hAV₀
  have hψ_on : ∀ μ : A.paretoSpectrum, ContinuousOn (ψ μ) V₁ :=
    fun μ ↦ (hψ_cont μ).mono (Set.iInter_subset V₀ μ)
  let PairIdx := {p : A.paretoSpectrum × A.paretoSpectrum // p.1 ≠ p.2}
  let W : PairIdx → Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    fun p ↦ V₁ ∩ (fun B ↦ ψ p.1.1 B - ψ p.1.2 B) ⁻¹' ({0}ᶜ : Set ℝ)
  have hW_open : ∀ p : PairIdx, IsOpen (W p) := fun p ↦
    ((hψ_on p.1.1).sub (hψ_on p.1.2)).isOpen_inter_preimage hV₁_open isOpen_compl_singleton
  have hAW : ∀ p : PairIdx, A ∈ W p := fun p ↦
    ⟨hAV₁, by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hψA, sub_eq_zero]
      exact fun h ↦ p.2 (Subtype.ext h)⟩
  let V : Set (Matrix (Fin 3) (Fin 3) ℝ) := V₁ ∩ ⋂ p : PairIdx, W p
  refine ⟨V, hV₁_open.inter (isOpen_iInter_of_finite hW_open),
    ⟨hAV₁, Set.mem_iInter.mpr hAW⟩, fun B ⟨hBV₁, hBW⟩ ↦ ?_⟩
  let valB : A.paretoSpectrum → ℝ := fun μ ↦ ψ μ B
  have hinjB : Function.Injective valB := by
    intro μ₁ μ₂ heq
    by_contra hne
    have hmemW : B ∈ W ⟨(μ₁, μ₂), hne⟩ := Set.mem_iInter.mp hBW ⟨(μ₁, μ₂), hne⟩
    exact hmemW.2 (sub_eq_zero.mpr heq)
  have hregB : ∀ μ : A.paretoSpectrum, B.RegularlyProducesPareto (τ μ) (valB μ) :=
    fun μ ↦ hψ_reg μ B (Set.mem_iInter.mp hBV₁ μ)
  have hrng_reg : Set.range valB ⊆ B.regularParetoSpectrum := by
    rintro _ ⟨μ, rfl⟩
    exact B.mem_regularParetoSpectrum_iff.mpr
      (B.isRegularParetoEigenvalue_iff.mpr ⟨τ μ, hregB μ⟩)
  have hrng_par : Set.range valB ⊆ B.paretoSpectrum :=
    hrng_reg.trans B.regularParetoSpectrum_subset_paretoSpectrum
  have hrng_ncard : (Set.range valB).ncard = 9 := by
    rw [Set.ncard_range_of_injective hinjB, Nat.card_eq_fintype_card, hcardA]
  have hB_le : B.paretoSpectrum.ncard ≤ (Set.range valB).ncard := by
    rw [hrng_ncard]
    exact (ncard_paretoSpectrum_le_paretoCapacity B).trans_eq paretoCapacity_three
  have hrng_eq : Set.range valB = B.paretoSpectrum :=
    Set.eq_of_subset_of_ncard_le hrng_par hB_le B.finite_paretoSpectrum
  have hreg_eq_par : B.regularParetoSpectrum = B.paretoSpectrum :=
    Set.Subset.antisymm B.regularParetoSpectrum_subset_paretoSpectrum (hrng_eq ▸ hrng_reg)
  have hB_ncard : B.paretoSpectrum.ncard = 9 := by rw [← hrng_eq, hrng_ncard]
  obtain ⟨-, -, τB, hτB_count⟩ := exists_assignedSupportMap_of_injective_family
    valB (fun μ ↦ τ μ) hinjB (fun μ ↦ (hregB μ).producesPareto) hrng_eq.symm.subset
  have hcount_eq : ∀ J : Finset (Fin 3), assignedCount B τB J = assignedCount A τ J := by
    intro J
    rw [hτB_count J, assignedCount_def]
    have hset : ({μ : A.paretoSpectrum | τ μ = J} : Set A.paretoSpectrum) =
        ↑(Finset.univ.filter fun μ : A.paretoSpectrum ↦ τ μ = J) := by
      ext μ; simp
    rw [hset, Set.ncard_coe_finset]
  refine ⟨(isFullCapacity_three_iff B).mpr hB_ncard, hreg_eq_par, hreg_eq_par.symm ▸ hB_ncard,
    τB, ?_⟩
  simp [detailedAssignedProfile_def, hcount_eq]

/-- Remark 7.2 (`support_profiles_ArXiv.tex:1922-1936`): although `matrixA252Family s` is not
`1`-principally simple (both `{0, 1}` and `Finset.univ` have eigenvalue `0`), its detailed assigned
profile `(1, 1, 0; 1, 2, 2; 2)` and `9` regular Pareto eigenvalues persist on an open Euclidean
neighborhood of `matrixA252Family s` for every `s > 1 + √2`. -/
theorem exists_open_nhds_matrixA252Family {s : ℝ} (hs : 1 + √2 < s) :
    ∃ V : Set (Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen V ∧ matrixA252Family s ∈ V ∧
        ∀ B ∈ V, IsFullCapacity B ∧
          B.regularParetoSpectrum = B.paretoSpectrum ∧
          B.regularParetoSpectrum.ncard = 9 ∧
          ∃ τ : AssignedSupportMap B, detailedAssignedProfile B τ = (1, 1, 0, 1, 2, 2, 2) := by
  obtain ⟨τ₀, hτ₀⟩ := exists_assignedSupportMap_matrixA252Family hs
  obtain ⟨V, hV_open, hAV, hVB⟩ := exists_open_nhds_same_detailedAssignedProfile
    (isFullCapacity_matrixA252Family hs) τ₀
    (regularlyProducesPareto_assigned_of_spectrallySeparable
      (isSpectrallySeparable_matrixA252Family hs)
      (regularParetoSpectrum_eq_paretoSpectrum_matrixA252Family hs) τ₀)
  refine ⟨V, hV_open, hAV, fun B hB ↦ ?_⟩
  obtain ⟨hfull, hreg_eq, hncard, τB, hprof⟩ := hVB B hB
  exact ⟨hfull, hreg_eq, hncard, τB, hprof.trans hτ₀⟩

/-- **Proposition 7.1** (, `support_profiles_ArXiv.tex:1875-1884`):
for each classified detailed profile `p ∈ classifiedDetailedProfiles`, there exists a nonempty
Euclidean-open set `V ⊆ Matrix (Fin 3) (Fin 3) ℝ` such that every matrix `B ∈ V` is full-capacity,
has `9` distinct regular Pareto eigenvalues (`B.regularParetoSpectrum = B.paretoSpectrum` and
`B.regularParetoSpectrum.ncard = 9`), and admits an assigned support map with detailed profile
`p`. -/
theorem exists_open_regular_realization {p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (hp : p ∈ classifiedDetailedProfiles) :
    ∃ V : Set (Matrix (Fin 3) (Fin 3) ℝ),
      IsOpen V ∧ V.Nonempty ∧
        ∀ B ∈ V, IsFullCapacity B ∧
          B.regularParetoSpectrum = B.paretoSpectrum ∧
          B.regularParetoSpectrum.ncard = 9 ∧
          ∃ τ : AssignedSupportMap B, detailedAssignedProfile B τ = p := by
  rw [classifiedDetailedProfiles_def] at hp
  rcases hp with rfl | rfl | rfl
  · obtain ⟨τ₀, hτ₀⟩ := exists_assignedSupportMap_matrixA153
    obtain ⟨V, hV_open, hAV, hVB⟩ := exists_open_nhds_same_detailedAssignedProfile
      isFullCapacity_matrixA153 τ₀
      (regularlyProducesPareto_assigned_of_spectrallySeparable
        isSpectrallySeparable_matrixA153 regularParetoSpectrum_eq_paretoSpectrum_matrixA153 τ₀)
    refine ⟨V, hV_open, ⟨matrixA153, hAV⟩, fun B hB ↦ ?_⟩
    obtain ⟨hfull, hreg_eq, hncard, τB, hprof⟩ := hVB B hB
    exact ⟨hfull, hreg_eq, hncard, τB, hprof.trans hτ₀⟩
  · obtain ⟨τ₀, hτ₀⟩ := exists_assignedSupportMap_matrixA243
    obtain ⟨V, hV_open, hAV, hVB⟩ := exists_open_nhds_same_detailedAssignedProfile
      isFullCapacity_matrixA243 τ₀
      (regularlyProducesPareto_assigned_of_spectrallySeparable
        isSpectrallySeparable_matrixA243 regularParetoSpectrum_eq_paretoSpectrum_matrixA243 τ₀)
    refine ⟨V, hV_open, ⟨matrixA243, hAV⟩, fun B hB ↦ ?_⟩
    obtain ⟨hfull, hreg_eq, hncard, τB, hprof⟩ := hVB B hB
    exact ⟨hfull, hreg_eq, hncard, τB, hprof.trans hτ₀⟩
  · obtain ⟨τ₀, hτ₀⟩ := exists_assignedSupportMap_matrixA252
    obtain ⟨V, hV_open, hAV, hVB⟩ := exists_open_nhds_same_detailedAssignedProfile
      isFullCapacity_matrixA252 τ₀
      (regularlyProducesPareto_assigned_of_spectrallySeparable
        isSpectrallySeparable_matrixA252 regularParetoSpectrum_eq_paretoSpectrum_matrixA252 τ₀)
    refine ⟨V, hV_open, ⟨matrixA252, hAV⟩, fun B hB ↦ ?_⟩
    obtain ⟨hfull, hreg_eq, hncard, τB, hprof⟩ := hVB B hB
    exact ⟨hfull, hreg_eq, hncard, τB, hprof.trans hτ₀⟩

/-! ### 3. Zariski-open principal spectrum separation condition (Proposition 7.3 & Remark 7.4) -/

/-- Canonical `21`-element index set representing unordered pairs `{J, K}` of distinct nonempty
supports in `Fin 3`, ordered by binary support mask `∑ i ∈ J, 2 ^ i.1`. -/
def distinctSupportPairs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧ ∑ i ∈ p.1, 2 ^ i.1 < ∑ i ∈ p.2, 2 ^ i.1

theorem distinctSupportPairs_def :
    distinctSupportPairs =
      Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) ↦
        p.1.Nonempty ∧ p.2.Nonempty ∧ ∑ i ∈ p.1, 2 ^ i.1 < ∑ i ∈ p.2, 2 ^ i.1 := by rfl

/-- `distinctSupportPairs` has cardinality `21 = Nat.choose 7 2`. -/
theorem card_distinctSupportPairs : distinctSupportPairs.card = 21 := by
  rw [distinctSupportPairs_def]
  decide

private lemma support_mask_inj {J K : Finset (Fin 3)}
    (h : ∑ i ∈ J, 2 ^ i.1 = ∑ i ∈ K, 2 ^ i.1) : J = K := by
  revert J K
  decide

private lemma mem_distinctSupportPairs_or_swap {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) :
    (J, K) ∈ distinctSupportPairs ∨ (K, J) ∈ distinctSupportPairs := by
  have hne : ∑ i ∈ J, 2 ^ i.1 ≠ ∑ i ∈ K, 2 ^ i.1 := fun h ↦ hJK (support_mask_inj h)
  rw [distinctSupportPairs_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ, hK, hlt⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hJ, hgt⟩)

private lemma ne_of_mem_distinctSupportPairs {p : Finset (Fin 3) × Finset (Fin 3)}
    (hp : p ∈ distinctSupportPairs) :
    p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 := by
  rw [distinctSupportPairs_def, Finset.mem_filter] at hp
  exact ⟨hp.2.1, hp.2.2.1,
    fun heq ↦ (ne_of_lt hp.2.2.2) (congrArg (fun S : Finset (Fin 3) ↦ ∑ i ∈ S, 2 ^ i.1) heq)⟩

/-- Polynomial resultant `R_{J, K} ∈ MvPolynomial (Fin 3 × Fin 3) ℝ` of the characteristic
polynomials of the `J`- and `K`-principal submatrices of the generic `3 × 3` matrix
`Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ` (`support_profiles_ArXiv.tex:1978-1984`). -/
def submatrixResultantPoly (J K : Finset (Fin 3)) : MvPolynomial (Fin 3 × Fin 3) ℝ :=
  Polynomial.resultant
    (((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ).submatrix
      (Subtype.val : J → Fin 3) Subtype.val).charpoly)
    (((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ).submatrix
      (Subtype.val : K → Fin 3) Subtype.val).charpoly)

theorem submatrixResultantPoly_def (J K : Finset (Fin 3)) :
    submatrixResultantPoly J K =
      Polynomial.resultant
        (((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ).submatrix
          (Subtype.val : J → Fin 3) Subtype.val).charpoly)
        (((Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ).submatrix
          (Subtype.val : K → Fin 3) Subtype.val).charpoly) := by rfl

/-- Evaluating `submatrixResultantPoly J K` at the entries of `A : Matrix (Fin 3) (Fin 3) ℝ` yields
the resultant of `(A_J).charpoly` and `(A_K).charpoly`. -/
theorem eval_submatrixResultantPoly (A : Matrix (Fin 3) (Fin 3) ℝ) (J K : Finset (Fin 3)) :
    MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2) (submatrixResultantPoly J K) =
      Polynomial.resultant
        (A.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly
        (A.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly := by
  let φ : MvPolynomial (Fin 3 × Fin 3) ℝ →+* ℝ :=
    MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2)
  let MX : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3 × Fin 3) ℝ) :=
    Matrix.mvPolynomialX (Fin 3) (Fin 3) ℝ
  have hmap_sub : ∀ S : Finset (Fin 3),
      ((MX.submatrix (Subtype.val : S → Fin 3) Subtype.val).charpoly).map φ =
        (A.submatrix (Subtype.val : S → Fin 3) Subtype.val).charpoly := fun S ↦ by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp [MX, φ, Matrix.mvPolynomialX_apply]
  rw [submatrixResultantPoly_def]
  change φ (Polynomial.resultant
    ((MX.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly)
    ((MX.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly)) = _
  rw [← Polynomial.resultant_map_map, hmap_sub J, hmap_sub K]
  simp [Matrix.charpoly_natDegree_eq_dim]

/-- Product polynomial `R ∈ MvPolynomial (Fin 3 × Fin 3) ℝ` of `submatrixResultantPoly J K` over all
`21` unordered pairs of distinct nonempty supports (`support_profiles_ArXiv.tex:1985-1987`). -/
def principalResultantPoly : MvPolynomial (Fin 3 × Fin 3) ℝ :=
  ∏ p ∈ distinctSupportPairs, submatrixResultantPoly p.1 p.2

theorem principalResultantPoly_def :
    principalResultantPoly = ∏ p ∈ distinctSupportPairs, submatrixResultantPoly p.1 p.2 := by rfl

/-- Principal Zariski-open subset `𝒰 = {A ∈ ℝ^{3 × 3} : R(A) ≠ 0}` separating complex principal
spectra (`support_profiles_ArXiv.tex:1995-1998`). -/
def principalSpectrumSepSet : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A | MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2) principalResultantPoly ≠ 0}

theorem principalSpectrumSepSet_def :
    principalSpectrumSepSet =
      {A | MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2) principalResultantPoly ≠ 0} := by
  rfl

@[simp]
theorem mem_principalSpectrumSepSet_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ principalSpectrumSepSet ↔
      MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2) principalResultantPoly ≠ 0 := by
  rw [principalSpectrumSepSet_def, Set.mem_ofPred_eq]

private lemma mem_principalSpectrumSepSet_of_no_common_complex_root
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdisj : ∀ {J K : Finset (Fin 3)}, J.Nonempty → K.Nonempty → J ≠ K → ∀ z : ℂ,
      ¬ (Polynomial.aeval z
          (A.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly = 0 ∧
        Polynomial.aeval z
          (A.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly = 0)) :
    A ∈ principalSpectrumSepSet := by
  rw [mem_principalSpectrumSepSet_iff, principalResultantPoly_def, map_prod,
    Finset.prod_ne_zero_iff]
  intro p hp
  obtain ⟨hJ, hK, hJK⟩ := ne_of_mem_distinctSupportPairs hp
  rw [eval_submatrixResultantPoly]
  intro hres
  have hf : (A.submatrix (Subtype.val : p.1 → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hg : (A.submatrix (Subtype.val : p.2 → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  obtain ⟨z, hz⟩ := (Polynomial.resultant_eq_zero_iff_exists_common_aroot ℂ hf hg).mp hres
  exact hdisj hJ hK hJK z hz

/-- `matrixA153 ∈ principalSpectrumSepSet` (`R(A_{153}) ≠ 0`,
`support_profiles_ArXiv.tex:1992-1993`). -/
theorem matrixA153_mem_principalSpectrumSepSet : matrixA153 ∈ principalSpectrumSepSet :=
  mem_principalSpectrumSepSet_of_no_common_complex_root
    fun hJ hK hJK z ↦ no_common_complex_root_charpoly_matrixA153 hJ hK hJK z

/-- `matrixA243 ∈ principalSpectrumSepSet` (`R(A_{243}) ≠ 0` by Table 2). -/
theorem matrixA243_mem_principalSpectrumSepSet : matrixA243 ∈ principalSpectrumSepSet :=
  mem_principalSpectrumSepSet_of_no_common_complex_root
    fun hJ hK hJK z ↦ no_common_complex_root_charpoly_matrixA243 hJ hK hJK z

/-- `principalSpectrumSepSet` is nonempty. -/
theorem nonempty_principalSpectrumSepSet : principalSpectrumSepSet.Nonempty :=
  ⟨matrixA153, matrixA153_mem_principalSpectrumSepSet⟩

/-- The resultant polynomial `principalResultantPoly` is nonzero
(`support_profiles_ArXiv.tex:1989`). -/
theorem principalResultantPoly_ne_zero : principalResultantPoly ≠ 0 := by
  intro h0
  have hmem := matrixA153_mem_principalSpectrumSepSet
  rw [mem_principalSpectrumSepSet_iff, h0, map_zero] at hmem
  exact hmem rfl

/-- Remark 7.4 (`support_profiles_ArXiv.tex:2020-2025`): for every `s > 1 + √2`,
`matrixA252Family s` is spectrally separable (`isSpectrallySeparable_matrixA252Family hs`) yet does
not belong to `principalSpectrumSepSet`, showing `principalSpectrumSepSet` is a strict subset of
the set of spectrally separable matrices. -/
theorem matrixA252Family_notMem_principalSpectrumSepSet {s : ℝ} (hs : 1 + √2 < s) :
    matrixA252Family s ∉ principalSpectrumSepSet := by
  rw [mem_principalSpectrumSepSet_iff, principalResultantPoly_def, map_prod]
  intro hne
  have hp_mem : (({0, 1} : Finset (Fin 3)), (Finset.univ : Finset (Fin 3))) ∈
      distinctSupportPairs := by
    rw [distinctSupportPairs_def]
    decide
  have hfactor := (Finset.prod_ne_zero_iff.mp hne) _ hp_mem
  rw [eval_submatrixResultantPoly] at hfactor
  obtain ⟨hr01, hruniv, -, -⟩ := zero_isRoot_charpoly_submatrix_pair_and_univ_matrixA252Family hs
  have hf : ((matrixA252Family s).submatrix
      (Subtype.val : ↥({0, 1} : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hg : ((matrixA252Family s).submatrix
      (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hsub_univ : ((matrixA252Family s).submatrix
      (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val).charpoly =
      (matrixA252Family s).charpoly := by
    let e : ↥(Finset.univ : Finset (Fin 3)) ≃ Fin 3 :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e.symm e.symm (matrixA252Family s) =
        (matrixA252Family s).submatrix
          (Subtype.val : ↥(Finset.univ : Finset (Fin 3)) → Fin 3) Subtype.val := by
      ext i j; rfl
    rw [← hre, Matrix.charpoly_reindex]
  refine hfactor ((Polynomial.resultant_eq_zero_iff_exists_common_aroot ℂ hf hg).mpr ⟨0, ?_, ?_⟩)
  · rw [show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp, aeval_algebraMap_apply_eq_algebraMap_eval,
      hr01.eq_zero, map_zero]
  · rw [hsub_univ, show (0 : ℂ) = algebraMap ℝ ℂ 0 by simp,
      aeval_algebraMap_apply_eq_algebraMap_eval, hruniv.eq_zero, map_zero]

private def matrixCoordLinearEquiv3 : Matrix (Fin 3) (Fin 3) ℝ ≃ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) where
  toFun A p := A p.1 p.2
  invFun x := Matrix.of fun i j ↦ x (i, j)
  left_inv A := by ext i j; rfl
  right_inv x := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl

private def matrixCoordHomeomorph3 : Matrix (Fin 3) (Fin 3) ℝ ≃ₜ (Fin 3 × Fin 3 → ℝ) where
  toEquiv := matrixCoordLinearEquiv3.toEquiv
  continuous_toFun := continuous_pi fun p ↦ continuous_apply_apply p.1 p.2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j)

/-- `principalSpectrumSepSet` is Zariski-open in
`Module.zariskiTopology ℝ (Matrix (Fin 3) (Fin 3) ℝ)` (`support_profiles_ArXiv.tex:1999`). -/
theorem isOpen_zariski_principalSpectrumSepSet :
    @IsOpen (Matrix (Fin 3) (Fin 3) ℝ)
      (Module.zariskiTopology ℝ (Matrix (Fin 3) (Fin 3) ℝ))
      principalSpectrumSepSet := by
  let b : Module.Basis (Fin 3 × Fin 3) ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
    Module.Basis.ofEquivFun matrixCoordLinearEquiv3
  have heq : principalSpectrumSepSet = {A : Matrix (Fin 3) (Fin 3) ℝ |
      MvPolynomial.eval (b.equivFun A) principalResultantPoly ≠ 0} := by
    ext A
    simp [b, matrixCoordLinearEquiv3]
  rw [heq]
  exact Module.isOpen_zariski_principal b principalResultantPoly

/-- `principalSpectrumSepSet` is Euclidean-open in `Matrix (Fin 3) (Fin 3) ℝ`
(`support_profiles_ArXiv.tex:1999-2000`). -/
theorem isOpen_principalSpectrumSepSet : IsOpen principalSpectrumSepSet := by
  rw [principalSpectrumSepSet_def]
  have hcont : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦
      MvPolynomial.eval (fun p : Fin 3 × Fin 3 ↦ A p.1 p.2) principalResultantPoly) :=
    (MvPolynomial.continuous_eval principalResultantPoly).comp matrixCoordHomeomorph3.continuous
  exact isOpen_compl_singleton.preimage hcont

/-- `principalSpectrumSepSet` is dense in `Matrix (Fin 3) (Fin 3) ℝ` for the Euclidean topology
(`support_profiles_ArXiv.tex:2000-2001`). -/
theorem dense_principalSpectrumSepSet : Dense principalSpectrumSepSet := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let S : Set (Fin 3 × Fin 3 → ℝ) := matrixCoordHomeomorph3 '' U
  have hS_open : IsOpen S := matrixCoordHomeomorph3.isOpenMap U hU
  have hS_int : (interior S).Nonempty := by
    rw [hS_open.interior_eq]
    exact hne.image _
  have hzero : ∀ x ∈ S, MvPolynomial.eval x principalResultantPoly = 0 := by
    rintro _ ⟨A, hAU, rfl⟩
    by_contra hnz
    have hmem : A ∈ U ∩ principalSpectrumSepSet := ⟨hAU, mem_principalSpectrumSepSet_iff.mpr hnz⟩
    rw [hemp] at hmem
    exact hmem
  exact principalResultantPoly_ne_zero
    (MvPolynomial.eval_eq_zero_of_eq_zero_on_nonempty_interior hS_int hzero)

/-- For every `A ∈ principalSpectrumSepSet` and distinct nonempty supports `J, K ⊆ Fin 3`, the
complex spectra of `A_J` and `A_K` are disjoint (`support_profiles_ArXiv.tex:2003-2013`). -/
theorem disjoint_complex_spectrum_of_mem_principalSpectrumSepSet {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ principalSpectrumSepSet) {J K : Finset (Fin 3)} (hJ : J.Nonempty)
    (hK : K.Nonempty) (hJK : J ≠ K) :
    Disjoint
      (spectrum ℂ
        ((A.submatrix (Subtype.val : J → Fin 3) (Subtype.val : J → Fin 3)).map
          (algebraMap ℝ ℂ)))
      (spectrum ℂ
        ((A.submatrix (Subtype.val : K → Fin 3) (Subtype.val : K → Fin 3)).map
          (algebraMap ℝ ℂ))) := by
  rw [mem_principalSpectrumSepSet_iff, principalResultantPoly_def, map_prod,
    Finset.prod_ne_zero_iff] at hA
  refine Set.disjoint_left.mpr fun z hzJ hzK ↦ ?_
  rw [mem_complex_spectrum_submatrix_iff] at hzJ hzK
  have hfJ : (A.submatrix (Subtype.val : J → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hfK : (A.submatrix (Subtype.val : K → Fin 3) Subtype.val).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rcases mem_distinctSupportPairs_or_swap hJ hK hJK with hp | hp
  · have hnz := hA (J, K) hp
    rw [eval_submatrixResultantPoly] at hnz
    exact hnz ((Polynomial.resultant_eq_zero_iff_exists_common_aroot ℂ hfJ hfK).mpr ⟨z, hzJ, hzK⟩)
  · have hnz := hA (K, J) hp
    rw [eval_submatrixResultantPoly] at hnz
    exact hnz ((Polynomial.resultant_eq_zero_iff_exists_common_aroot ℂ hfK hfJ).mpr ⟨z, hzK, hzJ⟩)

/-- Every matrix in `principalSpectrumSepSet` is spectrally separable: each of its Pareto
eigenvalues has a unique producing support (`support_profiles_ArXiv.tex:2014-2016`). -/
theorem isSpectrallySeparable_of_mem_principalSpectrumSepSet {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ principalSpectrumSepSet) : IsSpectrallySeparable A :=
  isSpectrallySeparable_of_no_common_complex_root fun hJ hK hJK z ⟨hzJ, hzK⟩ ↦ by
    have hdisj := disjoint_complex_spectrum_of_mem_principalSpectrumSepSet hA hJ hK hJK
    exact Set.disjoint_left.mp hdisj
      ((mem_complex_spectrum_submatrix_iff A _ z).mpr hzJ)
      ((mem_complex_spectrum_submatrix_iff A _ z).mpr hzK)

/-- **Proposition 7.3** (, `support_profiles_ArXiv.tex:1958-1973`):
there exists a nonempty Zariski-open subset `U ⊆ Matrix (Fin 3) (Fin 3) ℝ` which is also
Euclidean-open and Euclidean-dense, such that for every `A ∈ U`, distinct nonempty principal
submatrices have disjoint complex spectra and every Pareto eigenvalue of `A` has a unique producing
support (`IsSpectrallySeparable A`). -/
theorem exists_zariski_open_euclidean_open_dense_spectrally_separable :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ),
      U.Nonempty ∧
        @IsOpen (Matrix (Fin 3) (Fin 3) ℝ)
          (Module.zariskiTopology ℝ (Matrix (Fin 3) (Fin 3) ℝ)) U ∧
        IsOpen U ∧ Dense U ∧
        (∀ A ∈ U, ∀ {J K : Finset (Fin 3)}, J.Nonempty → K.Nonempty → J ≠ K →
          Disjoint
            (spectrum ℂ
              ((A.submatrix (Subtype.val : J → Fin 3) (Subtype.val : J → Fin 3)).map
                (algebraMap ℝ ℂ)))
            (spectrum ℂ
              ((A.submatrix (Subtype.val : K → Fin 3) (Subtype.val : K → Fin 3)).map
                (algebraMap ℝ ℂ)))) ∧
        ∀ A ∈ U, IsSpectrallySeparable A :=
  ⟨principalSpectrumSepSet, nonempty_principalSpectrumSepSet,
    isOpen_zariski_principalSpectrumSepSet, isOpen_principalSpectrumSepSet,
    dense_principalSpectrumSepSet,
    fun _ hA _ _ hJ hK hJK ↦ disjoint_complex_spectrum_of_mem_principalSpectrumSepSet hA hJ hK hJK,
    fun _ hA ↦ isSpectrallySeparable_of_mem_principalSpectrumSepSet hA⟩

/-! ### 4. Intrinsic open profile sets (Theorem 7.5) -/

/-- **Theorem 7.5** (, `support_profiles_ArXiv.tex:2037-2052`): for each
classified detailed profile `p ∈ classifiedDetailedProfiles`, there exists a nonempty Euclidean-open
set `O p ⊆ Matrix (Fin 3) (Fin 3) ℝ` such that every `A ∈ O p`:
(i) is full-capacity (`IsFullCapacity A`);
(ii) has `9` regular Pareto eigenvalues (`A.regularParetoSpectrum = A.paretoSpectrum` and
`A.regularParetoSpectrum.ncard = 9`);
(iii) has a unique producing support for every Pareto eigenvalue (`IsSpectrallySeparable A`); and
(iv) has intrinsic detailed support profile `p` (`intrinsicDetailedProfile A = p`, and hence
`detailedAssignedProfile A τ = p` for every assigned support map `τ`),
with the `3` sets `O p` (`p ∈ classifiedDetailedProfiles`) pairwise disjoint. -/
theorem exists_intrinsic_open_profile_sets :
    ∃ O : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Set (Matrix (Fin 3) (Fin 3) ℝ),
      (∀ p ∈ classifiedDetailedProfiles,
        IsOpen (O p) ∧ (O p).Nonempty ∧
          ∀ A ∈ O p,
            IsFullCapacity A ∧
              (A.regularParetoSpectrum = A.paretoSpectrum ∧
                A.regularParetoSpectrum.ncard = 9) ∧
              IsSpectrallySeparable A ∧
              intrinsicDetailedProfile A = p ∧
              ∀ τ : AssignedSupportMap A, detailedAssignedProfile A τ = p) ∧
      classifiedDetailedProfiles.PairwiseDisjoint O := by
  classical
  let V : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Set (Matrix (Fin 3) (Fin 3) ℝ) := fun p ↦
    if hp : p ∈ classifiedDetailedProfiles then
      (exists_open_regular_realization hp).choose
    else ∅
  let O : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    fun p ↦ V p ∩ principalSpectrumSepSet
  have hO_spec : ∀ p ∈ classifiedDetailedProfiles,
      IsOpen (O p) ∧ (O p).Nonempty ∧
        ∀ A ∈ O p,
          IsFullCapacity A ∧
            (A.regularParetoSpectrum = A.paretoSpectrum ∧
              A.regularParetoSpectrum.ncard = 9) ∧
            IsSpectrallySeparable A ∧
            intrinsicDetailedProfile A = p ∧
            ∀ τ : AssignedSupportMap A, detailedAssignedProfile A τ = p := by
    intro p hp
    have hVp_eq : V p = (exists_open_regular_realization hp).choose := by simp [V, hp]
    obtain ⟨hV_open, hV_ne, hV_mem⟩ := (exists_open_regular_realization hp).choose_spec
    have hO_open : IsOpen (O p) := (hVp_eq ▸ hV_open).inter isOpen_principalSpectrumSepSet
    have hO_ne : (O p).Nonempty := by
      dsimp only [O]
      rw [hVp_eq]
      exact (dense_iff_inter_open.mp dense_principalSpectrumSepSet) _ hV_open hV_ne
    refine ⟨hO_open, hO_ne, fun A ⟨hAV, hAU⟩ ↦ ?_⟩
    rw [hVp_eq] at hAV
    obtain ⟨hfull, hreg_eq, hncard, τ₀, hτ₀⟩ := hV_mem A hAV
    have hsep : IsSpectrallySeparable A := isSpectrallySeparable_of_mem_principalSpectrumSepSet hAU
    have hintr : intrinsicDetailedProfile A = p :=
      (detailedAssignedProfile_eq_intrinsicDetailedProfile hsep τ₀).symm.trans hτ₀
    exact ⟨hfull, ⟨hreg_eq, hncard⟩, hsep, hintr,
      fun τ ↦ (detailedAssignedProfile_eq_intrinsicDetailedProfile hsep τ).trans hintr⟩
  refine ⟨O, hO_spec, fun p hp q hq hpq ↦ Set.disjoint_left.mpr fun A hAp hAq ↦ hpq ?_⟩
  have hpA := ((hO_spec p hp).2.2 A hAp).2.2.2.1
  have hqA := ((hO_spec q hq).2.2 A hAq).2.2.2.1
  exact hpA.symm.trans hqA

end Papers.arxiv_2607_23320
