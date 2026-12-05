module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25957.IntegralFamily

/-!
# Spectral Determination of `XGraph h r`

This module formalizes Theorem `\label{thm:DS-Xhr}` of Section 4 of `arXiv:2609.25957` inside
`namespace Papers.arxiv_2609_25957`, proving under standard Lean axioms that `XGraph h r` is
uniquely determined by its adjacency spectrum (`SimpleGraph.IsDeterminedBySpectrum`) for all even
`h ≥ 2` and `r ≥ 1`.

The proof follows the three-part structure of the paper:
- **Case `h = 2`**: `XGraph 2 r ≃g (⊤ : SimpleGraph (Fin (2 * r + 1)))` (`K_{2r+1}`), whose edge
  count from `tr(A(Y)^2)` forces `Y ≃g XGraph 2 r`.
- **Case `h ≥ 4`, Part (1)**: from cospectrality `(XGraph h r).AreCospectral Y`, the Rayleigh
  quotient at the all-ones vector attains `λ_max(Y) = r * h`, forcing `Y` to be `r * h`-regular,
  connected (via simple `r * h` / Laplacian `0`-root multiplicity `1`), and `Yᶜ` to be
  `(h - 2)`-regular with `r + 1` connected components.
- **Case `h ≥ 4`, Part (2)**: spectral trace identities `∑ μ = 0` and `∑ μ^2 = 2 |E|` on each
  connected component `C` of `Yᶜ` force `|V(C)| ∈ {h - 1, h}`; global vertex counting then yields
  exactly one component of size `h - 1` (isomorphic to `K_{h-1}`) and `r` components of size `h`.
- **Case `h ≥ 4`, Part (3)**: each `h`-vertex `(h - 2)`-regular component has `1`-regular
  complement `(h / 2) K_2`, hence is isomorphic to `cocktailPartyGraph (h / 2)`; reassembling via
  `isoSubstBotConnectedComponent` and taking complements yields `XGraph h r ≃g Y`.

## Main declarations

- `Papers.arxiv_2609_25957.card_edgeFinset_eq_of_areCospectral_xGraph_two`,
  `Papers.arxiv_2609_25957.isDeterminedBySpectrum_XGraph_two`.
- `Papers.arxiv_2609_25957.isRegularOfDegree_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.connected_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.count_roots_lapMatrix_zero_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.compl_isRegularOfDegree_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.compl_spectrumMultiset_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.card_connectedComponent_compl_of_areCospectral_xGraph`.
- `Papers.arxiv_2609_25957.card_connectedComponent_supp_eq_of_areCospectral_xGraph`,
  `Papers.arxiv_2609_25957.compl_iso_top_sum_repSum_cocktailParty_of_areCospectral_xGraph`.
- `Papers.arxiv_2609_25957.isDeterminedBySpectrum_XGraph_of_four_le`,
  `Papers.arxiv_2609_25957.isDeterminedBySpectrum_XGraph`,
  `Papers.arxiv_2609_25957.iso_xGraph_of_areCospectral`.

## Source correspondence

`Integral_graph.tex`, Section 4, Theorem `\label{thm:DS-Xhr}`
(lines 349–427).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Base Case `h = 2` (`XGraph 2 r ≃g K_{2r+1}`) -/

section CaseTwo

/-- For `h = 2`, any graph `Y` cospectral with `XGraph 2 r` has `2 * r + 1` vertices and
`r * (2 * r + 1)` edges, matching the spectral trace `tr(A(Y)^2) = (2 * r)^2 + 2 * r`. -/
theorem card_edgeFinset_eq_of_areCospectral_xGraph_two {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {Y : SimpleGraph V} [DecidableRel Y.Adj]
    (hcos : (XGraph 2 r).AreCospectral Y) :
    Fintype.card V = 2 * r + 1 ∧ Y.edgeFinset.card = r * (2 * r + 1) := by
  have hcard : Fintype.card V = 2 * r + 1 := by
    have hc := hcos.card_eq
    rw [card_XVertex (by decide : 2 ≤ 2) even_two] at hc
    omega
  have hspec : Y.spectrumMultiset = (XGraph 2 r).spectrumMultiset :=
    ((areCospectral_iff_spectrumMultiset_eq (XGraph 2 r) Y).mp hcos).symm
  have hsq := sum_sq_spectrumMultiset_eq_two_mul_card_edges Y
  rw [hspec, xGraph_two_spectrumMultiset, Multiset.map_add, Multiset.map_singleton,
    Multiset.map_replicate, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
    nsmul_eq_mul] at hsq
  have hedgeR : 2 * (Y.edgeFinset.card : ℝ) = 2 * ((r * (2 * r + 1) : ℕ) : ℝ) := by
    push_cast at hsq ⊢
    linarith
  have hedgeN : 2 * Y.edgeFinset.card = 2 * (r * (2 * r + 1)) := by
    exact_mod_cast hedgeR
  exact ⟨hcard, by omega⟩

/-- Base case `h = 2` of Theorem `\label{thm:DS-Xhr}`: `XGraph 2 r` is determined by its
adjacency spectrum. -/
theorem isDeterminedBySpectrum_XGraph_two (r : ℕ) : (XGraph 2 r).IsDeterminedBySpectrum :=
  (xGraphTwoIsoTop r).isDeterminedBySpectrum_iff.mpr SimpleGraph.isDeterminedBySpectrum_top

end CaseTwo

/-! ### 2. Part (1): Regularity, Connectedness, and Complement Spectrum (`4 ≤ h`) -/

section PartOne

private lemma card_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V} [DecidableRel Y.Adj]
    (hcos : (XGraph h r).AreCospectral Y) :
    Fintype.card V = (r + 1) * h - 1 := by
  rw [← hcos.card_eq, card_XVertex (by omega) he]

private lemma card_pos_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V} [DecidableRel Y.Adj]
    (hcos : (XGraph h r).AreCospectral Y) :
    0 < Fintype.card V := by
  rw [card_of_areCospectral_xGraph hh he hcos]
  have hmul : 4 ≤ (r + 1) * h := by nlinarith
  omega

private lemma maxEigenvalue_eq_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    (Y.isSymm_adjMatrix (α := ℝ)).maxEigenvalue = ((r * h : ℕ) : ℝ) := by
  have hpos := card_pos_of_areCospectral_xGraph hh he hcos
  let _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hspec : Y.spectrumMultiset = (XGraph h r).spectrumMultiset :=
    ((areCospectral_iff_spectrumMultiset_eq (XGraph h r) Y).mp hcos).symm
  have hmax_eq : (Y.isSymm_adjMatrix (α := ℝ)).maxEigenvalue =
      Y.adjEigenvalues ⟨0, hpos⟩ := by
    rw [← Y.adjSpectralRadius_eq_maxEigenvalue, Y.adjSpectralRadius_eq_adjEigenvalues_zero]
  have hmax_mem : (Y.isSymm_adjMatrix (α := ℝ)).maxEigenvalue ∈ Y.spectrumMultiset := by
    rw [hmax_eq, Y.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr ⟨⟨0, hpos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hle_max : ∀ μ ∈ Y.spectrumMultiset,
      μ ≤ (Y.isSymm_adjMatrix (α := ℝ)).maxEigenvalue := by
    intro μ hμ
    rw [Y.spectrumMultiset_eq_map_adjEigenvalues] at hμ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hμ
    rw [hmax_eq]
    exact Y.adjEigenvalues_antitone (Fin.zero_le i)
  have hrh_mem : ((r * h : ℕ) : ℝ) ∈ Y.spectrumMultiset := by
    rw [hspec, xGraph_spectrumMultiset (by omega) he hr]
    simp
  have hle_rh : ∀ μ ∈ Y.spectrumMultiset, μ ≤ ((r * h : ℕ) : ℝ) := by
    intro μ hμ
    rw [hspec, xGraph_spectrumMultiset (by omega) he hr, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate,
      Multiset.mem_replicate, Multiset.mem_replicate, Multiset.mem_replicate] at hμ
    have hrh4 : (4 : ℝ) ≤ ((r * h : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 4 ≤ r * h)
    have hh4 : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    rcases hμ with (((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact le_rfl
    · linarith
    · linarith
    · linarith
    · linarith
  exact le_antisymm (hle_rh _ hmax_mem) (hle_max _ hrh_mem)

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, every graph `Y`
cospectral with `XGraph h r` is `(r * h)`-regular via the Rayleigh quotient at the all-ones
vector. -/
theorem isRegularOfDegree_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Y.IsRegularOfDegree (r * h) := by
  have hcard := card_of_areCospectral_xGraph hh he hcos
  have hpos := card_pos_of_areCospectral_xGraph hh he hcos
  let _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hedge : 2 * Y.edgeFinset.card = r * h * Fintype.card V := by
    rw [← hcos.card_edgeFinset_eq, two_mul_card_edgeFinset_XGraph (by omega) he hr, hcard]
  let ones : V → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, by simp [ones]⟩
  have hones_dot : ones ⬝ᵥ ones = (Fintype.card V : ℝ) := by
    simp [ones, dotProduct]
  have hones_quad : ones ⬝ᵥ (Y.adjMatrix ℝ *ᵥ ones) =
      ((r * h : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
    have hsum_deg : ∑ v : V, (Y.adjMatrix ℝ *ᵥ ones) v = ((2 * Y.edgeFinset.card : ℕ) : ℝ) := by
      have h1 : ∀ v : V, (Y.adjMatrix ℝ *ᵥ ones) v = (Y.degree v : ℝ) := fun v ↦ by
        simp [ones]
      simp_rw [h1, ← Nat.cast_sum, Y.sum_degrees_eq_twice_card_edges]
    have hdot : ones ⬝ᵥ (Y.adjMatrix ℝ *ᵥ ones) = ∑ v : V, (Y.adjMatrix ℝ *ᵥ ones) v := by
      simp [ones, dotProduct]
    rw [hdot, hsum_deg, hedge, Nat.cast_mul]
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hray : (Y.adjMatrix ℝ).rayleighQuotient ones = ((r * h : ℕ) : ℝ) := by
    rw [Matrix.rayleighQuotient_def, hones_quad, hones_dot, mul_div_cancel_right₀ _ hcard_ne]
  have hmax := maxEigenvalue_eq_of_areCospectral_xGraph hh he hr hcos
  have heig : Y.adjMatrix ℝ *ᵥ ones = ((r * h : ℕ) : ℝ) • ones := by
    rw [← hmax]
    exact (rayleighQuotient_eq_maxEigenvalue_iff (Y.isSymm_adjMatrix (α := ℝ)) hones_ne).mp
      (hray.trans hmax.symm)
  intro v
  have hv := congrFun heig v
  have hdegv : (Y.adjMatrix ℝ *ᵥ ones) v = (Y.degree v : ℝ) := by
    simp [ones]
  rw [hdegv, Pi.smul_apply, smul_eq_mul] at hv
  simp only [ones, mul_one] at hv
  exact Nat.cast_injective hv

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, every graph `Y`
cospectral with `XGraph h r` has eigenvalue `r * h` with multiplicity `1`. -/
theorem eigenvalueMultiplicity_top_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Y.eigenvalueMultiplicity ((r * h : ℕ) : ℝ) = 1 := by
  rw [← hcos.eigenvalueMultiplicity_eq, eigenvalueMultiplicity_def,
    xGraph_spectrumMultiset (by omega) he hr]
  have hrh4 : (4 : ℝ) ≤ (r : ℝ) * (h : ℝ) := by
    exact_mod_cast (by nlinarith : 4 ≤ r * h)
  have hh4 : (4 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hne1 : 1 - (h : ℝ) ≠ (r : ℝ) * (h : ℝ) := by linarith
  have hne2 : (1 : ℝ) ≠ (r : ℝ) * (h : ℝ) := by linarith
  have hne3 : (0 : ℝ) ≠ (r : ℝ) * (h : ℝ) := by linarith
  have hne4 : (-1 : ℝ) ≠ (r : ℝ) * (h : ℝ) := by linarith
  simp [Multiset.count_add, Multiset.count_replicate, hne1, hne2, hne3, hne4]

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, every graph `Y`
cospectral with `XGraph h r` is connected. -/
theorem connected_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V} [DecidableRel Y.Adj]
    (hcos : (XGraph h r).AreCospectral Y) :
    Y.Connected := by
  have hreg := isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hmult := eigenvalueMultiplicity_top_of_areCospectral_xGraph hh he hr hcos
  have hcc : Fintype.card Y.ConnectedComponent = 1 := by
    rw [card_connectedComponent_eq_eigenvalueMultiplicity hreg, hmult]
  exact SimpleGraph.card_connectedComponent_eq_one_iff.mp
    (by rw [Nat.card_eq_fintype_card, hcc])

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: the Laplacian `Y.lapMatrix ℝ` of a graph `Y`
cospectral with `XGraph h r` (`4 ≤ h`, `Even h`, `1 ≤ r`) has `0` as a root of multiplicity `1`.
-/
theorem count_roots_lapMatrix_zero_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    ((Y.lapMatrix ℝ).charpoly.roots.count (0 : ℝ)) = 1 :=
  (connected_iff_count_roots_lapMatrix_zero_eq_one Y).mp
    (connected_of_areCospectral_xGraph hh he hr hcos)

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: the complement `Yᶜ` of any graph `Y` cospectral with
`XGraph h r` (`4 ≤ h`, `Even h`, `1 ≤ r`) is `(h - 2)`-regular. -/
theorem compl_isRegularOfDegree_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Yᶜ.IsRegularOfDegree (h - 2) := by
  have hreg := isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hcard := card_of_areCospectral_xGraph hh he hcos
  have hdeg := hreg.compl
  have hsub : Fintype.card V - 1 - r * h = h - 2 := by
    rw [hcard]
    have hmul : (r + 1) * h = r * h + h := by ring
    omega
  rwa [hsub] at hdeg

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: exact spectrum multiset of `Yᶜ` for any graph `Y`
cospectral with `XGraph h r` (`4 ≤ h`, `Even h`, `1 ≤ r`). -/
theorem compl_spectrumMultiset_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Yᶜ.spectrumMultiset =
      Multiset.replicate (r + 1) ((h - 2 : ℕ) : ℝ) +
        Multiset.replicate (h - 2) (-1 : ℝ) +
        Multiset.replicate (r * h / 2) (0 : ℝ) +
        Multiset.replicate (r * (h / 2 - 1)) (-2 : ℝ) := by
  have hcard := card_of_areCospectral_xGraph hh he hcos
  have hpos := card_pos_of_areCospectral_xGraph hh he hcos
  let _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  have hreg := isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hspecY : Y.spectrumMultiset = (XGraph h r).spectrumMultiset :=
    ((areCospectral_iff_spectrumMultiset_eq (XGraph h r) Y).mp hcos).symm
  have herase :
      Y.spectrumMultiset.erase ((r * h : ℕ) : ℝ) =
        Multiset.replicate r (1 - (h : ℝ)) +
          Multiset.replicate (r * (h / 2 - 1)) (1 : ℝ) +
          Multiset.replicate (h - 2) (0 : ℝ) +
          Multiset.replicate (r * h / 2) (-1 : ℝ) := by
    rw [hspecY, xGraph_spectrumMultiset (by omega) he hr, add_assoc, add_assoc, add_assoc,
      Multiset.singleton_add, Multiset.erase_cons_head]
    ac_rfl
  have hmap :
      (Y.spectrumMultiset.erase ((r * h : ℕ) : ℝ)).map (fun μ ↦ -1 - μ) =
        Multiset.replicate r ((h - 2 : ℕ) : ℝ) +
          Multiset.replicate (r * (h / 2 - 1)) (-2 : ℝ) +
          Multiset.replicate (h - 2) (-1 : ℝ) +
          Multiset.replicate (r * h / 2) (0 : ℝ) := by
    rw [herase]
    simp only [Multiset.map_add, Multiset.map_replicate]
    have hc1 : -1 - (1 - (h : ℝ)) = ((h - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ h), Nat.cast_ofNat]
      ring
    have hc2 : (-1 : ℝ) - 1 = -2 := by ring
    have hc3 : (-1 : ℝ) - 0 = -1 := by ring
    have hc4 : (-1 : ℝ) - (-1) = 0 := by ring
    rw [hc1, hc2, hc3, hc4]
  have htop : (Fintype.card V : ℝ) - 1 - ((r * h : ℕ) : ℝ) = ((h - 2 : ℕ) : ℝ) := by
    rw [hcard]
    have hmul : 1 ≤ (r + 1) * h := by nlinarith
    rw [Nat.cast_sub hmul, Nat.cast_sub (by omega : 2 ≤ h)]
    push_cast
    ring
  rw [spectrumMultiset_compl_eq_erase_map hreg, hmap, htop, Multiset.replicate_succ,
    ← Multiset.singleton_add]
  ac_rfl

/-- Part (1) of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, the complement `Yᶜ`
of any graph `Y` cospectral with `XGraph h r` has `r + 1` connected components. -/
theorem card_connectedComponent_compl_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Fintype.card (Yᶜ).ConnectedComponent = r + 1 := by
  have hcreg := compl_isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hcspec := compl_spectrumMultiset_of_areCospectral_xGraph hh he hr hcos
  rw [card_connectedComponent_eq_eigenvalueMultiplicity hcreg, eigenvalueMultiplicity_def, hcspec]
  have hd2 : (2 : ℝ) ≤ ((h - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ≤ h - 2)
  have hne1 : ((h - 2 : ℕ) : ℝ) ≠ -1 := by linarith
  have hne2 : ((h - 2 : ℕ) : ℝ) ≠ 0 := by linarith
  have hne3 : ((h - 2 : ℕ) : ℝ) ≠ -2 := by linarith
  simp [Multiset.count_add, Multiset.count_replicate, hne1.symm, hne2.symm, hne3.symm]

end PartOne

/-! ### 3. Part (2): Connected Component Sizes and `K_{h-1}` Component -/

section PartTwo

private lemma spectrumMultiset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c.supp] [DecidableEq c.supp] [DecidableRel (G.induce c.supp).Adj] :
    (G.induce c.supp).spectrumMultiset ≤ G.spectrumMultiset := by
  classical
  rw [spectrumMultiset_eq_sum_connectedComponent G]
  let f : G.ConnectedComponent → Multiset ℝ := fun d ↦
    let _ := Classical.decEq V
    let _ := Classical.decEq G.ConnectedComponent
    (G.induce d.supp).spectrumMultiset
  have hle : f c ≤ ∑ d : G.ConnectedComponent, f d :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ c)
  convert hle

private lemma component_card_eq_of_regular_spectrum {h : ℕ} (hh : 4 ≤ h) {U : Type*} [Fintype U]
    [DecidableEq U] {C : SimpleGraph U} [DecidableRel C.Adj] (hC_conn : C.Connected)
    (hC_reg : C.IsRegularOfDegree (h - 2))
    (hC_mem : ∀ μ ∈ C.spectrumMultiset,
      μ = ((h - 2 : ℕ) : ℝ) ∨ μ = -1 ∨ μ = 0 ∨ μ = -2) :
    Fintype.card U = h - 1 ∨ Fintype.card U = h := by
  let _ : Nonempty U := hC_conn.nonempty
  set d : ℕ := h - 2
  set s : ℕ := Fintype.card U
  set a : ℕ := C.eigenvalueMultiplicity (-1 : ℝ)
  set b : ℕ := C.eigenvalueMultiplicity (0 : ℝ)
  set c₀ : ℕ := C.eigenvalueMultiplicity (-2 : ℝ)
  have hd2 : 2 ≤ d := by omega
  have hC_mult : C.eigenvalueMultiplicity (d : ℝ) = 1 := by
    rw [← card_connectedComponent_eq_eigenvalueMultiplicity hC_reg]
    exact Nat.card_eq_fintype_card.symm.trans
      (SimpleGraph.card_connectedComponent_eq_one_iff.mpr hC_conn)
  have hC_spec :
      C.spectrumMultiset =
        {(d : ℝ)} + Multiset.replicate a (-1 : ℝ) + Multiset.replicate b (0 : ℝ) +
          Multiset.replicate c₀ (-2 : ℝ) := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hne1 : (d : ℝ) ≠ -1 := by linarith
    have hne2 : (d : ℝ) ≠ 0 := by linarith
    have hne3 : (d : ℝ) ≠ -2 := by linarith
    have hcount_rhs (μ : ℝ) :
        ({(d : ℝ)} + Multiset.replicate a (-1 : ℝ) + Multiset.replicate b (0 : ℝ) +
          Multiset.replicate c₀ (-2 : ℝ)).count μ =
          (if (d : ℝ) = μ then 1 else 0) + (if (-1 : ℝ) = μ then a else 0) +
            (if (0 : ℝ) = μ then b else 0) + (if (-2 : ℝ) = μ then c₀ else 0) := by
      simp only [Multiset.count_add, Multiset.count_singleton, Multiset.count_replicate,
        @eq_comm ℝ μ]
    refine Multiset.ext.mpr fun μ ↦ ?_
    rw [hcount_rhs]
    by_cases hd_eq : μ = (d : ℝ)
    · subst hd_eq
      rw [count_spectrumMultiset_eq_eigenvalueMultiplicity, hC_mult]
      simp [hne1.symm, hne2.symm, hne3.symm]
    · by_cases h1 : μ = -1
      · subst h1
        rw [count_spectrumMultiset_eq_eigenvalueMultiplicity]
        change a = _
        simp [hne1]
      · by_cases h2 : μ = 0
        · subst h2
          rw [count_spectrumMultiset_eq_eigenvalueMultiplicity]
          change b = _
          simp [hne2]
        · by_cases h3 : μ = -2
          · subst h3
            rw [count_spectrumMultiset_eq_eigenvalueMultiplicity]
            change c₀ = _
            simp [hne3]
          · have hnot : μ ∉ C.spectrumMultiset := fun hmem ↦ by
              rcases hC_mem μ hmem with h | h | h | h
              · exact hd_eq h
              · exact h1 h
              · exact h2 h
              · exact h3 h
            rw [Multiset.count_eq_zero.mpr hnot]
            simp [Ne.symm hd_eq, Ne.symm h1, Ne.symm h2, Ne.symm h3]
  have hsum0 := sum_spectrumMultiset_eq_zero C
  rw [hC_spec] at hsum0
  simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul,
    mul_neg, mul_one, mul_zero, add_zero] at hsum0
  have ha2c_R : (a : ℝ) + 2 * (c₀ : ℝ) = (d : ℝ) := by linarith
  have ha2c : a + 2 * c₀ = d := by exact_mod_cast ha2c_R
  have hsq := sum_sq_spectrumMultiset_eq_two_mul_card_edges C
  have h2E : 2 * C.edgeFinset.card = s * d := by
    rw [← C.sum_degrees_eq_twice_card_edges]
    simp [hC_reg _, s, d]
  have h2E_R : 2 * (C.edgeFinset.card : ℝ) = (s : ℝ) * (d : ℝ) := by exact_mod_cast h2E
  rw [hC_spec, h2E_R] at hsq
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul] at hsq
  have hsq_R : (d : ℝ) ^ 2 + (a : ℝ) + 4 * (c₀ : ℝ) = (s : ℝ) * (d : ℝ) := by
    linarith
  have hsqN : d ^ 2 + a + 4 * c₀ = s * d := by exact_mod_cast hsq_R
  have hs_ge : d + 1 ≤ s := by
    have hle := isRegularOfDegree_le_card_sub_one hC_reg
    have hpos : 0 < s := Fintype.card_pos
    omega
  set q : ℕ := s - d - 1
  have hs_eq : s = d + 1 + q := by omega
  have h2c : 2 * c₀ = d * q := by
    have hsq' : d ^ 2 + d + 2 * c₀ = s * d := by linarith
    rw [hs_eq] at hsq'
    have hmul : (d + 1 + q) * d = d ^ 2 + d + d * q := by ring
    omega
  have ha_le : d * q ≤ d := by
    rw [← h2c]
    omega
  have hq_le : q ≤ 1 := by
    by_contra hgt
    have hq2 : 2 ≤ q := by omega
    have hmul : d * 2 ≤ d * q := Nat.mul_le_mul_left d hq2
    omega
  have hq_cases : q = 0 ∨ q = 1 := by omega
  rcases hq_cases with hq0 | hq1
  · left; omega
  · right; omega

/-- Part (2) of Theorem `\label{thm:DS-Xhr}`: every connected component `c` of `Yᶜ` has either
`h - 1` or `h` vertices. -/
theorem card_connectedComponent_supp_eq_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h)
    (he : Even h) (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y)
    (c : (Yᶜ).ConnectedComponent) [Fintype c.supp] :
    Fintype.card c.supp = h - 1 ∨ Fintype.card c.supp = h := by
  classical
  have hC_conn : (Yᶜ.induce c.supp).Connected := connected_induce_connectedComponent Yᶜ c
  have hcreg := compl_isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hC_reg : (Yᶜ.induce c.supp).IsRegularOfDegree (h - 2) := by
    convert isRegularOfDegree_induce_connectedComponent hcreg c
  have hcspec := compl_spectrumMultiset_of_areCospectral_xGraph hh he hr hcos
  have hC_sub : (Yᶜ.induce c.supp).spectrumMultiset ≤ Yᶜ.spectrumMultiset :=
    spectrumMultiset_induce_le Yᶜ c
  have hC_mem : ∀ μ ∈ (Yᶜ.induce c.supp).spectrumMultiset,
      μ = ((h - 2 : ℕ) : ℝ) ∨ μ = -1 ∨ μ = 0 ∨ μ = -2 := by
    intro μ hμ
    have hmem : μ ∈ Yᶜ.spectrumMultiset := Multiset.mem_of_le hC_sub hμ
    rw [hcspec, Multiset.mem_add, Multiset.mem_add, Multiset.mem_add, Multiset.mem_replicate,
      Multiset.mem_replicate, Multiset.mem_replicate, Multiset.mem_replicate] at hmem
    rcases hmem with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> tauto
  exact component_card_eq_of_regular_spectrum hh hC_conn hC_reg hC_mem

private lemma sum_card_connectedComponent_supp {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    ∑ c : G.ConnectedComponent, Fintype.card c.supp = Fintype.card V := by
  have e : V ≃ Σ c : G.ConnectedComponent, c.supp :=
    { toFun := fun v ↦ ⟨G.connectedComponentMk v, ⟨v, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by cases hv; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]

private lemma exists_unique_small_connectedComponent {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] [∀ c : (Yᶜ).ConnectedComponent, Fintype c.supp]
    (hcos : (XGraph h r).AreCospectral Y) :
    ∃ c₀ : (Yᶜ).ConnectedComponent,
      ∀ c : (Yᶜ).ConnectedComponent, c = c₀ ↔ Fintype.card c.supp = h - 1 := by
  let _ : Fintype (Yᶜ).ConnectedComponent := Fintype.ofFinite _
  let _ := Classical.decEq (Yᶜ).ConnectedComponent
  have hcardV : Fintype.card V = (r + 1) * h - 1 := by
    rw [← hcos.card_eq, card_XVertex (by omega) he]
  have hcc : Fintype.card (Yᶜ).ConnectedComponent = r + 1 := by
    convert card_connectedComponent_compl_of_areCospectral_xGraph hh he hr hcos
  let S_h : Finset (Yᶜ).ConnectedComponent :=
    Finset.univ.filter fun c ↦ Fintype.card c.supp = h
  let S_h1 : Finset (Yᶜ).ConnectedComponent :=
    Finset.univ.filter fun c ↦ Fintype.card c.supp = h - 1
  have hdisj : Disjoint S_h S_h1 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [S_h, S_h1, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
    omega
  have hunion : S_h ∪ S_h1 = Finset.univ := by
    ext c
    simp only [S_h, S_h1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact (card_connectedComponent_supp_eq_of_areCospectral_xGraph hh he hr hcos c).symm
  have hcard_split : S_h.card + S_h1.card = r + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcc]
  have hsum_split :
      (∑ c ∈ S_h, Fintype.card c.supp) + (∑ c ∈ S_h1, Fintype.card c.supp) =
        (r + 1) * h - 1 := by
    rw [← Finset.sum_union hdisj, hunion, sum_card_connectedComponent_supp, hcardV]
  have hsum_h : ∑ c ∈ S_h, Fintype.card c.supp = S_h.card * h := by
    rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const,
      smul_eq_mul]
  have hsum_h1 : ∑ c ∈ S_h1, Fintype.card c.supp = S_h1.card * (h - 1) := by
    rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const,
      smul_eq_mul]
  rw [hsum_h, hsum_h1] at hsum_split
  have hsum_Z :
      (S_h.card : ℤ) * (h : ℤ) + (S_h1.card : ℤ) * ((h : ℤ) - 1) =
        ((r + 1 : ℕ) : ℤ) * (h : ℤ) - 1 := by
    have h1 : 1 ≤ h := by omega
    have hr1 : 1 ≤ (r + 1) * h := by nlinarith
    have hZ : ((S_h.card * h + S_h1.card * (h - 1) : ℕ) : ℤ) = (((r + 1) * h - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hsum_split
    push_cast [Nat.cast_sub h1, Nat.cast_sub hr1] at hZ
    exact hZ
  have hcard_Z : (S_h.card : ℤ) + (S_h1.card : ℤ) = ((r + 1 : ℕ) : ℤ) := by
    exact_mod_cast hcard_split
  have ht_Z : (S_h.card : ℤ) = (r : ℤ) := by
    have hdiff : (S_h.card : ℤ) * (h : ℤ) + ((r : ℤ) + 1 - (S_h.card : ℤ)) * ((h : ℤ) - 1) =
        ((r : ℤ) + 1) * (h : ℤ) - 1 := by
      have : (S_h1.card : ℤ) = (r : ℤ) + 1 - (S_h.card : ℤ) := by push_cast at hcard_Z; linarith
      rw [this] at hsum_Z
      push_cast at hsum_Z ⊢
      exact hsum_Z
    linarith
  have hSh_card : S_h.card = r := by exact_mod_cast ht_Z
  have hSh1_card : S_h1.card = 1 := by omega
  obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hSh1_card
  have hc₀_mem : c₀ ∈ S_h1 := hc₀_eq ▸ Finset.mem_singleton_self c₀
  refine ⟨c₀, fun c ↦ ?_⟩
  constructor
  · rintro rfl
    exact (Finset.mem_filter.mp hc₀_mem).2
  · intro hcard_c
    have hmem : c ∈ S_h1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcard_c⟩
    rw [hc₀_eq, Finset.mem_singleton] at hmem
    exact hmem

private lemma nonempty_iso_top_of_isRegularOfDegree_card_sub_one {U : Type*} [Fintype U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {n : ℕ} (hcard : Fintype.card U = n)
    (hreg : G.IsRegularOfDegree (n - 1)) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin n))) := by
  classical
  have hGtop : G = ⊤ := by
    ext u v
    constructor
    · intro hadj
      exact (top_adj u v).mpr (G.ne_of_adj hadj)
    · intro huv
      rw [top_adj] at huv
      have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_erase]
        rw [mem_neighborFinset] at hw
        exact ⟨hw.ne.symm, Finset.mem_univ w⟩
      have hcard_nb : (Finset.univ.erase u).card ≤ (G.neighborFinset u).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard,
          card_neighborFinset_eq_degree, hreg u]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard_nb
      rw [← mem_neighborFinset, heq, Finset.mem_erase]
      exact ⟨huv.symm, Finset.mem_univ v⟩
  subst hGtop
  exact ⟨Iso.completeGraph (Fintype.equivOfCardEq (by simp [hcard]))⟩

end PartTwo

/-! ### 4. Part (3): Cocktail Party Components and Main Spectral Determination Theorem -/

section PartThree

private def complIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [compl_adj, e.map_rel_iff]

private def complComplIso {V : Type*} (G : SimpleGraph V) : Gᶜᶜ ≃g G where
  toEquiv := Equiv.refl V
  map_rel_iff' {u v} := by rw [compl_compl]; rfl

private lemma nonempty_iso_cocktailPartyGraph_of_isRegularOfDegree_sub_two {h : ℕ} (hh : 4 ≤ h)
    (he : Even h) {U : Type*} [Fintype U] {G : SimpleGraph U}
    [DecidableRel G.Adj] (hcard : Fintype.card U = h) (hreg : G.IsRegularOfDegree (h - 2)) :
    Nonempty (G ≃g cocktailPartyGraph (h / 2)) := by
  let _ := Classical.decEq U
  have hcreg : Gᶜ.IsRegularOfDegree 1 := by
    have hc := hreg.compl
    have hsub : Fintype.card U - 1 - (h - 2) = 1 := by omega
    rwa [hsub] at hc
  have hcard2 : Fintype.card U = 2 * (h / 2) := by
    obtain ⟨m, rfl⟩ := he
    omega
  obtain ⟨ePM⟩ := nonempty_iso_perfectMatchingGraph_of_isRegularOfDegree_one hcreg hcard2
  have eGc : Gᶜ ≃g perfectMatchingGraph (h / 2) := ePM.symm
  exact ⟨((complComplIso G).symm.trans (complIso eGc)).trans
    (perfectMatchingGraphComplIsoCocktailParty (h / 2))⟩

/-- Part (3) of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, if `Y` is cospectral
with `XGraph h r`, then `Yᶜ` is isomorphic to
`(⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))`. -/
theorem compl_iso_top_sum_repSum_cocktailParty_of_areCospectral_xGraph {h r : ℕ} (hh : 4 ≤ h)
    (he : Even h) (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V] {Y : SimpleGraph V}
    [DecidableRel Y.Adj] (hcos : (XGraph h r).AreCospectral Y) :
    Nonempty (Yᶜ ≃g
      (⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2))) := by
  classical
  obtain ⟨c₀, hc₀_iff⟩ := exists_unique_small_connectedComponent hh he hr hcos
  have hcreg := compl_isRegularOfDegree_of_areCospectral_xGraph hh he hr hcos
  have hc₀_card : Fintype.card c₀.supp = h - 1 := (hc₀_iff c₀).mp rfl
  have hc₀_reg : (Yᶜ.induce c₀.supp).IsRegularOfDegree (h - 1 - 1) := by
    rw [show h - 1 - 1 = h - 2 by omega]
    convert isRegularOfDegree_induce_connectedComponent hcreg c₀
  obtain ⟨e₀⟩ := nonempty_iso_top_of_isRegularOfDegree_card_sub_one hc₀_card hc₀_reg
  let Other := {c : (Yᶜ).ConnectedComponent // c ≠ c₀}
  have hcc : Fintype.card (Yᶜ).ConnectedComponent = r + 1 :=
    card_connectedComponent_compl_of_areCospectral_xGraph hh he hr hcos
  have hOther_card : Fintype.card Other = r := by
    have eOpt : Option Other ≃ (Yᶜ).ConnectedComponent :=
      { toFun := fun o ↦ match o with | none => c₀ | some x => x.1
        invFun := fun c ↦ if hc : c = c₀ then none else some ⟨c, hc⟩
        left_inv := fun o ↦ by
          rcases o with _ | ⟨c, hc⟩
          · simp
          · simp [hc]
        right_inv := fun c ↦ by
          by_cases hc : c = c₀
          · simp [hc]
          · simp [hc] }
    have hcard_opt := Fintype.card_congr eOpt
    rw [Fintype.card_option, hcc] at hcard_opt
    omega
  let eH : Fin r ≃ Other := (Fintype.equivFinOfCardEq hOther_card).symm
  have heH_iso :
      ∀ i : Fin r, Nonempty ((Yᶜ.induce (eH i).1.supp) ≃g cocktailPartyGraph (h / 2)) :=
    fun i ↦ by
      have hcard_i : Fintype.card (eH i).1.supp = h := by
        rcases card_connectedComponent_supp_eq_of_areCospectral_xGraph hh he hr hcos (eH i).1 with
          hs | hs
        · exact absurd ((hc₀_iff (eH i).1).mpr hs) (eH i).2
        · exact hs
      have hreg_i : (Yᶜ.induce (eH i).1.supp).IsRegularOfDegree (h - 2) := by
        convert isRegularOfDegree_induce_connectedComponent hcreg (eH i).1
      exact nonempty_iso_cocktailPartyGraph_of_isRegularOfDegree_sub_two hh he hcard_i hreg_i
  let eᵢ : ∀ i : Fin r, (Yᶜ.induce (eH i).1.supp) ≃g cocktailPartyGraph (h / 2) :=
    fun i ↦ Classical.choice (heH_iso i)
  let toFun : (Σ c : (Yᶜ).ConnectedComponent, c.supp) →
      Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Bool)) := fun ⟨c, x⟩ ↦
    if hc : c = c₀ then
      .inl (e₀ ⟨x.1, x.2.trans hc⟩)
    else
      let i := eH.symm ⟨c, hc⟩
      .inr (i, eᵢ i ⟨x.1, x.2.trans (congrArg Subtype.val (eH.apply_symm_apply ⟨c, hc⟩)).symm⟩)
  let invFun : Fin (h - 1) ⊕ (Fin r × (Fin (h / 2) × Bool)) →
      (Σ c : (Yᶜ).ConnectedComponent, c.supp)
    | .inl u => ⟨c₀, e₀.symm u⟩
    | .inr (i, p) => ⟨(eH i).1, (eᵢ i).symm p⟩
  have hto_c₀ : ∀ x : c₀.supp, toFun ⟨c₀, x⟩ = .inl (e₀ x) := fun x ↦ by
    dsimp only [toFun]
    split_ifs with hc
    · rfl
    · exact absurd rfl hc
  have hto_ne : ∀ (i : Fin r) (x : (eH i).1.supp),
      toFun ⟨(eH i).1, x⟩ = .inr (i, eᵢ i x) := fun i x ↦ by
    dsimp only [toFun]
    split_ifs with hc
    · exact absurd hc (eH i).2
    · have hsub_other : (⟨(eH i).1, hc⟩ : Other) = eH i := Subtype.ext rfl
      have hisym : eH.symm ⟨(eH i).1, hc⟩ = i := by
        rw [hsub_other, eH.symm_apply_apply]
      congr 1
      refine Prod.ext hisym ?_
      have hcast_e : ∀ j : Fin r, j = i →
          ∀ y : (eH j).1.supp, y.1 = x.1 → eᵢ j y = eᵢ i x := by
        rintro j rfl y hy
        exact congrArg (eᵢ j) (Subtype.ext hy)
      exact hcast_e (eH.symm ⟨(eH i).1, hc⟩) hisym _ rfl
  have hleft : ∀ p, invFun (toFun p) = p := by
    rintro ⟨c, x⟩
    rcases eq_or_ne c c₀ with rfl | hc
    · rw [hto_c₀]
      dsimp only [invFun]
      rw [e₀.symm_apply_apply]
    · obtain ⟨i, hi⟩ : ∃ i : Fin r, c = (eH i).1 :=
        ⟨eH.symm ⟨c, hc⟩, (congrArg Subtype.val (eH.apply_symm_apply ⟨c, hc⟩)).symm⟩
      subst hi
      rw [hto_ne]
      dsimp only [invFun]
      rw [(eᵢ i).symm_apply_apply]
  have hright : ∀ q, toFun (invFun q) = q := by
    rintro (u | ⟨i, p⟩)
    · dsimp only [invFun]
      rw [hto_c₀, e₀.apply_symm_apply]
    · dsimp only [invFun]
      rw [hto_ne, (eᵢ i).apply_symm_apply]
  let isoSubst :
      ((⊥ : SimpleGraph (Yᶜ).ConnectedComponent).subst (fun c ↦ Yᶜ.induce c.supp)) ≃g
        (⊤ : SimpleGraph (Fin (h - 1))) ⊕g repSum r (cocktailPartyGraph (h / 2)) :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := by
        rintro ⟨c₁, x₁⟩ ⟨c₂, x₂⟩
        dsimp only [Equiv.coe_fn_mk]
        rcases eq_or_ne c₁ c₀ with hc₁ | h₁ <;> rcases eq_or_ne c₂ c₀ with hc₂ | h₂
        · subst c₁; subst c₂
          rw [hto_c₀, hto_c₀, subst_adj_mk_same, sum_adj_inl, e₀.map_rel_iff]
        · subst c₁
          obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin r, c₂ = (eH i₂).1 :=
            ⟨eH.symm ⟨c₂, h₂⟩, (congrArg Subtype.val (eH.apply_symm_apply ⟨c₂, h₂⟩)).symm⟩
          subst hi₂
          rw [hto_c₀, hto_ne, subst_adj_mk_of_ne (eH i₂).2.symm, bot_adj]
          simp
        · subst c₂
          obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin r, c₁ = (eH i₁).1 :=
            ⟨eH.symm ⟨c₁, h₁⟩, (congrArg Subtype.val (eH.apply_symm_apply ⟨c₁, h₁⟩)).symm⟩
          subst hi₁
          rw [hto_ne, hto_c₀, subst_adj_mk_of_ne (eH i₁).2, bot_adj]
          simp
        · obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin r, c₁ = (eH i₁).1 :=
            ⟨eH.symm ⟨c₁, h₁⟩, (congrArg Subtype.val (eH.apply_symm_apply ⟨c₁, h₁⟩)).symm⟩
          obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin r, c₂ = (eH i₂).1 :=
            ⟨eH.symm ⟨c₂, h₂⟩, (congrArg Subtype.val (eH.apply_symm_apply ⟨c₂, h₂⟩)).symm⟩
          subst hi₁ hi₂
          rw [hto_ne, hto_ne]
          by_cases hi : i₁ = i₂
          · subst hi
            rw [subst_adj_mk_same, sum_adj_inr, repSum_adj]
            exact ⟨fun h ↦ ((eᵢ i₁).map_rel_iff).mp h.2,
              fun h ↦ ⟨rfl, ((eᵢ i₁).map_rel_iff).mpr h⟩⟩
          · have hne : (eH i₁).1 ≠ (eH i₂).1 := fun h ↦ hi (eH.injective (Subtype.ext h))
            rw [subst_adj_mk_of_ne hne, bot_adj, sum_adj_inr, repSum_adj]
            simp [hi] }
  exact ⟨(isoSubstBotConnectedComponent Yᶜ).trans isoSubst⟩

/-- Case `4 ≤ h` of Theorem `\label{thm:DS-Xhr}`: for even `h ≥ 4` and `r ≥ 1`, `XGraph h r` is
determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_XGraph_of_four_le {h r : ℕ} (hh : 4 ≤ h) (he : Even h)
    (hr : 1 ≤ r) :
    (XGraph h r).IsDeterminedBySpectrum := by
  rw [SimpleGraph.isDeterminedBySpectrum_def]
  intro m Y _ hcos
  obtain ⟨eYc⟩ := compl_iso_top_sum_repSum_cocktailParty_of_areCospectral_xGraph hh he hr hcos
  have eCompl : (XGraph h r)ᶜ ≃g Yᶜ := (xGraphComplIso h r).trans eYc.symm
  exact ⟨((complComplIso (XGraph h r)).symm.trans (complIso eCompl)).trans (complComplIso Y)⟩

/-- Main theorem (**Theorem `\label{thm:DS-Xhr}`**): for every even `h ≥ 2` and `r ≥ 1`, the
integral regular graph `XGraph h r` is uniquely determined by its adjacency spectrum. -/
theorem isDeterminedBySpectrum_XGraph {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r) :
    (XGraph h r).IsDeterminedBySpectrum := by
  obtain ⟨k, rfl⟩ := he
  have hk : 1 ≤ k := by omega
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · exact isDeterminedBySpectrum_XGraph_two r
  · exact isDeterminedBySpectrum_XGraph_of_four_le (by omega) ⟨k, rfl⟩ hr

/-- Universe-polymorphic form of Theorem `\label{thm:DS-Xhr}`: any finite simple graph `Y` on an
arbitrary universe `W` that is cospectral with `XGraph h r` (`2 ≤ h`, `Even h`, `1 ≤ r`) is
isomorphic to `XGraph h r`. -/
theorem iso_xGraph_of_areCospectral {h r : ℕ} (hh : 2 ≤ h) (he : Even h) (hr : 1 ≤ r)
    {W : Type*} [Fintype W] [DecidableEq W] (Y : SimpleGraph W) [DecidableRel Y.Adj]
    (hcos : Y.AreCospectral (XGraph h r)) :
    Nonempty (Y ≃g XGraph h r) :=
  ⟨((SimpleGraph.isDeterminedBySpectrum_iff_forall (XGraph h r)).mp
    (isDeterminedBySpectrum_XGraph hh he hr) Y hcos.symm).some.symm⟩

end PartThree

end Papers.arxiv_2609_25957
