module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Julin, Giampiero Palatucci, "A
   counterexample to the fractional Michael-Simon inequality", arXiv:2610.27973,
   https://arxiv.org/abs/2610.27973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import PaperLib.Geometry.FractionalPerimeter.Interpolation
public import PaperLib.Geometry.SmoothBoundary.Basic

import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Concentric Annular Variational Family and Interpolation

This module formalizes under standard Lean axioms the Euclidean $BV$--$W^{s,1}$ interpolation
and $L^1$-continuity specialization, the compact radial simplex $\mathbf{J}_R^{(N)}$, the
concentric annular family $A(\mathbf{r})$ with its alternating ball-indicator representation,
$L^1$-Lipschitz bound, uniform classical perimeter bound, and existence of fractional-perimeter
maximizers.

## Main declarations

* `Papers.arxiv_2610_27973.w1sGagliardo_le_l1_mul_totalVariation_ennreal`,
  `Papers.arxiv_2610_27973.toReal_w1sGagliardo_le_l1_mul_totalVariation`,
  `Papers.arxiv_2610_27973.w1sGagliardo_le_l1_mul_totalVariation`: whole-space $BV$--$W^{s,1}$
  Gagliardo interpolation for `TauCeti.gagliardoEnergy 1 s Set.univ` on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2610_27973.toReal_fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow`,
  `Papers.arxiv_2610_27973.fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow`,
  `Papers.arxiv_2610_27973.tendsto_fractionalPerimeter_of_tendsto_l1`: fractional-classical
  perimeter interpolation and $L^1$-continuity under uniform perimeter bounds on `ℝⁿ`.
* `Papers.arxiv_2610_27973.radialSimplex`, `Papers.arxiv_2610_27973.singleBallConfig`,
  `Papers.arxiv_2610_27973.annularSet`: the compact simplex $\mathbf{J}_R^{(N)}$ of ordered radii
  ending at $R$ and the associated union of concentric open spherical shells $A(\mathbf{r})$,
  together with the alternating ball-indicator identity, $L^1$-Lipschitz bound, and classical
  perimeter bound.
* `Papers.arxiv_2610_27973.continuousOn_toReal_nonlocalInteraction_annularSet`,
  `Papers.arxiv_2610_27973.exists_maximizer_radialSimplex`: continuity of the fractional
  perimeter on `radialSimplex N R` and existence of a maximizer exceeding the single-ball energy.

## Source correspondence

* `Julin-Palatucci_MS-fractional.tex`:
  * `\label{lem_interpol}`, `\label{eq_BV}` (lines 171--194)
  * `\label{eq_annuli}`, `\label{ball-rapp}` (lines 197--215, 228--231)
  * `\label{lemma_max}` continuity & existence part (lines 217--244)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27973

open Bornology Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology symmDiff

/-! ### Section 1: Euclidean $BV$--$W^{s,1}$ Interpolation and $L^1$-Continuity -/

section Interpolation

private theorem nontrivial_euclid {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at this

/-- Extended-nonnegative-real whole-space $BV$--$W^{s,1}$ interpolation inequality on
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 < s < 1`). -/
theorem w1sGagliardo_le_l1_mul_totalVariation_ennreal {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Integrable u volume) :
    TauCeti.gagliardoEnergy 1 s Set.univ u ≤
      ENNReal.ofReal (MeasureTheory.bvGagliardoConst n s) *
        (∫⁻ x, ‖u x‖ₑ) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u) ^ s := by
  have := nontrivial_euclid hn
  simpa [finrank_euclideanSpace_fin] using
    MeasureTheory.gagliardoEnergy_one_univ_le_l1_rpow_mul_totalVariation_rpow hs0 hs1 hu

/-- Real-valued whole-space $BV$--$W^{s,1}$ interpolation inequality with explicit constant
`MeasureTheory.bvGagliardoConst n s` on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 < s < 1`). -/
theorem toReal_w1sGagliardo_le_l1_mul_totalVariation {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : Integrable u volume) (hV : TauCeti.totalVariationOn volume ⊤ u < ⊤) :
    (TauCeti.gagliardoEnergy 1 s Set.univ u).toReal ≤
      MeasureTheory.bvGagliardoConst n s * (∫ x, |u x|) ^ (1 - s) *
        (TauCeti.totalVariationOn volume ⊤ u).toReal ^ s := by
  have := nontrivial_euclid hn
  simpa [finrank_euclideanSpace_fin] using
    MeasureTheory.toReal_gagliardoEnergy_one_univ_le_of_integrable hs0 hs1 hu hV

/-- Whole-space $BV$--$W^{s,1}$ interpolation inequality on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`,
`0 < s < 1`): there exists a constant `C > 0` depending only on `n` and `s` such that every
integrable function of bounded variation satisfies
`[u]_{W^{s,1}} ≤ C ‖u‖_{L^1}^{1-s} |Du|(ℝⁿ)^s`. -/
theorem w1sGagliardo_le_l1_mul_totalVariation {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
      Integrable u volume → TauCeti.totalVariationOn volume ⊤ u < ⊤ →
        (TauCeti.gagliardoEnergy 1 s Set.univ u).toReal ≤
          C * (∫ x, |u x|) ^ (1 - s) * (TauCeti.totalVariationOn volume ⊤ u).toReal ^ s :=
  ⟨MeasureTheory.bvGagliardoConst n s, MeasureTheory.bvGagliardoConst_pos hn hs0 hs1,
    fun _ hu hV ↦ toReal_w1sGagliardo_le_l1_mul_totalVariation hn hs0 hs1 hu hV⟩

/-- Explicit-constant fractional-classical perimeter interpolation on `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`, `0 < s < 1`) for sets of finite measure and finite perimeter. -/
theorem toReal_fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) (hvol : volume A < ⊤)
    (hper : TauCeti.perimeter volume ⊤ A < ⊤) :
    (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal ≤
      MeasureTheory.bvGagliardoConst n s / 2 *
        (volume.real A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A).toReal ^ s := by
  have := nontrivial_euclid hn
  simpa [finrank_euclideanSpace_fin] using
    MeasureTheory.toReal_nonlocalInteraction_compl_le_volume_rpow_mul_perimeter_rpow
      hs0 hs1 hA hvol hper

/-- Fractional-classical perimeter interpolation on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`,
`0 < s < 1`): there exists a constant `C > 0` depending only on `n` and `s` such that
`P_s(A) ≤ C |A|^{1-s} P(A)^s` for every null-measurable set of finite measure and finite
perimeter. -/
theorem fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      NullMeasurableSet A volume → volume A < ⊤ → TauCeti.perimeter volume ⊤ A < ⊤ →
        (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal ≤
          C * (volume.real A) ^ (1 - s) * (TauCeti.perimeter volume ⊤ A).toReal ^ s :=
  ⟨MeasureTheory.bvGagliardoConst n s / 2,
    half_pos (MeasureTheory.bvGagliardoConst_pos hn hs0 hs1),
    fun _ hA hvol hper ↦
      toReal_fractionalPerimeter_le_volume_rpow_mul_perimeter_rpow hn hs0 hs1 hA hvol hper⟩

/-- $L^1$-continuity of the fractional perimeter on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`,
`0 < s < 1`) under a uniform classical perimeter bound. -/
theorem tendsto_fractionalPerimeter_of_tendsto_l1 {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} {As : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    (hA : NullMeasurableSet A volume) (hAs : ∀ j, NullMeasurableSet (As j) volume)
    (hl1 : Tendsto (fun j ↦ ∫⁻ x, ‖(As j).indicator (fun _ ↦ (1 : ℝ)) x -
        A.indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) atTop (𝓝 0))
    (hper_bdd : ∃ M < ⊤, ∀ j, TauCeti.perimeter volume ⊤ (As j) ≤ M) :
    TauCeti.perimeter volume ⊤ A < ⊤ ∧
      MeasureTheory.nonlocalInteraction s A Aᶜ < ⊤ ∧
      Tendsto (fun j ↦ (MeasureTheory.nonlocalInteraction s (As j) (As j)ᶜ).toReal)
        atTop (𝓝 (MeasureTheory.nonlocalInteraction s A Aᶜ).toReal) := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rwa [finrank_euclideanSpace_fin]
  exact MeasureTheory.tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1
    hd hs0 hs1 hA hAs hl1 hper_bdd

end Interpolation

/-! ### Section 2: Radial Configuration Simplex and Concentric Annular Sets -/

section RadialSimplexAndAnnuli

/-- The compact simplex $\mathbf{J}_R^{(N)}$ of ordered nonnegative radial configurations
`0 ≤ r_0 ≤ ⋯ ≤ r_{N-1} = R` in `Fin N → ℝ`. -/
def radialSimplex (N : ℕ) (R : ℝ) : Set (Fin N → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ Monotone r ∧ ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R}

/-- Unfolding identity for `radialSimplex`. -/
theorem radialSimplex_def (N : ℕ) (R : ℝ) :
    radialSimplex N R =
      {r | (∀ i, 0 ≤ r i) ∧ Monotone r ∧
        ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R} :=
  rfl

/-- Characterization of membership in `radialSimplex`. -/
@[simp, grind =]
theorem mem_radialSimplex_iff {N : ℕ} {R : ℝ} {r : Fin N → ℝ} :
    r ∈ radialSimplex N R ↔
      (∀ i, 0 ≤ r i) ∧ Monotone r ∧
        ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R :=
  Iff.rfl

theorem radialSimplex_nonneg {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) (i : Fin N) : 0 ≤ r i :=
  hr.1 i

theorem radialSimplex_monotone {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) : Monotone r :=
  hr.2.1

theorem radialSimplex_last {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) (h : 0 < N) :
    r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R :=
  hr.2.2 h

theorem radialSimplex_le {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) (i : Fin N) : r i ≤ R := by
  have hN : 0 < N := i.pos
  have hle : i ≤ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Fin.mk_le_mk.mpr (by omega)
  exact (hr.2.1 hle).trans_eq (hr.2.2 hN)

/-- Every radial simplex `radialSimplex N R` is closed in `Fin N → ℝ`. -/
theorem isClosed_radialSimplex (N : ℕ) (R : ℝ) : IsClosed (radialSimplex N R) := by
  have h1 : IsClosed {r : Fin N → ℝ | ∀ i, 0 ≤ r i} := by
    have heq : {r : Fin N → ℝ | ∀ i, 0 ≤ r i} = ⋂ i : Fin N, {r | 0 ≤ r i} := by
      ext r; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {r : Fin N → ℝ | Monotone r} := by
    have heq : {r : Fin N → ℝ | Monotone r} =
        ⋂ (i : Fin N) (j : Fin N) (_ : i ≤ j), {r | r i ≤ r j} := by
      ext r; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  have h3 : IsClosed {r : Fin N → ℝ |
      ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R} := by
    have heq : {r : Fin N → ℝ | ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R} =
        ⋂ h : 0 < N, {r | r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R} := by
      ext r; simp
    rw [heq]
    exact isClosed_iInter fun h ↦
      isClosed_eq (continuous_apply (⟨N - 1, Nat.sub_lt h zero_lt_one⟩ : Fin N)) continuous_const
  have heq : radialSimplex N R =
      {r : Fin N → ℝ | ∀ i, 0 ≤ r i} ∩
        ({r : Fin N → ℝ | Monotone r} ∩
          {r : Fin N → ℝ | ∀ h : 0 < N, r ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ = R}) := by
    ext r; simp [radialSimplex_def]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- Every radial simplex `radialSimplex N R` is compact in `Fin N → ℝ`. -/
theorem isCompact_radialSimplex (N : ℕ) (R : ℝ) : IsCompact (radialSimplex N R) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Set.Subsingleton.isCompact (Set.subsingleton_of_subsingleton)
  · rcases lt_or_ge R 0 with hR | hR
    · have hemp : radialSimplex N R = ∅ := by
        ext r
        simp only [mem_empty_iff_false, iff_false]
        intro hr
        have h0 := hr.1 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        have hlast := hr.2.2 hN
        linarith
      rw [hemp]
      exact isCompact_empty
    · refine IsCompact.of_isClosed_subset
        (isCompact_univ_pi fun _ : Fin N ↦ isCompact_Icc (a := (0 : ℝ)) (b := R))
        (isClosed_radialSimplex N R) fun r hr i _ ↦ ?_
      exact ⟨radialSimplex_nonneg hr i, radialSimplex_le hr i⟩

/-- Degenerate single-ball configuration `(0, …, 0, R)` in `Fin N → ℝ`. -/
def singleBallConfig (N : ℕ) (R : ℝ) : Fin N → ℝ :=
  fun i ↦ if i.1 + 1 < N then 0 else R

/-- Unfolding identity for `singleBallConfig`. -/
theorem singleBallConfig_def (N : ℕ) (R : ℝ) :
    singleBallConfig N R = fun i ↦ if i.1 + 1 < N then 0 else R :=
  rfl

@[simp]
theorem singleBallConfig_apply (N : ℕ) (R : ℝ) (i : Fin N) :
    singleBallConfig N R i = if i.1 + 1 < N then 0 else R :=
  rfl

/-- For `0 ≤ R`, `singleBallConfig N R` belongs to `radialSimplex N R`. -/
theorem singleBallConfig_mem_radialSimplex {N : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    singleBallConfig N R ∈ radialSimplex N R := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun hN ↦ ?_⟩
  · simp only [singleBallConfig_apply]
    split_ifs <;> linarith
  · simp only [singleBallConfig_apply]
    have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
    split_ifs with hi hj hj
    · exact le_rfl
    · exact hR
    · omega
    · exact le_rfl
  · simp only [singleBallConfig_apply]
    split_ifs with hlt
    · omega
    · rfl

/-- For `0 ≤ R`, `radialSimplex N R` is nonempty. -/
theorem nonempty_radialSimplex {N : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    (radialSimplex N R).Nonempty :=
  ⟨singleBallConfig N R, singleBallConfig_mem_radialSimplex hR⟩

/-- Radial dilation truncated at `R` preserves `radialSimplex N R` whenever `1 ≤ lam`. -/
theorem dilationTrunc_mem_radialSimplex {N : ℕ} {R lam : ℝ} {r : Fin N → ℝ}
    (hlam : 1 ≤ lam) (hr : r ∈ radialSimplex N R) :
    (fun i ↦ min (lam * r i) R) ∈ radialSimplex N R := by
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun hN ↦ ?_⟩
  · exact le_min (mul_nonneg hlam0 (radialSimplex_nonneg hr i))
      ((radialSimplex_nonneg hr i).trans (radialSimplex_le hr i))
  · exact min_le_min_right R (mul_le_mul_of_nonneg_left (hr.2.1 hij) hlam0)
  · have hlast := radialSimplex_last hr hN
    have hR0 : 0 ≤ R := hlast ▸ radialSimplex_nonneg hr ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    dsimp only
    rw [hlast]
    exact min_eq_right (le_mul_of_one_le_left hR0 hlam)

/-- Post-composition with any map `f : ℝ → ℝ` monotone on `[0, R]` fixing `0` and `R` preserves
`radialSimplex N R`. -/
theorem comp_mem_radialSimplex {N : ℕ} {R : ℝ} {r : Fin N → ℝ} {f : ℝ → ℝ}
    (hr : r ∈ radialSimplex N R) (hf0 : f 0 = 0) (hfR : f R = R)
    (hmono : MonotoneOn f (Icc 0 R)) :
    f ∘ r ∈ radialSimplex N R := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun hN ↦ ?_⟩
  · have hri0 : 0 ≤ r i := radialSimplex_nonneg hr i
    have hriR : r i ≤ R := radialSimplex_le hr i
    rw [Function.comp_apply, ← hf0]
    exact hmono ⟨le_rfl, hri0.trans hriR⟩ ⟨hri0, hriR⟩ hri0
  · exact hmono ⟨radialSimplex_nonneg hr i, radialSimplex_le hr i⟩
      ⟨radialSimplex_nonneg hr j, radialSimplex_le hr j⟩ (hr.2.1 hij)
  · simp [Function.comp_apply, radialSimplex_last hr hN, hfR]

variable {n : ℕ}

/-- The concentric annular open set
$A(\mathbf{r}) = \bigcup_{j=0}^{N/2 - 1} (B_{r_{2j+1}} \setminus \overline{B}_{r_{2j}})$ in
`EuclideanSpace ℝ (Fin n)`. -/
def annularSet {N : ℕ} (r : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ j : Fin (N / 2),
    (Metric.ball 0 (r ⟨2 * j.1 + 1, by omega⟩) \
      Metric.closedBall 0 (r ⟨2 * j.1, by omega⟩))

/-- Unfolding identity for `annularSet`. -/
theorem annularSet_def {N : ℕ} (r : Fin N → ℝ) :
    annularSet (n := n) r =
      ⋃ j : Fin (N / 2),
        (Metric.ball 0 (r ⟨2 * j.1 + 1, by omega⟩) \
          Metric.closedBall 0 (r ⟨2 * j.1, by omega⟩)) :=
  rfl

/-- Characterization of membership in `annularSet` via radial norm inequalities. -/
@[simp]
theorem mem_annularSet_iff {N : ℕ} {r : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ annularSet (n := n) r ↔
      ∃ j : Fin (N / 2),
        r ⟨2 * j.1, by omega⟩ < ‖x‖ ∧ ‖x‖ < r ⟨2 * j.1 + 1, by omega⟩ := by
  simp only [annularSet_def, mem_iUnion, Set.mem_sdiff, mem_ball_zero_iff,
    mem_closedBall_zero_iff, not_le]
  exact exists_congr fun _ ↦ and_comm

/-- Every `annularSet r` is open. -/
theorem isOpen_annularSet {N : ℕ} (r : Fin N → ℝ) : IsOpen (annularSet (n := n) r) :=
  isOpen_iUnion fun _ ↦ isOpen_ball.sdiff isClosed_closedBall

/-- Every `annularSet r` is measurable. -/
theorem measurableSet_annularSet {N : ℕ} (r : Fin N → ℝ) :
    MeasurableSet (annularSet (n := n) r) :=
  (isOpen_annularSet r).measurableSet

/-- For `r ∈ radialSimplex N R`, `annularSet r ⊆ Metric.ball 0 R`. -/
theorem annularSet_subset_ball {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) :
    annularSet (n := n) r ⊆ Metric.ball 0 R := by
  intro x hx
  rcases mem_annularSet_iff.mp hx with ⟨j, _, hlt⟩
  rw [mem_ball_zero_iff]
  exact hlt.trans_le (radialSimplex_le hr ⟨2 * j.1 + 1, by omega⟩)

/-- Radial $O(n)$-symmetry of `annularSet r`. -/
theorem annularSet_radial {N : ℕ} (r : Fin N → ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ = ‖y‖) :
    x ∈ annularSet r ↔ y ∈ annularSet r := by
  simp only [mem_annularSet_iff, hxy]

/-- Exact set description of `annularSet (singleBallConfig N R)` as the punctured ball
`Metric.ball 0 R \ {0}` for `2 ≤ N`, `Even N`, and `0 < R`. -/
theorem annularSet_singleBallConfig_eq {N : ℕ} {R : ℝ}
    (hN : 2 ≤ N) (hEven : Even N) (_hR : 0 < R) :
    annularSet (n := n) (singleBallConfig N R) = Metric.ball 0 R \ {0} := by
  have h2div : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  ext x
  simp only [mem_annularSet_iff, singleBallConfig_apply, Set.mem_sdiff, mem_ball_zero_iff,
    mem_singleton_iff, ← norm_pos_iff]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    have hlt1 : 2 * j.1 + 1 < N := by omega
    split_ifs at hj1 hj2 <;> first | exact ⟨hj2, hj1⟩ | omega | linarith
  · rintro ⟨hxR, hx0⟩
    refine ⟨⟨N / 2 - 1, by omega⟩, ?_, ?_⟩ <;> dsimp only [Fin.val_mk] <;> split_ifs <;>
      first | exact hx0 | exact hxR | omega

private theorem volume_sphere_eq_zero (hn : 1 ≤ n) (ρ : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) = 0 := by
  have := nontrivial_euclid hn
  have hae := (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball 0 ρ
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      Metric.closedBall 0 ρ \ Metric.ball 0 ρ := by
    intro x hx; exact ⟨hx.le, not_lt_of_ge hx.ge⟩
  exact measure_mono_null hsub (ae_eq_set.mp hae).1

/-- For `1 ≤ n`, `2 ≤ N`, `Even N`, and `0 < R`, `annularSet (singleBallConfig N R)` coincides
almost everywhere with `Metric.ball 0 R`. -/
theorem annularSet_singleBallConfig_ae_eq_ball (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    (hN : 2 ≤ N) (hEven : Even N) (hR : 0 < R) :
    annularSet (n := n) (singleBallConfig N R) =ᵐ[volume] Metric.ball 0 R := by
  have := nontrivial_euclid hn
  rw [annularSet_singleBallConfig_eq hN hEven hR, ae_eq_set]
  refine ⟨by simp, ?_⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R \ (Metric.ball 0 R \ {0}) ⊆ {0} := by
    intro x hx
    simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hx
    exact hx.2 hx.1
  exact measure_mono_null hsub (measure_singleton 0)

private def evenPairEquiv {N : ℕ} (hEven : Even N) : Fin (N / 2) × Fin 2 ≃ Fin N where
  toFun p := ⟨2 * p.1.1 + p.2.1, by have := Nat.two_mul_div_two_of_even hEven; omega⟩
  invFun i := (⟨i.1 / 2, by have := Nat.two_mul_div_two_of_even hEven; omega⟩,
    ⟨i.1 % 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨j, hj⟩, ⟨b, hb⟩⟩
    ext <;> simp <;> omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    ext
    simp
    omega

private theorem sum_fin_even_pairs {α : Type*} [AddCommMonoid α] {N : ℕ} (hEven : Even N)
    (g : Fin N → α) :
    ∑ i : Fin N, g i =
      ∑ j : Fin (N / 2), (g ⟨2 * j.1, by have := Nat.two_mul_div_two_of_even hEven; omega⟩ +
        g ⟨2 * j.1 + 1, by have := Nat.two_mul_div_two_of_even hEven; omega⟩) := by
  rw [← Equiv.sum_comp (evenPairEquiv hEven), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Almost-everywhere alternating ball-indicator representation of `annularSet r` for `1 ≤ n`,
`Even N`, and monotone `r` (in particular any `r ∈ radialSimplex N R`). -/
theorem indicator_annularSet_ae_eq_of_monotone (hn : 1 ≤ n) {N : ℕ} (hEven : Even N)
    {r : Fin N → ℝ} (hmono : Monotone r) :
    (annularSet (n := n) r).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume]
      ∑ i : Fin N,
        (-1 : ℝ) ^ (i.1 + 1) • (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)).indicator 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := ⋃ i : Fin N, Metric.sphere 0 (r i)
  have hS_null : volume S = 0 :=
    measure_iUnion_null fun i ↦ volume_sphere_eq_zero hn (r i)
  have h2div : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even hEven
  filter_upwards [compl_mem_ae_iff.mpr hS_null] with x hxS
  have hx_ne : ∀ i : Fin N, ‖x‖ ≠ r i := fun i h ↦
    hxS (mem_iUnion.mpr ⟨i, by simpa [mem_sphere_zero_iff_norm] using h⟩)
  rw [Finset.sum_apply, sum_fin_even_pairs hEven]
  let shell : Fin (N / 2) → Set E := fun j ↦
    Metric.ball 0 (r ⟨2 * j.1 + 1, by omega⟩) \ Metric.closedBall 0 (r ⟨2 * j.1, by omega⟩)
  have hshell_eq : ∀ j : Fin (N / 2),
      ((-1 : ℝ) ^ (2 * j.1 + 1) •
          (Metric.ball (0 : E) (r ⟨2 * j.1, by omega⟩)).indicator (fun _ ↦ (1 : ℝ)) x) +
        ((-1 : ℝ) ^ (2 * j.1 + 1 + 1) •
          (Metric.ball (0 : E) (r ⟨2 * j.1 + 1, by omega⟩)).indicator (fun _ ↦ (1 : ℝ)) x) =
        (shell j).indicator (fun _ ↦ (1 : ℝ)) x := by
    intro j
    have hp1 : (-1 : ℝ) ^ (2 * j.1 + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hp2 : (-1 : ℝ) ^ (2 * j.1 + 1 + 1) = 1 := by
      have he : 2 * j.1 + 1 + 1 = 2 * (j.1 + 1) := by omega
      rw [he, pow_mul, neg_one_sq, one_pow]
    rw [hp1, hp2, neg_one_smul, one_smul]
    have hab : r ⟨2 * j.1, by omega⟩ ≤ r ⟨2 * j.1 + 1, by omega⟩ :=
      hmono (Fin.mk_le_mk.mpr (by omega))
    have hxa : ‖x‖ ≠ r ⟨2 * j.1, by omega⟩ := hx_ne ⟨2 * j.1, by omega⟩
    by_cases h1 : ‖x‖ < r ⟨2 * j.1, by omega⟩
    · have h2 : ‖x‖ < r ⟨2 * j.1 + 1, by omega⟩ := h1.trans_le hab
      have hnot : x ∉ shell j := fun hm ↦ hm.2 (mem_closedBall_zero_iff.mpr h1.le)
      simp [h1, h2, indicator_of_notMem hnot]
    · have h1' : r ⟨2 * j.1, by omega⟩ < ‖x‖ := lt_of_le_of_ne (not_lt.mp h1) hxa.symm
      by_cases h2 : ‖x‖ < r ⟨2 * j.1 + 1, by omega⟩
      · have hmem : x ∈ shell j :=
          ⟨mem_ball_zero_iff.mpr h2, fun hc ↦ (not_le_of_gt h1') (mem_closedBall_zero_iff.mp hc)⟩
        simp [h1, h2, indicator_of_mem hmem]
      · have hnot : x ∉ shell j := fun hm ↦ h2 (mem_ball_zero_iff.mp hm.1)
        simp [h1, h2, indicator_of_notMem hnot]
  have hsum_shells :
      (annularSet (n := n) r).indicator (fun _ ↦ (1 : ℝ)) x =
        ∑ j : Fin (N / 2), (shell j).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases hxA : x ∈ annularSet (n := n) r
    · rcases mem_annularSet_iff.mp hxA with ⟨j₀, hj₀1, hj₀2⟩
      rw [indicator_of_mem hxA, Finset.sum_eq_single j₀]
      · have hmem : x ∈ shell j₀ :=
          ⟨mem_ball_zero_iff.mpr hj₀2,
            fun hc ↦ (not_le_of_gt hj₀1) (mem_closedBall_zero_iff.mp hc)⟩
        simp [indicator_of_mem hmem]
      · intro j _ hjne
        have hnot : x ∉ shell j := by
          intro hm
          have hm1 : r ⟨2 * j.1, by omega⟩ < ‖x‖ :=
            not_le.mp fun hc ↦ hm.2 (mem_closedBall_zero_iff.mpr hc)
          have hm2 : ‖x‖ < r ⟨2 * j.1 + 1, by omega⟩ := mem_ball_zero_iff.mp hm.1
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
          · have hle : r ⟨2 * j.1 + 1, by omega⟩ ≤ r ⟨2 * j₀.1, by omega⟩ :=
              hmono (Fin.mk_le_mk.mpr (by omega))
            linarith
          · have hle : r ⟨2 * j₀.1 + 1, by omega⟩ ≤ r ⟨2 * j.1, by omega⟩ :=
              hmono (Fin.mk_le_mk.mpr (by omega))
            linarith
        simp [indicator_of_notMem hnot]
      · simp
    · rw [indicator_of_notMem hxA, eq_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : x ∉ shell j := fun hm ↦ hxA (mem_iUnion.mpr ⟨j, hm⟩)
      simp [indicator_of_notMem hnot]
  rw [hsum_shells]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (hshell_eq j).symm

/-- Almost-everywhere alternating ball-indicator representation of `annularSet r` for
`r ∈ radialSimplex N R` (`1 ≤ n`, `Even N`). -/
theorem indicator_annularSet_ae_eq (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    (annularSet (n := n) r).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[volume]
      ∑ i : Fin N,
        (-1 : ℝ) ^ (i.1 + 1) • (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)).indicator 1 :=
  indicator_annularSet_ae_eq_of_monotone hn hEven (radialSimplex_monotone hr)

lemma volume_real_ball_of_nonneg (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ) =
      ρ ^ n * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  · simpa [finrank_euclideanSpace_fin] using
      (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_real_ball_of_pos 0 hpos

private theorem lintegral_enorm_ball_indicator_sub (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ‖(Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 b).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ =
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        |a ^ n - b ^ n|) := by
  let E := EuclideanSpace ℝ (Fin n)
  wlog hab : a ≤ b generalizing a b
  · have hsym := this hb ha (le_of_not_ge hab)
    have hcongr :
        (∫⁻ x : E, ‖(Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 b).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) =
        ∫⁻ x : E, ‖(Metric.ball 0 b).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := by
      refine lintegral_congr fun x ↦ ?_
      rw [← eNorm_neg, neg_sub]
    rw [hcongr, hsym, abs_sub_comm]
  have hsub : Metric.ball (0 : E) a ⊆ Metric.ball 0 b := ball_subset_ball hab
  have hpt : ∀ x : E,
      ‖(Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 b).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ =
        (Metric.ball (0 : E) b \ Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hxa : x ∈ Metric.ball (0 : E) a
    · simp [hxa, hsub hxa]
    · by_cases hxb : x ∈ Metric.ball (0 : E) b
      · have hxba : x ∈ Metric.ball (0 : E) b \ Metric.ball 0 a := ⟨hxb, hxa⟩
        simp [hxa, hxb, hxba]
      · simp [hxa, hxb]
  have hpt' : (fun x : E ↦
      ‖(Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 b).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) =
      (Metric.ball (0 : E) b \ Metric.ball 0 a).indicator (fun _ ↦ (1 : ℝ≥0∞)) :=
    funext hpt
  rw [hpt', lintegral_indicator (measurableSet_ball.diff measurableSet_ball), lintegral_const,
    Measure.restrict_apply_univ, one_mul]
  have hfin : volume (Metric.ball (0 : E) b \ Metric.ball 0 a) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset measure_ball_lt_top.ne
  rw [← ofReal_measureReal hfin,
    measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
    volume_real_ball_of_nonneg hn hb, volume_real_ball_of_nonneg hn ha,
    abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ ha hab n))]
  congr 1
  ring

/-- Extended-nonnegative-real $L^1$-Lipschitz bound for `annularSet` on `radialSimplex N R`. -/
theorem lintegral_annularSet_sub_le_ennreal (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    {r t : Fin N → ℝ} (hr : r ∈ radialSimplex N R) (ht : t ∈ radialSimplex N R) :
    (∫⁻ x, ‖(annularSet (n := n) r).indicator (fun _ ↦ (1 : ℝ)) x -
        (annularSet t).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) ≤
      ENNReal.ofReal (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∑ i : Fin N, |r i ^ n - t i ^ n|) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hae_r := indicator_annularSet_ae_eq (n := n) hn hEven hr
  have hae_t := indicator_annularSet_ae_eq (n := n) hn hEven ht
  have hcongr :
      (∫⁻ x : E, ‖(annularSet r).indicator (fun _ ↦ (1 : ℝ)) x -
          (annularSet t).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) =
      ∫⁻ x : E, ‖∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) •
        ((Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x)‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_r, hae_t] with x hxr hxt
    rw [hxr, hxt, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (-1 : ℝ) ^ (i.1 + 1) * (Metric.ball 0 (r i)).indicator 1 x -
        (-1 : ℝ) ^ (i.1 + 1) * (Metric.ball 0 (t i)).indicator 1 x =
      (-1 : ℝ) ^ (i.1 + 1) * ((Metric.ball 0 (r i)).indicator 1 x -
        (Metric.ball 0 (t i)).indicator 1 x)
    ring
  rw [hcongr]
  have hpt : ∀ x : E,
      ‖∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) •
        ((Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x)‖ₑ ≤
      ∑ i : Fin N, ‖(Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
        (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := by
    intro x
    refine (eNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hnorm1 : ‖(-1 : ℝ) ^ (i.1 + 1)‖ₑ = 1 := by
      rw [eNorm_pow, show ‖(-1 : ℝ)‖ₑ = 1 by simp, one_pow]
    rw [eNorm_smul, hnorm1, one_mul]
  have hsum_lintegral : ∀ s : Finset (Fin N),
      (∫⁻ x : E, ∑ i ∈ s, ‖(Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ) =
        ∑ i ∈ s, ∫⁻ x : E, ‖(Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := by
    intro s
    classical
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      simp only [Finset.sum_cons]
      have ha_m : Measurable fun x : E ↦
          ‖(Metric.ball 0 (r a)).indicator (fun _ ↦ (1 : ℝ)) x -
            (Metric.ball 0 (t a)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ :=
        ((measurable_const.indicator measurableSet_ball).sub
          (measurable_const.indicator measurableSet_ball)).eNorm
      rw [lintegral_add_left ha_m, ih]
  calc
    (∫⁻ x : E, ‖∑ i : Fin N, (-1 : ℝ) ^ (i.1 + 1) •
        ((Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x)‖ₑ)
      ≤ ∫⁻ x : E, ∑ i : Fin N, ‖(Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ :=
        lintegral_mono hpt
    _ = ∑ i : Fin N, ∫⁻ x : E, ‖(Metric.ball 0 (r i)).indicator (fun _ ↦ (1 : ℝ)) x -
          (Metric.ball 0 (t i)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ :=
        hsum_lintegral Finset.univ
    _ = ∑ i : Fin N, ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
          |r i ^ n - t i ^ n|) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact lintegral_enorm_ball_indicator_sub hn (radialSimplex_nonneg hr i)
          (radialSimplex_nonneg ht i)
    _ = ENNReal.ofReal (volume.real (Metric.ball (0 : E) 1) *
          ∑ i : Fin N, |r i ^ n - t i ^ n|) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg measureReal_nonneg (abs_nonneg _)

/-- Real-valued $L^1$-Lipschitz bound on symmetric indicator differences of `annularSet` over
`radialSimplex N R` (`1 ≤ n`, `Even N`). -/
theorem l1_annularSet_sub_le (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    {r t : Fin N → ℝ} (hr : r ∈ radialSimplex N R) (ht : t ∈ radialSimplex N R) :
    (∫⁻ x, ‖(annularSet (n := n) r).indicator (fun _ ↦ (1 : ℝ)) x -
        (annularSet t).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ).toReal ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∑ i : Fin N, |r i ^ n - t i ^ n| := by
  have hnn : 0 ≤ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      ∑ i : Fin N, |r i ^ n - t i ^ n| :=
    mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hbd := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_annularSet_sub_le_ennreal hn hEven hr ht)
  rwa [ENNReal.toReal_ofReal hnn] at hbd

private theorem totalVariationOn_finset_sum_le {ι : Type*} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu : ∀ i ∈ s, LocallyIntegrableOn (u i) (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume) :
    TauCeti.totalVariationOn volume ⊤ (∑ i ∈ s, u i) ≤
      ∑ i ∈ s, TauCeti.totalVariationOn volume ⊤ (u i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hua : LocallyIntegrableOn (u a) (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
      hu a (Finset.mem_cons_self a s)
    have hus : ∀ i ∈ s, LocallyIntegrableOn (u i) (⊤ : Opens (EuclideanSpace ℝ (Fin n))) volume :=
      fun i hi ↦ hu i (Finset.mem_cons_of_mem hi)
    exact (TauCeti.totalVariationOn_add_le hua).trans (add_le_add le_rfl (ih hus))

/-- Subadditivity of classical perimeter on `annularSet r` in terms of its constituent balls
(`1 ≤ n`, `Even N`, `r ∈ radialSimplex N R`). -/
theorem perimeter_annularSet_le_sum (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.perimeter volume ⊤ (annularSet (n := n) r) ≤
      ∑ i : Fin N,
        TauCeti.perimeter volume ⊤ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r i)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let u : Fin N → E → ℝ := fun i ↦
    (-1 : ℝ) ^ (i.1 + 1) • (Metric.ball (0 : E) (r i)).indicator 1
  have hae : (annularSet (n := n) r).indicator 1 =ᵐ[volume.restrict (⊤ : Opens E)]
      ∑ i : Fin N, u i :=
    ae_restrict_of_ae (indicator_annularSet_ae_eq hn hEven hr)
  rw [TauCeti.perimeter_def, TauCeti.totalVariationOn_congr_ae hae]
  have hli : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      LocallyIntegrableOn (u i) (⊤ : Opens E) volume := by
    intro i _
    have hint : Integrable ((Metric.ball (0 : E) (r i)).indicator (1 : E → ℝ)) volume :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    exact (hint.smul ((-1 : ℝ) ^ (i.1 + 1))).locallyIntegrable.locallyIntegrableOn _
  refine (totalVariationOn_finset_sum_le Finset.univ u hli).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnorm1 : ‖(-1 : ℝ) ^ (i.1 + 1)‖ₑ = 1 := by
    rw [eNorm_pow, show ‖(-1 : ℝ)‖ₑ = 1 by simp, one_pow]
  rw [TauCeti.totalVariationOn_smul, hnorm1, one_mul, ← TauCeti.perimeter_def]

/-- Uniform `ℝ≥0∞` classical perimeter bound for `annularSet r` on `radialSimplex N R`. -/
theorem perimeter_annularSet_le_ennreal (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    (_hR : 0 ≤ R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.perimeter volume ⊤ (annularSet (n := n) r) ≤
      (N : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (R ^ (n - 1)) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let E := EuclideanSpace ℝ (Fin n)
  refine (perimeter_annularSet_le_sum hn hEven hr).trans ?_
  calc
    (∑ i : Fin N, TauCeti.perimeter volume ⊤ (Metric.ball (0 : E) (r i)))
      ≤ ∑ _ : Fin N, ((n : ℝ≥0∞) * ENNReal.ofReal (R ^ (n - 1)) *
          volume (Metric.ball (0 : E) 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases eq_or_lt_of_le (radialSimplex_nonneg hr i) with h0 | hpos
        · simp [← h0]
        · rw [TauCeti.perimeter_ball hpos, finrank_euclideanSpace_fin]
          gcongr
          exact radialSimplex_le hr i
    _ = (N : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (R ^ (n - 1)) *
          volume (Metric.ball (0 : E) 1)) := by
        simp

/-- Finiteness of classical perimeter for every `annularSet r` (`r ∈ radialSimplex N R`,
`1 ≤ n`, `Even N`, `0 ≤ R`). -/
theorem perimeter_annularSet_lt_top (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    (hR : 0 ≤ R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.perimeter volume ⊤ (annularSet (n := n) r) < ⊤ := by
  refine (perimeter_annularSet_le_ennreal hn hEven hR hr).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top N).lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top)
      measure_ball_lt_top)

/-- Real-valued classical perimeter bound `P(A(r)) ≤ n ω_n N R^{n-1}` for `r ∈ radialSimplex N R`
(`1 ≤ n`, `Even N`, `0 ≤ R`). -/
theorem toReal_perimeter_annularSet_le (hn : 1 ≤ n) {N : ℕ} (hEven : Even N) {R : ℝ}
    (hR : 0 ≤ R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    (TauCeti.perimeter volume ⊤ (annularSet (n := n) r)).toReal ≤
      (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        (N : ℝ) * R ^ (n - 1) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : ℝ≥0∞ := (N : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (R ^ (n - 1)) *
    volume (Metric.ball (0 : E) 1))
  have hB_ne : B ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top)
        measure_ball_lt_top.ne)
  have hbd := ENNReal.toReal_mono hB_ne (perimeter_annularSet_le_ennreal hn hEven hR hr)
  have hB_eq : B.toReal =
      (n : ℝ) * volume.real (Metric.ball (0 : E) 1) * (N : ℝ) * R ^ (n - 1) := by
    dsimp [B]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hR _), ← measureReal_def]
    ring
  rwa [hB_eq] at hbd

/-- Continuity of `r ↦ (nonlocalInteraction s (annularSet r) (annularSet r)ᶜ).toReal` on
`radialSimplex N R` for `2 ≤ n`, `0 < s < 1`, `Even N`, and `0 ≤ R`. -/
theorem continuousOn_toReal_nonlocalInteraction_annularSet (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hEven : Even N) {R : ℝ} (hR : 0 ≤ R) :
    ContinuousOn
      (fun r : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal)
      (radialSimplex N R) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hux
  have hux_val : Tendsto (fun k ↦ (u k : Fin N → ℝ)) atTop (𝓝 (x : Fin N → ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hux
  have hsum_zero :
      Tendsto (fun k ↦ volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∑ i : Fin N, |(u k).1 i ^ n - x.1 i ^ n|) atTop (𝓝 0) := by
    have hterm : ∀ i : Fin N, Tendsto (fun k ↦ |(u k).1 i ^ n - x.1 i ^ n|) atTop (𝓝 0) := by
      intro i
      have hi : Tendsto (fun k ↦ (u k).1 i) atTop (𝓝 (x.1 i)) :=
        (continuous_apply i).continuousAt.tendsto.comp hux_val
      simpa using ((((continuous_pow n).continuousAt.tendsto.comp hi).sub_const
        (x.1 i ^ n)).abs)
    have hsum : ∀ s : Finset (Fin N),
        Tendsto (fun k ↦ ∑ i ∈ s, |(u k).1 i ^ n - x.1 i ^ n|) atTop (𝓝 0) := by
      intro s
      classical
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        simpa only [Finset.sum_cons, add_zero] using (hterm a).add ih
    simpa using (hsum Finset.univ).const_mul
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hl1 : Tendsto (fun k ↦ ∫⁻ y, ‖(annularSet (n := n) (u k).1).indicator (fun _ ↦ (1 : ℝ)) y -
      (annularSet x.1).indicator (fun _ ↦ (1 : ℝ)) y‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hsum_zero) (fun _ ↦ bot_le) fun k ↦ ?_
    refine (lintegral_annularSet_sub_le_ennreal (by omega : 1 ≤ n) hEven (u k).2 x.2).trans_eq ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg]
  let M : ℝ≥0∞ := (N : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (R ^ (n - 1)) *
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
  have hM_lt : M < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_ne_top N).lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top)
        measure_ball_lt_top)
  exact (tendsto_fractionalPerimeter_of_tendsto_l1 hn hs0 hs1
    (measurableSet_annularSet x.1).nullMeasurableSet
    (fun k ↦ (measurableSet_annularSet (u k).1).nullMeasurableSet)
    hl1 ⟨M, hM_lt, fun k ↦ perimeter_annularSet_le_ennreal (by omega) hEven hR (u k).2⟩).2.2

/-- Every maximizer on `radialSimplex N R` (`2 ≤ n`, `0 < s < 1`, `2 ≤ N`, `Even N`, `0 < R`) has
fractional perimeter at least that of `Metric.ball 0 R`, which is strictly positive. -/
theorem ball_energy_le_of_isMaxOn_radialSimplex (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ}
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r) :
    0 < (MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal ∧
      (MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal ≤
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal := by
  have := nontrivial_euclid (by omega : 1 ≤ n)
  have hpos : 0 < (MeasureTheory.nonlocalInteraction s
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal :=
    MeasureTheory.toReal_nonlocalInteraction_ball_compl_pos hs0 hs1 hR
  have hae := annularSet_singleBallConfig_ae_eq_ball (n := n) (by omega) hN hEven hR
  have heq : MeasureTheory.nonlocalInteraction s
      (annularSet (n := n) (singleBallConfig N R))
      (annularSet (singleBallConfig N R))ᶜ =
      MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ :=
    MeasureTheory.nonlocalInteraction_congr_ae s hae hae.compl
  refine ⟨hpos, ?_⟩
  have heq' : (MeasureTheory.nonlocalInteraction s
      (annularSet (n := n) (singleBallConfig N R))
      (annularSet (singleBallConfig N R))ᶜ).toReal =
      (MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal :=
    congrArg ENNReal.toReal heq
  rw [← heq']
  exact hmax (singleBallConfig_mem_radialSimplex hR.le)

/-- Existence of a maximizer of the fractional perimeter on `radialSimplex N R` (`2 ≤ n`,
`0 < s < 1`, `2 ≤ N`, `Even N`, `0 < R`), together with strict positivity via comparison against
the single ball `Metric.ball 0 R`. -/
theorem exists_maximizer_radialSimplex (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ radialSimplex N R,
      IsMaxOn
        (fun t : Fin N → ℝ ↦
          (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
        (radialSimplex N R) r ∧
      0 < (MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal ∧
      (MeasureTheory.nonlocalInteraction s
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (Metric.ball 0 R)ᶜ).toReal ≤
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal := by
  obtain ⟨r, hr_mem, hmax⟩ := (isCompact_radialSimplex N R).exists_isMaxOn
    (nonempty_radialSimplex hR.le)
    (continuousOn_toReal_nonlocalInteraction_annularSet hn hs0 hs1 hEven hR.le)
  obtain ⟨hpos, hle⟩ := ball_energy_le_of_isMaxOn_radialSimplex hn hs0 hs1 hN hEven hR hmax
  exact ⟨r, hr_mem, hmax, hpos, hle⟩

end RadialSimplexAndAnnuli

end arxiv_2610_27973

end Papers
