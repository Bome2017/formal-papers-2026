module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, "Both directions of Fuglede's
   conjecture fail in dimension two", arXiv:2607.15632, https://arxiv.org/abs/2607.15632v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tao Zhang,
"Both directions of Fuglede's conjecture fail in dimension two",
arXiv:2607.15632 (v1), https://arxiv.org/abs/2607.15632v1.
Original paper copyright (c) 2026 Tao Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2607_15632/README.md.
-/

public import Papers.arxiv_2607_15632.SpectralNotTile
public import Papers.arxiv_2607_15632.TileNotSpectral
public import Papers.arxiv_2607_15632.TransferenceEuclidean
public import Papers.arxiv_2607_15632.TransferenceLattice

/-!
# Planar Counterexamples to Both Directions of Fuglede's Conjecture

Combines the finite-to-lattice and lattice-to-Euclidean transference principles with the two
$60$-point constructions in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ (`tileMinus` and
`spectralPlus`) to establish explicit bounded unit-square counterexamples to both directions of
Fuglede's spectral-set conjecture in $\mathbb{R}^2$:

1. **Bundled finite-to-infinite transference (`finite_to_lattice_transference`,
   `lattice_to_euclidean_transference`)**: asymptotic spectral equivalence and quantitative
   periodic/non-periodic tiling transference from $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ to
   $\mathbb{Z}^2$, together with exact spectral and tiling equivalences between finite subsets
   $F \subset \mathbb{Z}^2$ and their unit-square lifts $F + [0, 1)^2 \subset \mathbb{R}^2$.
2. **Planar non-spectral translational tiles (`planarTileMinus`,
   `exists_threshold_planarTileMinus`,
   `exists_isBounded_isTranslationalTile_not_isSpectralSet_unitSquares`)**: for all sufficiently
   large $k \ge k_{\mathrm{sp}}$, $\Omega_-^{(k)} = A_-[k] + [0, 1)^2$ is a bounded Borel union of
   $60 k^2$ disjoint half-open unit squares that tiles $\mathbb{R}^2$ by translations yet is not
   spectral.
3. **Explicit planar spectral non-tile (`planarSpectralPlus97`, `latticeSpectrumPlus97`,
   `euclideanSpectrumPlus97`,
   `isBounded_and_isSpectralSet_and_not_isTranslationalTile_planarSpectralPlus97`)**: the set
   $\Omega_+^{(97)} = A_+[97] + [0, 1)^2 \subset \mathbb{R}^2$, consisting of $564{,}540$ pairwise
   disjoint half-open unit squares, is bounded and spectral (with explicit Lebesgue spectrum
   $\Lambda_+[97] + \mathbb{Z}^2$) yet fails to tile $\mathbb{R}^2$ by translations.
4. **Main planar counterexample theorem and refutation of `MeasureTheory.FugledeConjecture 2`
   (`exists_planar_tile_not_spectral_and_spectral_not_tile`,
   `not_forall_isTranslationalTile_imp_isSpectralSet_two`,
   `not_forall_isSpectralSet_imp_isTranslationalTile_two`, `not_fugledeConjecture_two`)**: both
   directions of Fuglede's conjecture fail for bounded Borel subsets of $\mathbb{R}^2$.

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `finite_to_lattice_transference`, `lattice_to_euclidean_transference`
- `planarTileMinus`, `exists_threshold_planarTileMinus`,
  `exists_isBounded_isTranslationalTile_not_isSpectralSet_unitSquares`
- `planarSpectralPlus97`, `latticeSpectrumPlus97`, `euclideanSpectrumPlus97`,
  `ncard_blockLift_spectralPlus_97`, `hasLebesgueSpectrum_planarSpectralPlus97`,
  `isSpectralSet_planarSpectralPlus97`, `not_isTranslationalTile_planarSpectralPlus97`,
  `isBounded_and_isSpectralSet_and_not_isTranslationalTile_planarSpectralPlus97`
- `exists_planar_tile_not_spectral_and_spectral_not_tile`,
  `not_forall_isTranslationalTile_imp_isSpectralSet_two`,
  `not_forall_isSpectralSet_imp_isTranslationalTile_two`, `not_fugledeConjecture_two`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`):
- `\label{prop:transference}` (lines 146–167): `finite_to_lattice_transference`,
  `lattice_to_euclidean_transference`.
- `\label{cor:plane-tile}` (lines 624–639): `planarTileMinus`, `exists_threshold_planarTileMinus`,
  `exists_isBounded_isTranslationalTile_not_isSpectralSet_unitSquares`.
- `\label{cor:plane-spectral}` and `\eqref{eq:Lambda-plus-lattice}` (lines 850–877):
  `planarSpectralPlus97`, `latticeSpectrumPlus97`, `euclideanSpectrumPlus97`,
  `ncard_blockLift_spectralPlus_97`, `hasLebesgueSpectrum_planarSpectralPlus97`,
  `isBounded_and_isSpectralSet_and_not_isTranslationalTile_planarSpectralPlus97`.
- `\label{main-thm}` (lines 84–86, 879–881):
  `exists_planar_tile_not_spectral_and_spectral_not_tile`,
  `not_forall_isTranslationalTile_imp_isSpectralSet_two`,
  `not_forall_isSpectralSet_imp_isTranslationalTile_two`, `not_fugledeConjecture_two`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace Papers.arxiv_2607_15632

/-! ### 1. Bundled finite-to-infinite transference -/

/-- Bundled finite-to-lattice transference for a nonempty subset
$A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ (`n₁, n₂ ≠ 0`):
(1) there exists $k_{\mathrm{sp}} \ge 1$ above which $A[k]$ is spectral in $\mathbb{Z}^2$ iff $A$
is spectral in $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$; and (2) tiling transfers forward for all
$k \ge 1$, while non-tiling transfers to $A[k]$ whenever $k > \max\{2, 8 n_1 n_2 / |A|\}$. -/
theorem finite_to_lattice_transference {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    {A : Set (ZMod n₁ × ZMod n₂)} (hA : A.Nonempty) :
    (∃ k_sp : ℕ, 1 ≤ k_sp ∧ ∀ k ≥ k_sp,
      (IsSpectralZ2 (blockLift A k) ↔ IsSpectralFinite A)) ∧
    ((IsGroupTile A → ∀ k ≥ 1, TilesZ2 (blockLift A k)) ∧
     (¬ IsGroupTile A → ∀ k : ℕ,
       max (2 : ℝ) ((8 * (n₁ : ℝ) * (n₂ : ℝ)) / (A.ncard : ℝ)) < (k : ℝ) →
         ¬ TilesZ2 (blockLift A k))) :=
  ⟨exists_isSpectralZ2_blockLift_iff hA,
    ⟨fun hTile _ hk ↦ tilesZ2_blockLift_of_isGroupTile hTile hk,
     fun hNot _ hk ↦ not_tilesZ2_blockLift_of_not_isGroupTile hA hNot hk⟩⟩

/-- Bundled lattice-to-Euclidean transference for any nonempty finite subset $F \subset
\mathbb{Z}^2$: $F$ is spectral in $\mathbb{Z}^2$ iff $F + [0, 1)^2$ is spectral in $\mathbb{R}^2$,
and $F$ tiles $\mathbb{Z}^2$ iff $F + [0, 1)^2$ tiles $\mathbb{R}^2$ by translations. -/
theorem lattice_to_euclidean_transference {F : Set (Fin 2 → ℤ)}
    (hF : F.Finite) (hFne : F.Nonempty) :
    (IsSpectralZ2 F ↔ IsSpectralSet (cubeLift F)) ∧
      (TilesZ2 F ↔ IsTranslationalTile (cubeLift F)) :=
  ⟨isSpectralZ2_iff_isSpectralSet_cubeLift hF hFne,
    tilesZ2_iff_isTranslationalTile_cubeLift hF hFne⟩

/-! ### 2. Planar translational tile that is not spectral -/

/-- The family of planar unit-square unions $\Omega_-^{(k)} = A_-[k] + [0, 1)^2 \subset
\mathbb{R}^2$ associated with the $60$-point non-spectral tile $A_- \subseteq \mathbb{Z}_{60}
\times \mathbb{Z}_{12}$. -/
def planarTileMinus (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  cubeLift (blockLift tileMinus k)
lemma planarTileMinus_def (k : ℕ) :
    planarTileMinus k = cubeLift (blockLift tileMinus k) := by rfl

/-- For every $k$, `planarTileMinus k` is a bounded subset of $\mathbb{R}^2$. -/
theorem isBounded_planarTileMinus (k : ℕ) : Bornology.IsBounded (planarTileMinus k) := by
  rw [planarTileMinus_def]
  exact isBounded_cubeLift (finite_blockLift tileMinus k)

/-- For every $k \ge 1$, `planarTileMinus k` tiles $\mathbb{R}^2$ by translations. -/
theorem isTranslationalTile_planarTileMinus {k : ℕ} (hk : 1 ≤ k) :
    IsTranslationalTile (planarTileMinus k) := by
  rw [planarTileMinus_def, ← tilesZ2_iff_isTranslationalTile_cubeLift
    (finite_blockLift tileMinus k) (nonempty_blockLift nonempty_tileMinus hk)]
  exact tilesZ2_blockLift_of_isGroupTile isGroupTile_tileMinus hk

/-- There exists a threshold $k_{\mathrm{sp}} \ge 1$ such that for every $k \ge k_{\mathrm{sp}}$,
$\Omega_-^{(k)} = A_-[k] + [0, 1)^2$ is bounded, tiles $\mathbb{R}^2$ by translations, is not a
spectral set, and is the union of $60 k^2$ disjoint half-open unit squares. -/
theorem exists_threshold_planarTileMinus :
    ∃ k_sp : ℕ, 1 ≤ k_sp ∧ ∀ k ≥ k_sp,
      Bornology.IsBounded (planarTileMinus k) ∧
        IsTranslationalTile (planarTileMinus k) ∧
        ¬ IsSpectralSet (planarTileMinus k) ∧
        (blockLift tileMinus k).ncard = 60 * k ^ 2 := by
  obtain ⟨k_sp, hk1, hiff⟩ := exists_isSpectralZ2_blockLift_iff nonempty_tileMinus
  refine ⟨k_sp, hk1, fun k hk ↦
    ⟨isBounded_planarTileMinus k, isTranslationalTile_planarTileMinus (hk1.trans hk), ?_,
      by rw [ncard_blockLift, ncard_tileMinus]⟩⟩
  rw [planarTileMinus_def, ← isSpectralZ2_iff_isSpectralSet_cubeLift
    (finite_blockLift tileMinus k) (nonempty_blockLift nonempty_tileMinus (hk1.trans hk)),
    hiff k hk]
  exact not_isSpectralFinite_tileMinus

/-- There exists a nonempty finite lattice set $F \subset \mathbb{Z}^2$ whose unit-square union
$F + [0, 1)^2 \subset \mathbb{R}^2$ is a bounded translational tile that is not spectral. -/
theorem exists_isBounded_isTranslationalTile_not_isSpectralSet_unitSquares :
    ∃ F : Set (Fin 2 → ℤ), F.Finite ∧ F.Nonempty ∧
      Bornology.IsBounded (cubeLift F) ∧
      IsTranslationalTile (cubeLift F) ∧
      ¬ IsSpectralSet (cubeLift F) := by
  obtain ⟨k_sp, hk1, h⟩ := exists_threshold_planarTileMinus
  obtain ⟨hbdd, htile, hnspec, _⟩ := h k_sp le_rfl
  rw [planarTileMinus_def] at hbdd htile hnspec
  exact ⟨blockLift tileMinus k_sp, finite_blockLift tileMinus k_sp,
    nonempty_blockLift nonempty_tileMinus hk1, hbdd, htile, hnspec⟩

/-! ### 3. Explicit planar spectral set of $564,540$ unit squares that does not tile -/

/-- The explicit planar set $\Omega_+^{(97)} = A_+[97] + [0, 1)^2 \subset \mathbb{R}^2$ formed by
lifting `spectralPlus` at block scale $k = 97$. -/
def planarSpectralPlus97 : Set (EuclideanSpace ℝ (Fin 2)) :=
  cubeLift (blockLift spectralPlus 97)
lemma planarSpectralPlus97_def :
    planarSpectralPlus97 = cubeLift (blockLift spectralPlus 97) := by rfl

/-- The explicit $564,540$-point torus spectrum $\Lambda_+[97] \subset \mathbb{T}^2$ of
$A_+[97] \subset \mathbb{Z}^2$. -/
def latticeSpectrumPlus97 : Set (UnitAddTorus (Fin 2)) :=
  spectrumLift spectrumPlus 97
lemma latticeSpectrumPlus97_def :
    latticeSpectrumPlus97 = spectrumLift spectrumPlus 97 := by rfl

/-- The explicit Euclidean Lebesgue spectrum $\Lambda_+[97] + \mathbb{Z}^2 \subset \mathbb{R}^2$ of
$\Omega_+^{(97)}$. -/
def euclideanSpectrumPlus97 : Set (EuclideanSpace ℝ (Fin 2)) :=
  torusPreimage latticeSpectrumPlus97
lemma euclideanSpectrumPlus97_def :
    euclideanSpectrumPlus97 = torusPreimage latticeSpectrumPlus97 := by rfl

/-- The lifted lattice set $A_+[97] \subset \mathbb{Z}^2$ has cardinality $60 \cdot 97^2 =
564,540$. -/
@[simp] theorem ncard_blockLift_spectralPlus_97 :
    (blockLift spectralPlus 97).ncard = 564540 := by
  rw [ncard_blockLift, ncard_spectralPlus]; norm_num

/-- The lifted torus spectrum $\Lambda_+[97] \subset \mathbb{T}^2$ has cardinality $564,540$. -/
@[simp] theorem ncard_latticeSpectrumPlus97 :
    latticeSpectrumPlus97.ncard = 564540 := by
  rw [latticeSpectrumPlus97_def, ncard_spectrumLift spectrumPlus (by decide : 1 ≤ 97),
    ncard_spectrumPlus]
  norm_num

/-- In $\mathbb{Z}^2$, $\Lambda_+[97]$ is a spectrum of $A_+[97]$. -/
theorem isZ2Spectrum_blockLift_spectralPlus_97 :
    IsZ2Spectrum (blockLift spectralPlus 97) latticeSpectrumPlus97 := by
  rw [latticeSpectrumPlus97_def]
  exact isZ2Spectrum_blockLift_spectrumLift isSpectrum2D_spectralPlus_spectrumPlus
    (by decide : 1 ≤ 97)

/-- The lattice set $A_+[97]$ does not tile $\mathbb{Z}^2$ by translations. -/
theorem not_tilesZ2_blockLift_spectralPlus_97 :
    ¬ TilesZ2 (blockLift spectralPlus 97) := by
  refine not_tilesZ2_blockLift_of_not_isGroupTile nonempty_spectralPlus
    not_isGroupTile_spectralPlus ?_
  rw [ncard_spectralPlus]; norm_num

/-- The planar set $\Omega_+^{(97)} \subset \mathbb{R}^2$ is bounded. -/
theorem isBounded_planarSpectralPlus97 : Bornology.IsBounded planarSpectralPlus97 := by
  rw [planarSpectralPlus97_def]
  exact isBounded_cubeLift (finite_blockLift spectralPlus 97)

/-- The planar set $\Omega_+^{(97)} \subset \mathbb{R}^2$ has Lebesgue measure $564,540$. -/
@[simp] theorem volume_planarSpectralPlus97 : volume planarSpectralPlus97 = 564540 := by
  rw [planarSpectralPlus97_def, volume_cubeLift (finite_blockLift spectralPlus 97),
    ncard_blockLift_spectralPlus_97]
  norm_num

/-- The periodic frequency set $\Lambda_+[97] + \mathbb{Z}^2$ is a Lebesgue spectrum of
$\Omega_+^{(97)}$ in $L^2(\Omega_+^{(97)})$. -/
theorem hasLebesgueSpectrum_planarSpectralPlus97 :
    HasLebesgueSpectrum planarSpectralPlus97 euclideanSpectrumPlus97 := by
  rw [planarSpectralPlus97_def, euclideanSpectrumPlus97_def]
  exact hasLebesgueSpectrum_cubeLift_torusPreimage
    (nonempty_blockLift nonempty_spectralPlus (by decide : 1 ≤ 97))
    isZ2Spectrum_blockLift_spectralPlus_97

/-- The planar set $\Omega_+^{(97)} \subset \mathbb{R}^2$ is a spectral set. -/
theorem isSpectralSet_planarSpectralPlus97 : IsSpectralSet planarSpectralPlus97 := by
  rw [planarSpectralPlus97_def, ← isSpectralZ2_iff_isSpectralSet_cubeLift
    (finite_blockLift spectralPlus 97)
    (nonempty_blockLift nonempty_spectralPlus (by decide : 1 ≤ 97))]
  exact isSpectralZ2_iff.mpr ⟨latticeSpectrumPlus97, isZ2Spectrum_blockLift_spectralPlus_97⟩

/-- The planar spectral set $\Omega_+^{(97)} \subset \mathbb{R}^2$ does not tile $\mathbb{R}^2$ by
translations. -/
theorem not_isTranslationalTile_planarSpectralPlus97 :
    ¬ IsTranslationalTile planarSpectralPlus97 := by
  rw [planarSpectralPlus97_def, ← tilesZ2_iff_isTranslationalTile_cubeLift
    (finite_blockLift spectralPlus 97)
    (nonempty_blockLift nonempty_spectralPlus (by decide : 1 ≤ 97))]
  exact not_tilesZ2_blockLift_spectralPlus_97

/-- Complete planar properties of $\Omega_+^{(97)} = A_+[97] + [0, 1)^2$: it is a bounded spectral
set in $\mathbb{R}^2$ with explicit spectrum $\Lambda_+[97] + \mathbb{Z}^2$ that does not tile by
translations, and decomposes as the disjoint union of $564,540$ half-open unit squares. -/
theorem isBounded_and_isSpectralSet_and_not_isTranslationalTile_planarSpectralPlus97 :
    Bornology.IsBounded planarSpectralPlus97 ∧
      IsSpectralSet planarSpectralPlus97 ∧
      HasLebesgueSpectrum planarSpectralPlus97 euclideanSpectrumPlus97 ∧
      ¬ IsTranslationalTile planarSpectralPlus97 ∧
      (blockLift spectralPlus 97).ncard = 564540 ∧
      planarSpectralPlus97 =
        ⋃ f ∈ blockLift spectralPlus 97, zLatticeVec f +ᵥ unitCubeIco 2 :=
  ⟨isBounded_planarSpectralPlus97, isSpectralSet_planarSpectralPlus97,
    hasLebesgueSpectrum_planarSpectralPlus97, not_isTranslationalTile_planarSpectralPlus97,
    ncard_blockLift_spectralPlus_97, cubeLift_eq_biUnion (blockLift spectralPlus 97)⟩

/-! ### 4. Main planar theorem and refutation of Fuglede's conjecture in $\mathbb{R}^2$ -/

/-- Both directions of Fuglede's conjecture fail in $\mathbb{R}^2$: there exists a bounded
translational tile in $\mathbb{R}^2$ that is not spectral, and there exists a bounded spectral set
in $\mathbb{R}^2$ that does not tile by translations. -/
theorem exists_planar_tile_not_spectral_and_spectral_not_tile :
    (∃ Ω₁ : Set (EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded Ω₁ ∧ IsTranslationalTile Ω₁ ∧ ¬ IsSpectralSet Ω₁) ∧
    (∃ Ω₂ : Set (EuclideanSpace ℝ (Fin 2)),
      Bornology.IsBounded Ω₂ ∧ IsSpectralSet Ω₂ ∧ ¬ IsTranslationalTile Ω₂) := by
  obtain ⟨F, _, _, hbdd₁, htile₁, hnspec₁⟩ :=
    exists_isBounded_isTranslationalTile_not_isSpectralSet_unitSquares
  exact ⟨⟨cubeLift F, hbdd₁, htile₁, hnspec₁⟩,
    ⟨planarSpectralPlus97, isBounded_planarSpectralPlus97,
      isSpectralSet_planarSpectralPlus97, not_isTranslationalTile_planarSpectralPlus97⟩⟩

/-- Tiling does not imply spectrality in dimension two. -/
theorem not_forall_isTranslationalTile_imp_isSpectralSet_two :
    ¬ ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)), IsTranslationalTile Ω → IsSpectralSet Ω := by
  obtain ⟨⟨Ω₁, _, htile, hnspec⟩, _⟩ := exists_planar_tile_not_spectral_and_spectral_not_tile
  exact fun h ↦ hnspec (h Ω₁ htile)

/-- Spectrality does not imply translational tiling in dimension two. -/
theorem not_forall_isSpectralSet_imp_isTranslationalTile_two :
    ¬ ∀ Ω : Set (EuclideanSpace ℝ (Fin 2)), IsSpectralSet Ω → IsTranslationalTile Ω := by
  obtain ⟨_, ⟨Ω₂, _, hspec, hntile⟩⟩ := exists_planar_tile_not_spectral_and_spectral_not_tile
  exact fun h ↦ hntile (h Ω₂ hspec)

/-- Fuglede's spectral-set conjecture (`MeasureTheory.FugledeConjecture 2`) is false in dimension
$d = 2$. -/
theorem not_fugledeConjecture_two : ¬ FugledeConjecture 2 := by
  intro h
  exact not_isTranslationalTile_planarSpectralPlus97
    ((isSpectralSet_iff_isTranslationalTile_of_fugledeConjecture h planarSpectralPlus97).mp
      isSpectralSet_planarSpectralPlus97)

end Papers.arxiv_2607_15632
