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

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Foundations, Layer Amplification, and Transference Carriers for Planar Fuglede Counterexamples

Foundational definitions, finite Abelian group criteria, layer-amplification lemmas, lattice and
Euclidean transference carriers, and Chinese remainder isomorphisms for constructing planar
counterexamples to both directions of Fuglede's conjecture:

1. **Direct-sum tiling (`IsDirectSum`, `IsGroupTile`)**: unique factorization $A + B = G$,
   translation/isomorphism invariance, and $|A|\,|B| = |G| \wedge (A - A) \cap (B - B) = \{0\}$.
2. **Pontryagin character sums and finite spectrality (`charSum`, `zeroSet`, `IsDualSpectrum`,
   `IsSpectralFinite`)**: indicator sums $\widehat{\mathbf{1}_A}(\chi)$, zero-set criterion,
   Pontryagin double-dual symmetry, and universal spectra / universal tiling complements.
3. **Product duals and rank-two self-duality (`prodAddCharEquiv`, `zmodAddCharEquiv`,
   `prodZModDualEquiv`, `fourierInd`, `IsSpectrum2D`)**: canonical dual decomposition on
   $H_1 \times H_2$ and self-dual pairing on $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$.
4. **Layer amplification (`layerSlice`, `layerUnion`)**: layered sets in $H \times \mathbb{Z}_q$
   obstructing spectrality without common spectra and obstructing tiling without common complements.
5. **Block lifts, $\mathbb{Z}^2$ carriers, and $\mathbb{R}^2$ lifts (`zmodPairRep`, `blockGrid`,
   `blockLift`, `TilesZ2`, `IsZ2Spectrum`, `IsSpectralZ2`, `spectrumLift`, `torusPreimage`,
   `cubeLift`)**: discrete block lifts $A[k]$, torus lifts $\Lambda[k]$, unit-square lifts
   $F + [0, 1)^2$, and `isTranslationalTile_iff_tilesAtLevelAE_indicator`.
6. **Seed graph and Chinese remainder isomorphisms (`seedProfile`, `seedGraph`, `crtPhysicalEquiv`,
   `crtDualEquiv`)**: the $12$-point seed graph $E \subset \mathbb{Z}_{12}^2$ and adjoint CRT
   isomorphisms $\mathbb{Z}_{12}^2 \times \mathbb{Z}_5 \simeq
   \mathbb{Z}_{60} \times \mathbb{Z}_{12}$.

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `IsDirectSum`, `IsGroupTile`, `isDirectSum_iff_ncard_mul_and_inter_sub`
- `charSum`, `zeroSet`, `IsDualSpectrum`, `isDualSpectrum_iff_ncard_and_sub_subset_zeroSet`,
  `isDualSpectrum_doubleDual_iff`, `IsSpectralFinite`, `IsUniversalSpectrum`,
  `IsUniversalTilingComplement`
- `prodAddCharEquiv`, `zmodAddCharEquiv`, `prodZModDualEquiv`, `fourierInd`, `IsSpectrum2D`,
  `isSpectrum2D_iff_ncard_and_fourierInd`, `isSpectrum2D_comm`
- `layerSlice`, `layerUnion`, `isDirectSum_prod_zero_layerUnion`,
  `not_isSpectralFinite_layerUnion`, `isDualSpectrum_layerUnion_prod_univ`,
  `not_isGroupTile_layerUnion`
- `zmodPairRep`, `blockGrid`, `blockLift`, `ncard_blockLift`, `TilesZ2`, `IsZ2Spectrum`,
  `isZ2Spectrum_iff_ncard_and_finsum_eq_zero`, `IsSpectralZ2`, `spectrumLift`, `torusPreimage`,
  `cubeLift`, `volume_cubeLift`, `isTranslationalTile_iff_tilesAtLevelAE_indicator`
- `seedProfile`, `seedGraph`, `ncard_seedGraph`, `bijective_seedProfile_add_id`,
  `crtPhysicalEquiv`, `crtDualEquiv`, `prodZModDualEquiv_crtDualEquiv_crtPhysicalEquiv`,
  `isSpectrum2D_crtPhysicalEquiv_prod_univ_iff`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`):
- §1 (lines 60–69): `isTranslationalTile_iff_tilesAtLevelAE_indicator`.
- §2 (`\label{sec-pre}`, lines 98–145, 171–178, 282): `IsDirectSum`, `IsGroupTile`,
  `\eqref{eq:tile-difference}`, `charSum`, `zeroSet`, `IsDualSpectrum`,
  `\eqref{eq:spectral-symmetry}`, `IsSpectralFinite`, `IsUniversalSpectrum`,
  `IsUniversalTilingComplement`, `prodZModDualEquiv`, `fourierInd`, `IsSpectrum2D`, `blockGrid`,
  `blockLift` (`\eqref{eq:block-lift}`), `TilesZ2`, `IsZ2Spectrum`, `IsSpectralZ2`, `spectrumLift`
  (`\eqref{eq:explicit-spectrum-lift}`), `torusPreimage`, `cubeLift`.
- §2.1 (`\label{subsec:layer-amplification}`, lines 343–396): `layerSlice`, `layerUnion`,
  `\label{lem:layer-common-complement}`.
- §§3–4 (lines 421–433, 449–452, 591–602, 830–844): `seedProfile`, `seedGraph`,
  `\eqref{eq:f-plus-y}`, `crtPhysicalEquiv` (`\eqref{eq:crt-physical}`), `crtDualEquiv`
  (`\eqref{eq:crt-dual}`), `prodZModDualEquiv_crtDualEquiv_crtPhysicalEquiv`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Module Set
open scoped BigOperators ComplexConjugate ENNReal Pointwise

namespace Papers.arxiv_2607_15632

/-! ### 1. Direct-sum tiling in commutative groups -/

section DirectSum
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- Two subsets $A, B \subseteq G$ form a direct sum $A + B = G$ if every element $g \in G$ has a
unique representation $g = a + b$ with $a \in A$ and $b \in B$. -/
def IsDirectSum (A B : Set G) : Prop := ∀ g : G, ∃! p : A × B, p.1.1 + p.2.1 = g
lemma isDirectSum_def (A B : Set G) :
    IsDirectSum A B = ∀ g : G, ∃! p : A × B, p.1.1 + p.2.1 = g := by rfl
@[grind =] lemma isDirectSum_iff {A B : Set G} :
    IsDirectSum A B ↔ ∀ g : G, ∃! p : A × B, p.1.1 + p.2.1 = g := by rfl

/-- Unbundled characterization of `IsDirectSum A B`: $A + B = G$ and representations are unique. -/
theorem isDirectSum_iff_add_eq_univ_and_unique {A B : Set G} :
    IsDirectSum A B ↔ A + B = Set.univ ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  rw [isDirectSum_iff]; constructor
  · intro h
    refine ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
    · obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := h g; exact ⟨a, ha, b, hb, hab⟩
    · have hu := (h (a₁ + b₁)).unique (y₁ := (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩))
        (y₂ := (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)) rfl heq.symm
      exact ⟨congrArg (fun p : A × B ↦ p.1.1) hu, congrArg (fun p : A × B ↦ p.2.1) hu⟩
  · rintro ⟨hcov, huniq⟩ g
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp (hcov.symm ▸ Set.mem_univ g)
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq a' ha' a ha b' hb' b hb (hab'.trans hab.symm); rfl

lemma IsDirectSum.exists {A B : Set G} (h : IsDirectSum A B) (g : G) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = g := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := h g; exact ⟨a, ha, b, hb, hab⟩
lemma IsDirectSum.eq_of_add_eq {A B : Set G} (h : IsDirectSum A B)
    {a₁ a₂ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) {b₁ b₂ : G} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  (isDirectSum_iff_add_eq_univ_and_unique.mp h).2 a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
lemma IsDirectSum.nonempty_left {A B : Set G} (h : IsDirectSum A B) : A.Nonempty := by
  obtain ⟨a, ha, _, _, _⟩ := h.exists 0; exact ⟨a, ha⟩
lemma IsDirectSum.nonempty_right {A B : Set G} (h : IsDirectSum A B) : B.Nonempty := by
  obtain ⟨_, _, b, hb, _⟩ := h.exists 0; exact ⟨b, hb⟩

/-- In any direct sum $A + B = G$, the difference sets intersect only at $0$. -/
theorem IsDirectSum.inter_sub_eq_singleton_zero {A B : Set G} (h : IsDirectSum A B) :
    (A - A) ∩ (B - B) = {0} := by
  refine Set.Subset.antisymm (fun x ⟨hxA, hxB⟩ ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Set.mem_sub.mp hxA
    obtain ⟨b₁, hb₁, b₂, hb₂, hbx⟩ := Set.mem_sub.mp hxB
    have heq : a₁ + b₂ = a₂ + b₁ := by
      calc a₁ + b₂ = (a₁ - a₂) + (a₂ + b₂) := by abel
        _ = (b₁ - b₂) + (a₂ + b₂) := by rw [hbx]
        _ = a₂ + b₁ := by abel
    rw [(h.eq_of_add_eq ha₁ ha₂ hb₂ hb₁ heq).1, sub_self, Set.mem_singleton_iff]
  · obtain ⟨a, ha⟩ := h.nonempty_left; obtain ⟨b, hb⟩ := h.nonempty_right
    exact ⟨⟨a, ha, a, ha, sub_self a⟩, ⟨b, hb, b, hb, sub_self b⟩⟩

/-- Direct-sum factorization is symmetric in the two summands. -/
theorem IsDirectSum.symm {A B : Set G} (h : IsDirectSum A B) : IsDirectSum B A := by
  rw [isDirectSum_iff_add_eq_univ_and_unique] at h ⊢
  exact ⟨by rw [add_comm, h.1], fun b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂ heq ↦
    (h.2 a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (by simpa [add_comm] using heq)).symm⟩

/-- Commutativity of direct-sum factorization $A + B = G$. -/
theorem isDirectSum_comm {A B : Set G} : IsDirectSum A B ↔ IsDirectSum B A :=
  ⟨IsDirectSum.symm, IsDirectSum.symm⟩

/-- Direct-sum factorization is preserved under translating the left summand. -/
theorem IsDirectSum.vadd_left {A B : Set G} (h : IsDirectSum A B) (g : G) :
    IsDirectSum (g +ᵥ A) B := by
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := h.exists (-g + x)
    exact Set.mem_add.mpr ⟨g + a, ⟨a, ha, rfl⟩, b, hb, by rw [add_assoc, hab, add_neg_cancel_left]⟩
  · obtain ⟨a₁', ha₁', rfl⟩ := ha₁; obtain ⟨a₂', ha₂', rfl⟩ := ha₂
    have heq' : a₁' + b₁ = a₂' + b₂ := add_left_cancel (by
      calc g + (a₁' + b₁) = g + a₁' + b₁ := (add_assoc g a₁' b₁).symm
        _ = g + a₂' + b₂ := heq
        _ = g + (a₂' + b₂) := add_assoc g a₂' b₂)
    obtain ⟨rfl, rfl⟩ := h.eq_of_add_eq ha₁' ha₂' hb₁ hb₂ heq'; exact ⟨rfl, rfl⟩

/-- Direct-sum factorization is preserved under translating the right summand. -/
theorem IsDirectSum.vadd_right {A B : Set G} (h : IsDirectSum A B) (g : G) :
    IsDirectSum A (g +ᵥ B) := (h.symm.vadd_left g).symm
@[simp] lemma isDirectSum_vadd_left_iff {A B : Set G} (g : G) :
    IsDirectSum (g +ᵥ A) B ↔ IsDirectSum A B :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_left (-g), fun h ↦ h.vadd_left g⟩
@[simp] lemma isDirectSum_vadd_right_iff {A B : Set G} (g : G) :
    IsDirectSum A (g +ᵥ B) ↔ IsDirectSum A B :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd_right (-g), fun h ↦ h.vadd_right g⟩

/-- Direct-sum factorization transfers along an additive isomorphism `e : G ≃+ G'`. -/
theorem IsDirectSum.image_addEquiv (e : G ≃+ G') {A B : Set G} (h : IsDirectSum A B) :
    IsDirectSum (e '' A) (e '' B) := by
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun y ↦ ?_, fun a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := h.exists (e.symm y)
    exact Set.mem_add.mpr ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩,
      by rw [← map_add, hab, e.apply_symm_apply]⟩
  · obtain ⟨a₁', ha₁', rfl⟩ := ha₁; obtain ⟨a₂', ha₂', rfl⟩ := ha₂
    obtain ⟨b₁', hb₁', rfl⟩ := hb₁; obtain ⟨b₂', hb₂', rfl⟩ := hb₂
    rw [← map_add, ← map_add] at heq
    obtain ⟨rfl, rfl⟩ := h.eq_of_add_eq ha₁' ha₂' hb₁' hb₂' (e.injective heq); exact ⟨rfl, rfl⟩

/-- Invariance of `IsDirectSum` under an additive group isomorphism `e : G ≃+ G'`. -/
@[simp] theorem isDirectSum_image_addEquiv_iff (e : G ≃+ G') {A B : Set G} :
    IsDirectSum (e '' A) (e '' B) ↔ IsDirectSum A B :=
  ⟨fun h ↦ by simpa [Set.image_image] using h.image_addEquiv e.symm, IsDirectSum.image_addEquiv e⟩

/-- A subset $A \subseteq G$ tiles $G$ by translations if $A + B = G$ is a direct sum for some
complement $B \subseteq G$. -/
def IsGroupTile (A : Set G) : Prop := ∃ B : Set G, IsDirectSum A B
lemma isGroupTile_def (A : Set G) : IsGroupTile A = ∃ B : Set G, IsDirectSum A B := by rfl
@[simp, grind =] lemma isGroupTile_iff {A : Set G} :
    IsGroupTile A ↔ ∃ B : Set G, IsDirectSum A B := by rfl
lemma isGroupTile_vadd_iff {A : Set G} (g : G) :
    IsGroupTile (g +ᵥ A) ↔ IsGroupTile A := by
  simp only [isGroupTile_iff, isDirectSum_vadd_left_iff]

/-- Group tiling is invariant under any additive group isomorphism `e : G ≃+ G'`. -/
theorem isGroupTile_image_addEquiv_iff (e : G ≃+ G') {A : Set G} :
    IsGroupTile (e '' A) ↔ IsGroupTile A := by
  refine ⟨fun ⟨B', hB'⟩ ↦ ⟨e.symm '' B', ?_⟩, fun ⟨B, hB⟩ ↦ ⟨e '' B, hB.image_addEquiv e⟩⟩
  rw [← isDirectSum_image_addEquiv_iff e]; simpa [Set.image_image] using hB'

/-- In a finite commutative group $G$, $A + B = G$ is a direct sum if and only if
$|A|\,|B| = |G|$ and $(A - A) \cap (B - B) = \{0\}$. -/
theorem isDirectSum_iff_ncard_mul_and_inter_sub [Fintype G] {A B : Set G} :
    IsDirectSum A B ↔ A.ncard * B.ncard = Fintype.card G ∧ (A - A) ∩ (B - B) = {0} := by
  classical
  let φ : A × B → G := fun p ↦ p.1.1 + p.2.1
  have hbij_iff : IsDirectSum A B ↔ Bijective φ := (Function.bijective_iff_existsUnique φ).symm
  have hcardA : Fintype.card A = A.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcardB : Fintype.card B = B.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  constructor
  · intro h; refine ⟨?_, h.inter_sub_eq_singleton_zero⟩
    rw [← hcardA, ← hcardB, ← Fintype.card_prod]; exact Fintype.card_of_bijective (hbij_iff.mp h)
  · rintro ⟨hcard, hsub⟩
    rw [hbij_iff, Fintype.bijective_iff_injective_and_card, Fintype.card_prod, hcardA, hcardB]
    refine ⟨fun p₁ p₂ hp ↦ ?_, hcard⟩
    have h' : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := hp
    have hmem : p₁.1.1 - p₂.1.1 ∈ (A - A) ∩ (B - B) :=
      ⟨⟨p₁.1.1, p₁.1.2, p₂.1.1, p₂.1.2, rfl⟩, ⟨p₂.2.1, p₂.2.2, p₁.2.1, p₁.2.2, by
        calc p₂.2.1 - p₁.2.1 = (p₂.1.1 + p₂.2.1) - (p₂.1.1 + p₁.2.1) := by abel
          _ = (p₁.1.1 + p₁.2.1) - (p₂.1.1 + p₁.2.1) := by rw [← h']
          _ = p₁.1.1 - p₂.1.1 := by abel⟩⟩
    have ha : p₁.1.1 = p₂.1.1 := sub_eq_zero.mp (Set.mem_singleton_iff.mp (hsub ▸ hmem))
    exact Prod.ext (Subtype.ext ha) (Subtype.ext (add_left_cancel (by rwa [ha] at h')))
end DirectSum

/-! ### 2. Pontryagin character sums and finite spectrality -/

section OrthogonalBasisHelper
private lemma orthogonal_basis_fun_iff {α β : Type*} [Fintype α] [Fintype β]
    {M : β → α → ℂ} (hdiag : ∀ b a, star (M b a) * M b a = 1) :
    ((∀ b₁ b₂, b₁ ≠ b₂ → ∑ a, star (M b₁ a) * M b₂ a = 0) ∧
      LinearIndependent ℂ M ∧ Submodule.span ℂ (Set.range M) = ⊤) ↔
      Fintype.card β = Fintype.card α ∧
        ∀ b₁ b₂, b₁ ≠ b₂ → ∑ a, star (M b₁ a) * M b₂ a = 0 := by
  classical
  constructor
  · rintro ⟨horth, hli, hspan⟩
    have hfr := Module.finrank_eq_card_basis (Basis.mk hli hspan.ge)
    rw [Module.finrank_fintype_fun_eq_card] at hfr; exact ⟨hfr.symm, horth⟩
  · rintro ⟨hcard, horth⟩
    rcases isEmpty_or_nonempty α with hα | hα
    · have : IsEmpty β := Fintype.card_eq_zero_iff.mp (hcard.trans Fintype.card_eq_zero)
      exact ⟨horth, linearIndependent_empty_type, Subsingleton.elim _ ⊤⟩
    · have : Nonempty β := Fintype.card_pos_iff.mp (hcard.symm ▸ Fintype.card_pos)
      have hli : LinearIndependent ℂ M := by
        rw [linearIndependent_iff']; intro s c hc b₀ hb₀
        have hsum0 : ∑ a : α, star (M b₀ a) * (∑ b ∈ s, c b • M b) a = 0 := by rw [hc]; simp
        have hexp : (∑ a : α, star (M b₀ a) * (∑ b ∈ s, c b • M b) a) =
            ∑ b ∈ s, c b * ∑ a : α, star (M b₀ a) * M b a := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hexp, Finset.sum_eq_single b₀ (fun b _ hne ↦ by rw [horth b₀ b hne.symm, mul_zero])
          (fun hnot ↦ (hnot hb₀).elim)] at hsum0
        simp_rw [hdiag b₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      have hfr : Fintype.card β = Module.finrank ℂ (α → ℂ) := by
        rw [Module.finrank_fintype_fun_eq_card, hcard]
      refine ⟨horth, hli, ?_⟩
      rw [← coe_basisOfLinearIndependentOfCardEqFinrank hli hfr]
      exact (basisOfLinearIndependentOfCardEqFinrank hli hfr).span_eq

private lemma finsum_mem_eq_sum_coe {α : Type*} {s : Set α} (hs : s.Finite) [Fintype s]
    (f : α → ℂ) : (∑ᶠ x ∈ s, f x) = ∑ x : s, f x.1 := by
  rw [finsum_mem_eq_finite_toFinset_sum f hs]
  exact Finset.sum_bij (fun x hx ↦ ⟨x, hs.mem_toFinset.mp hx⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨x, hx⟩ _ ↦ ⟨x, hs.mem_toFinset.mpr hx, rfl⟩) (fun _ _ ↦ rfl)
end OrthogonalBasisHelper

section DualCharacters
variable {G G' : Type*} [AddCommGroup G] [AddCommGroup G']

/-- The Fourier transform $\widehat{\mathbf{1}_A}(\chi) = \sum_{a \in A} \chi(a)$ of the indicator
of $A \subseteq G$ at an additive character $\chi : G \to \mathbb{C}^\times$. -/
noncomputable def charSum (A : Set G) (χ : AddChar G ℂ) : ℂ := ∑ᶠ a ∈ A, χ a
lemma charSum_def (A : Set G) (χ : AddChar G ℂ) : charSum A χ = ∑ᶠ a ∈ A, χ a := by rfl
@[simp] lemma charSum_empty (χ : AddChar G ℂ) : charSum (∅ : Set G) χ = 0 := by simp [charSum]
@[simp] lemma charSum_singleton (a : G) (χ : AddChar G ℂ) : charSum {a} χ = χ a := by simp [charSum]
@[simp] lemma charSum_coe_finset (s : Finset G) (χ : AddChar G ℂ) :
    charSum (s : Set G) χ = ∑ a ∈ s, χ a := by rw [charSum_def, finsum_mem_coe_finset]
lemma charSum_eq_sum_toFinset (A : Set G) [Fintype A] (χ : AddChar G ℂ) :
    charSum A χ = ∑ a ∈ A.toFinset, χ a := by rw [charSum_def, finsum_mem_eq_toFinset_sum]

@[simp] lemma charSum_zero (A : Set G) : charSum A 0 = A.ncard := by
  by_cases hA : A.Finite
  · classical
    let _ : Fintype A := hA.fintype
    rw [charSum_eq_sum_toFinset, Set.ncard_eq_toFinset_card A hA]; simp
  · rw [Set.Infinite.ncard hA, Nat.cast_zero, charSum_def, finsum_mem_def]
    exact finsum_of_infinite_support (by simpa [Set.support_indicator] using hA)

lemma charSum_union_disjoint [Finite G] {A B : Set G} (hAB : Disjoint A B) (χ : AddChar G ℂ) :
    charSum (A ∪ B) χ = charSum A χ + charSum B χ := finsum_mem_union hAB A.toFinite B.toFinite

lemma charSum_vadd (g : G) (A : Set G) (χ : AddChar G ℂ) :
    charSum (g +ᵥ A) χ = χ g * charSum A χ := by
  rw [charSum_def, show g +ᵥ A = (fun a ↦ g + a) '' A from rfl,
    finsum_mem_image (add_right_injective g).injOn, charSum_def]
  simp_rw [χ.map_add_eq_mul]; exact (mul_finsum_mem _ _).symm

private lemma star_apply_mul_self [Finite G] (χ : AddChar G ℂ) (a : G) :
    star (χ a) * χ a = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj', χ.norm_apply a]; norm_num

private lemma neg_addChar_apply [Finite G] (χ : AddChar G ℂ) (a : G) : (-χ) a = star (χ a) := by
  have h1 : (-χ) a * χ a = 1 := by rw [← AddChar.add_apply, neg_add_cancel, AddChar.zero_apply]
  have h2 : star (χ a) * χ a = 1 := star_apply_mul_self χ a
  exact mul_right_cancel₀ (fun h0 ↦ by simp [h0] at h2) (h1.trans h2.symm)

private lemma star_apply_mul_apply [Finite G] (χ₁ χ₂ : AddChar G ℂ) (a : G) :
    star (χ₁ a) * χ₂ a = (χ₂ - χ₁) a := by
  rw [sub_eq_add_neg, AddChar.add_apply, neg_addChar_apply, mul_comm]

/-- On a finite commutative group $G$, `charSum A (-χ)` equals `star (charSum A χ)`. -/
theorem charSum_neg [Finite G] (A : Set G) (χ : AddChar G ℂ) :
    charSum A (-χ) = star (charSum A χ) := by
  classical
  cases nonempty_fintype G
  rw [charSum_eq_sum_toFinset, charSum_eq_sum_toFinset, Complex.star_def, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [neg_addChar_apply, Complex.star_def]

/-- Transforming `charSum` along an additive isomorphism `e : G ≃+ G'`. -/
theorem charSum_image_addEquiv (e : G ≃+ G') (A : Set G) (χ : AddChar G' ℂ) :
    charSum (e '' A) χ = charSum A (χ.compAddMonoidHom e.toAddMonoidHom) := by
  rw [charSum_def, finsum_mem_image e.injective.injOn, charSum_def]; rfl

/-- The Fourier zero set $\mathcal{Z}_A = \{\chi \in \widehat{G} : \widehat{\mathbf{1}_A}(\chi) =
0\}$ of $A \subseteq G$. -/
def zeroSet (A : Set G) : Set (AddChar G ℂ) := {χ | charSum A χ = 0}
lemma zeroSet_def (A : Set G) : zeroSet A = {χ | charSum A χ = 0} := by rfl
@[simp, grind =] lemma mem_zeroSet_iff {A : Set G} {χ : AddChar G ℂ} :
    χ ∈ zeroSet A ↔ charSum A χ = 0 := by rfl

/-- A set of characters $\Lambda \subseteq \widehat{G}$ is a spectrum of $A \subseteq G$ if the
restricted characters on $A$ are pairwise orthogonal and form a $\mathbb{C}$-basis of $A \to
\mathbb{C}$. -/
def IsDualSpectrum (A : Set G) (Λ : Set (AddChar G ℂ)) : Prop :=
  (∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ → ∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a = 0) ∧
    LinearIndependent ℂ (fun (χ : Λ) (a : A) ↦ χ.1 a.1) ∧
    Submodule.span ℂ (Set.range fun (χ : Λ) (a : A) ↦ χ.1 a.1) = ⊤
lemma isDualSpectrum_def (A : Set G) (Λ : Set (AddChar G ℂ)) :
    IsDualSpectrum A Λ = ((∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ → ∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a = 0) ∧
      LinearIndependent ℂ (fun (χ : Λ) (a : A) ↦ χ.1 a.1) ∧
      Submodule.span ℂ (Set.range fun (χ : Λ) (a : A) ↦ χ.1 a.1) = ⊤) := by rfl
@[grind =] lemma isDualSpectrum_iff {A : Set G} {Λ : Set (AddChar G ℂ)} :
    IsDualSpectrum A Λ ↔ (∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ → ∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a = 0) ∧
      LinearIndependent ℂ (fun (χ : Λ) (a : A) ↦ χ.1 a.1) ∧
      Submodule.span ℂ (Set.range fun (χ : Λ) (a : A) ↦ χ.1 a.1) = ⊤ := by rfl

/-- In a finite commutative group $G$, $\Lambda \subseteq \widehat{G}$ is a spectrum of
$A \subseteq G$ if and only if $|\Lambda| = |A|$ and
$(\Lambda - \Lambda) \setminus \{0\} \subseteq \mathcal{Z}_A$. -/
theorem isDualSpectrum_iff_ncard_and_sub_subset_zeroSet [Finite G]
    {A : Set G} {Λ : Set (AddChar G ℂ)} :
    IsDualSpectrum A Λ ↔ Λ.ncard = A.ncard ∧ (Λ - Λ) \ {0} ⊆ zeroSet A := by
  classical
  cases nonempty_fintype G
  have hcardA : Fintype.card A = A.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcardΛ : Fintype.card Λ = Λ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_eq : ∀ χ₁ χ₂ : AddChar G ℂ,
      (∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a) = ∑ a : A, star (χ₁ a.1) * χ₂ a.1 :=
    fun χ₁ χ₂ ↦ finsum_mem_eq_sum_coe A.toFinite (fun a ↦ star (χ₁ a) * χ₂ a)
  have horth_iff : (∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ → ∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a = 0) ↔
      (∀ b₁ b₂ : Λ, b₁ ≠ b₂ → ∑ a : A, star (b₁.1 a.1) * b₂.1 a.1 = 0) :=
    ⟨fun h b₁ b₂ hne ↦ hsum_eq b₁.1 b₂.1 ▸ h b₁.1 b₁.2 b₂.1 b₂.2 (Subtype.coe_ne_coe.mpr hne),
     fun h χ₁ h₁ χ₂ h₂ hne ↦
       (hsum_eq χ₁ χ₂).trans (h ⟨χ₁, h₁⟩ ⟨χ₂, h₂⟩ (Subtype.coe_ne_coe.mp hne))⟩
  have hsub_iff : (∀ χ₁ ∈ Λ, ∀ χ₂ ∈ Λ, χ₁ ≠ χ₂ → ∑ᶠ a ∈ A, star (χ₁ a) * χ₂ a = 0) ↔
      (Λ - Λ) \ {0} ⊆ zeroSet A := by
    simp_rw [star_apply_mul_apply, ← charSum_def]; constructor
    · rintro h ξ ⟨hmem, hne0⟩; obtain ⟨χ₂, h₂, χ₁, h₁, rfl⟩ := Set.mem_sub.mp hmem
      rw [mem_zeroSet_iff]
      exact h χ₁ h₁ χ₂ h₂ fun heq ↦ hne0 (Set.mem_singleton_iff.mpr (sub_eq_zero.mpr heq.symm))
    · intro h χ₁ h₁ χ₂ h₂ hne
      exact h ⟨Set.sub_mem_sub h₂ h₁,
        fun h0 ↦ hne (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0)).symm⟩
  rw [isDualSpectrum_iff, horth_iff,
    orthogonal_basis_fun_iff (fun b a ↦ star_apply_mul_self b.1 a.1),
    hcardΛ, hcardA, ← horth_iff, hsub_iff]

/-- Contravariant dual group isomorphism `AddChar G' ℂ ≃+ AddChar G ℂ` induced by `e : G ≃+ G'`. -/
def dualAddEquiv (e : G ≃+ G') : AddChar G' ℂ ≃+ AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom e.toAddMonoidHom
  invFun ψ := ψ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv χ := by ext y; simp
  right_inv ψ := by ext x; simp
  map_add' _ _ := by ext x; simp
@[simp] lemma dualAddEquiv_apply (e : G ≃+ G') (χ : AddChar G' ℂ) (x : G) :
    dualAddEquiv e χ x = χ (e x) := by rfl
@[simp] lemma dualAddEquiv_symm_apply (e : G ≃+ G') (ψ : AddChar G ℂ) (y : G') :
    (dualAddEquiv e).symm ψ y = ψ (e.symm y) := by rfl

/-- Transfer of `IsDualSpectrum` along an additive isomorphism `e : G ≃+ G'`. -/
theorem isDualSpectrum_image_addEquiv_iff [Finite G] [Finite G'] (e : G ≃+ G')
    {A : Set G} {Λ' : Set (AddChar G' ℂ)} :
    IsDualSpectrum (e '' A) Λ' ↔ IsDualSpectrum A (dualAddEquiv e '' Λ') := by
  rw [isDualSpectrum_iff_ncard_and_sub_subset_zeroSet,
    isDualSpectrum_iff_ncard_and_sub_subset_zeroSet,
    Set.ncard_image_of_injective A e.injective,
    Set.ncard_image_of_injective Λ' (dualAddEquiv e).injective]
  refine and_congr_right fun _ ↦ ⟨fun h ψ ⟨hmem, hne0⟩ ↦ ?_, fun h χ ⟨hmem, hne0⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨χ₂, h₂, rfl⟩, _, ⟨χ₁, h₁, rfl⟩, rfl⟩ := Set.mem_sub.mp hmem
    rw [mem_zeroSet_iff, ← map_sub]
    have hz := h ⟨Set.sub_mem_sub h₂ h₁, fun h0 ↦ hne0 (Set.mem_singleton_iff.mpr
      (by rw [← map_sub, Set.mem_singleton_iff.mp h0, map_zero]))⟩
    rwa [mem_zeroSet_iff, charSum_image_addEquiv] at hz
  · obtain ⟨χ₂, h₂, χ₁, h₁, rfl⟩ := Set.mem_sub.mp hmem
    rw [mem_zeroSet_iff, charSum_image_addEquiv]
    change charSum A (dualAddEquiv e (χ₂ - χ₁)) = 0
    rw [← mem_zeroSet_iff, map_sub]
    refine h ⟨Set.sub_mem_sub ⟨χ₂, h₂, rfl⟩ ⟨χ₁, h₁, rfl⟩, fun h0 ↦ hne0 ?_⟩
    refine Set.mem_singleton_iff.mpr ((map_eq_zero_iff (dualAddEquiv e)
      (dualAddEquiv e).injective).mp ?_)
    rw [map_sub]; exact Set.mem_singleton_iff.mp h0

private lemma isDualSpectrum_doubleDual_mp [Finite G] {A : Set G} {Λ : Set (AddChar G ℂ)}
    (h : IsDualSpectrum A Λ) : IsDualSpectrum Λ (AddChar.doubleDualEquiv '' A) := by
  classical
  cases nonempty_fintype G
  obtain ⟨hcard, hsub⟩ := isDualSpectrum_iff_ncard_and_sub_subset_zeroSet.mp h
  rw [isDualSpectrum_iff_ncard_and_sub_subset_zeroSet,
    Set.ncard_image_of_injective A AddChar.doubleDualEquiv.injective]
  refine ⟨hcard.symm, ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hm_pos : 0 < Fintype.card A := by
    have : Nonempty A := hAne.to_subtype; exact Fintype.card_pos
  have hm_ne : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  obtain ⟨eqv⟩ := Fintype.truncEquivOfCardEq
    (by simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hcard :
      Fintype.card Λ = Fintype.card A)
  let P : Matrix Λ A ℂ := fun χ a ↦ χ.1 a.1
  let Q : Matrix A Λ ℂ := fun a χ ↦ (Fintype.card A : ℂ)⁻¹ * star (χ.1 a.1)
  have hPQ : P * Q = 1 := by
    ext χ₁ χ₂; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [P, Q]
    rw [show (∑ a : A, χ₁.1 a.1 * ((Fintype.card A : ℂ)⁻¹ * star (χ₂.1 a.1))) =
        (Fintype.card A : ℂ)⁻¹ * ∑ a : A, star (χ₂.1 a.1) * χ₁.1 a.1 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring]
    split_ifs with heq
    · subst heq
      simp_rw [star_apply_mul_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hm_ne
    · have hz := hsub ⟨Set.sub_mem_sub χ₁.2 χ₂.2, sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr heq)⟩
      rw [mem_zeroSet_iff, charSum_def, finsum_mem_eq_sum_coe A.toFinite] at hz
      simp_rw [star_apply_mul_apply]; rw [hz, mul_zero]
  let P' : Matrix A A ℂ := P.submatrix eqv.symm id
  let Q' : Matrix A A ℂ := Q.submatrix id eqv.symm
  have hP'Q' : P' * Q' = 1 := by
    ext a₁ a₂
    simpa [Matrix.mul_apply, Matrix.one_apply, P', Q', eqv.symm.injective.eq_iff] using
      congr_fun (congr_fun hPQ (eqv.symm a₁)) (eqv.symm a₂)
  have hQ'P' : Q' * P' = 1 := mul_eq_one_comm.mp hP'Q'
  rintro Φ ⟨hmem, hne0⟩
  obtain ⟨_, ⟨a₂, ha₂, rfl⟩, _, ⟨a₁, ha₁, rfl⟩, rfl⟩ := Set.mem_sub.mp hmem
  have ha_ne : (⟨a₁, ha₁⟩ : A) ≠ ⟨a₂, ha₂⟩ := fun heq ↦ hne0 (by
    have h12 : a₁ = a₂ := congrArg Subtype.val heq; simp [h12])
  have hentry := congr_fun (congr_fun hQ'P' ⟨a₁, ha₁⟩) ⟨a₂, ha₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  simp only [ha_ne, ↓reduceIte, P', Q', Matrix.submatrix_apply, id_eq] at hentry
  rw [eqv.symm.sum_comp (fun χ : Λ ↦ Q ⟨a₁, ha₁⟩ χ * P χ ⟨a₂, ha₂⟩),
    show (∑ χ : Λ, Q ⟨a₁, ha₁⟩ χ * P χ ⟨a₂, ha₂⟩) =
        (Fintype.card A : ℂ)⁻¹ * ∑ χ : Λ, star (χ.1 a₁) * χ.1 a₂ by
      simp only [P, Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ by ring,
    mul_eq_zero] at hentry
  rw [mem_zeroSet_iff, charSum_def, finsum_mem_eq_sum_coe Λ.toFinite]
  refine (Finset.sum_congr rfl fun χ _ ↦ ?_).trans (hentry.resolve_left (inv_ne_zero hm_ne))
  rw [← star_apply_mul_apply]; rfl

/-- Pontryagin double-dual spectral symmetry: $\Lambda \subseteq \widehat{G}$ is a spectrum of
$A \subseteq G$ if and only if the canonical image of $A$ in $\widehat{\widehat{G}}$ is a spectrum
of $\Lambda$. -/
theorem isDualSpectrum_doubleDual_iff [Finite G] {A : Set G} {Λ : Set (AddChar G ℂ)} :
    IsDualSpectrum A Λ ↔ IsDualSpectrum Λ (AddChar.doubleDualEquiv '' A) := by
  refine ⟨isDualSpectrum_doubleDual_mp, fun h ↦ ?_⟩
  have h2 := (isDualSpectrum_image_addEquiv_iff AddChar.doubleDualEquiv).mp
    (isDualSpectrum_doubleDual_mp h)
  have hid : ∀ χ : AddChar G ℂ,
      dualAddEquiv AddChar.doubleDualEquiv (AddChar.doubleDualEquiv χ) = χ := fun χ ↦ by ext a; rfl
  have himg : dualAddEquiv AddChar.doubleDualEquiv '' (AddChar.doubleDualEquiv '' Λ) = Λ := by
    ext χ; constructor
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩; rwa [hid ψ]
    · intro hχ; exact ⟨_, ⟨χ, hχ, rfl⟩, hid χ⟩
  rwa [himg] at h2

/-- A subset $A \subseteq G$ is spectral in $\widehat{G}$ if it admits a spectrum $\Lambda$. -/
def IsSpectralFinite (A : Set G) : Prop := ∃ Λ : Set (AddChar G ℂ), IsDualSpectrum A Λ
lemma isSpectralFinite_def (A : Set G) :
    IsSpectralFinite A = ∃ Λ : Set (AddChar G ℂ), IsDualSpectrum A Λ := by rfl
@[simp, grind =] lemma isSpectralFinite_iff {A : Set G} :
    IsSpectralFinite A ↔ ∃ Λ : Set (AddChar G ℂ), IsDualSpectrum A Λ := by rfl

/-- Spectrality in finite commutative groups is invariant under any additive isomorphism
`e : G ≃+ G'`. -/
theorem isSpectralFinite_image_addEquiv_iff [Finite G] [Finite G'] (e : G ≃+ G')
    {A : Set G} : IsSpectralFinite (e '' A) ↔ IsSpectralFinite A := by
  simp only [isSpectralFinite_iff]
  refine ⟨fun ⟨Λ', hΛ'⟩ ↦ ⟨dualAddEquiv e '' Λ', (isDualSpectrum_image_addEquiv_iff e).mp hΛ'⟩,
    fun ⟨Λ, hΛ⟩ ↦ ⟨(dualAddEquiv e).symm '' Λ, (isDualSpectrum_image_addEquiv_iff e).mpr ?_⟩⟩
  simpa [Set.image_image] using hΛ

/-- $S \subseteq \widehat{G}$ is a universal spectrum for $T \subseteq G$ if $S$ is a spectrum of
every tiling complement $B$ satisfying $T + B = G$. -/
def IsUniversalSpectrum (T : Set G) (S : Set (AddChar G ℂ)) : Prop :=
  ∀ B : Set G, IsDirectSum T B → IsDualSpectrum B S
lemma isUniversalSpectrum_def (T : Set G) (S : Set (AddChar G ℂ)) :
    IsUniversalSpectrum T S = ∀ B : Set G, IsDirectSum T B → IsDualSpectrum B S := by rfl
@[simp, grind =] lemma isUniversalSpectrum_iff {T : Set G} {S : Set (AddChar G ℂ)} :
    IsUniversalSpectrum T S ↔ ∀ B : Set G, IsDirectSum T B → IsDualSpectrum B S := by rfl

/-- $C \subseteq \widehat{G}$ is a universal tiling complement for $E \subseteq G$ if $\Lambda +
C = \widehat{G}$ is a direct sum for every spectrum $\Lambda$ of $E$. -/
def IsUniversalTilingComplement (E : Set G) (C : Set (AddChar G ℂ)) : Prop :=
  ∀ Λ : Set (AddChar G ℂ), IsDualSpectrum E Λ → IsDirectSum Λ C
lemma isUniversalTilingComplement_def (E : Set G) (C : Set (AddChar G ℂ)) :
    IsUniversalTilingComplement E C =
      ∀ Λ : Set (AddChar G ℂ), IsDualSpectrum E Λ → IsDirectSum Λ C := by rfl
@[simp, grind =] lemma isUniversalTilingComplement_iff {E : Set G} {C : Set (AddChar G ℂ)} :
    IsUniversalTilingComplement E C ↔
      ∀ Λ : Set (AddChar G ℂ), IsDualSpectrum E Λ → IsDirectSum Λ C := by rfl
end DualCharacters

/-! ### 3. Product duals and self-duality on $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ -/

section ProductDual
variable {H₁ H₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]

/-- Canonical additive isomorphism $\widehat{H_1} \times \widehat{H_2} \simeq \widehat{H_1 \times
H_2}$ sending $(\chi_1, \chi_2)$ to $(x_1, x_2) \mapsto \chi_1(x_1)\,\chi_2(x_2)$. -/
def prodAddCharEquiv : AddChar H₁ ℂ × AddChar H₂ ℂ ≃+ AddChar (H₁ × H₂) ℂ where
  toFun χ :=
    { toFun := fun p ↦ χ.1 p.1 * χ.2 p.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]; ring }
  invFun ψ :=
    (ψ.compAddMonoidHom (AddMonoidHom.inl H₁ H₂), ψ.compAddMonoidHom (AddMonoidHom.inr H₁ H₂))
  left_inv χ := by ext x <;> simp
  right_inv ψ := by
    ext ⟨x, y⟩
    simp only [AddChar.coe_mk, AddChar.compAddMonoidHom_apply, AddMonoidHom.inl_apply,
      AddMonoidHom.inr_apply, ← ψ.map_add_eq_mul, Prod.mk_add_mk, add_zero, zero_add]
  map_add' _ _ := by
    ext ⟨x, y⟩; simp only [AddChar.coe_mk, Prod.fst_add, Prod.snd_add, AddChar.add_apply]; ring
@[simp] lemma prodAddCharEquiv_apply (χ : AddChar H₁ ℂ × AddChar H₂ ℂ) (p : H₁ × H₂) :
    prodAddCharEquiv χ p = χ.1 p.1 * χ.2 p.2 := by rfl
@[simp] lemma prodAddCharEquiv_symm_fst_apply (ψ : AddChar (H₁ × H₂) ℂ) (x : H₁) :
    (prodAddCharEquiv.symm ψ).1 x = ψ (x, 0) := by rfl
@[simp] lemma prodAddCharEquiv_symm_snd_apply (ψ : AddChar (H₁ × H₂) ℂ) (y : H₂) :
    (prodAddCharEquiv.symm ψ).2 y = ψ (0, y) := by rfl

/-- Product factorization of `charSum` on $A_1 \times A_2 \subseteq H_1 \times H_2$. -/
theorem charSum_prod [Finite H₁] [Finite H₂] (A₁ : Set H₁) (A₂ : Set H₂)
    (χ₁ : AddChar H₁ ℂ) (χ₂ : AddChar H₂ ℂ) :
    charSum (A₁ ×ˢ A₂) (prodAddCharEquiv (χ₁, χ₂)) = charSum A₁ χ₁ * charSum A₂ χ₂ := by
  classical
  cases nonempty_fintype H₁; cases nonempty_fintype H₂
  rw [charSum_eq_sum_toFinset, charSum_eq_sum_toFinset, charSum_eq_sum_toFinset,
    Set.toFinset_prod, Finset.sum_product]
  simp_rw [prodAddCharEquiv_apply, ← Finset.mul_sum, ← Finset.sum_mul]
end ProductDual

section ZModSelfDual

/-- Canonical additive isomorphism $\mathbb{Z}_n \simeq \widehat{\mathbb{Z}_n}$ sending $\xi$ to
$x \mapsto e^{2\pi i \xi x / n}$ (`ZMod.stdAddChar (ξ * x)`). -/
noncomputable def zmodAddCharEquiv (n : ℕ) [NeZero n] : ZMod n ≃+ AddChar (ZMod n) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := fun ξ ↦
         { toFun := fun x ↦ ZMod.stdAddChar (ξ * x)
           map_zero_eq_one' := by simp
           map_add_eq_mul' := fun x y ↦ by rw [mul_add, AddChar.map_add_eq_mul] }
       map_zero' := by ext x; simp
       map_add' := fun _ _ ↦ by ext x; simp [add_mul, AddChar.map_add_eq_mul] } :
      ZMod n →+ AddChar (ZMod n) ℂ) <| by
    rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
    refine ⟨fun ξ₁ ξ₂ h ↦ ZMod.injective_stdAddChar ?_, rfl⟩
    simpa using DFunLike.congr_fun h 1
@[simp] lemma zmodAddCharEquiv_apply (n : ℕ) [NeZero n] (ξ x : ZMod n) :
    zmodAddCharEquiv n ξ x = ZMod.stdAddChar (ξ * x) := by rfl

/-- Explicit self-dual isomorphism $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2} \simeq
\widehat{\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}}$ sending $(\xi_1, \xi_2)$ to
$(x_1, x_2) \mapsto e^{2\pi i (\xi_1 x_1 / n_1 + \xi_2 x_2 / n_2)}$. -/
noncomputable def prodZModDualEquiv (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] :
    ZMod n₁ × ZMod n₂ ≃+ AddChar (ZMod n₁ × ZMod n₂) ℂ :=
  ((zmodAddCharEquiv n₁).prodCongr (zmodAddCharEquiv n₂)).trans prodAddCharEquiv
@[simp] lemma prodZModDualEquiv_apply (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂]
    (ξ x : ZMod n₁ × ZMod n₂) : prodZModDualEquiv n₁ n₂ ξ x =
      ZMod.stdAddChar (ξ.1 * x.1) * ZMod.stdAddChar (ξ.2 * x.2) := by rfl
lemma prodZModDualEquiv_swap (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (ξ x : ZMod n₁ × ZMod n₂) :
    prodZModDualEquiv n₁ n₂ ξ x = prodZModDualEquiv n₁ n₂ x ξ := by simp [mul_comm]

/-- Exponential formula $\chi_\xi(x) = \exp\bigl(2\pi i (\xi_1 x_1 / n_1 + \xi_2 x_2 / n_2)\bigr)$
for `prodZModDualEquiv`. -/
theorem prodZModDualEquiv_eq_exp (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (ξ x : ZMod n₁ × ZMod n₂) :
    prodZModDualEquiv n₁ n₂ ξ x = Complex.exp (2 * Real.pi * Complex.I *
      (((ξ.1.val : ℂ) * (x.1.val : ℂ)) / (n₁ : ℂ) +
       ((ξ.2.val : ℂ) * (x.2.val : ℂ)) / (n₂ : ℂ))) := by
  have h1 : ξ.1 * x.1 = (((ξ.1.val * x.1.val : ℕ) : ℤ) : ZMod n₁) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h2 : ξ.2 * x.2 = (((ξ.2.val * x.2.val : ℕ) : ℤ) : ZMod n₂) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [prodZModDualEquiv_apply, h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]
  congr 1; push_cast; ring

variable {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]

/-- The Fourier transform $\widehat{\mathbf{1}_A}(\xi) = \sum_{a \in A} \chi_\xi(a)$ on
$\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$. -/
noncomputable def fourierInd (A : Set (ZMod n₁ × ZMod n₂)) (ξ : ZMod n₁ × ZMod n₂) : ℂ :=
  charSum A (prodZModDualEquiv n₁ n₂ ξ)
lemma fourierInd_def (A : Set (ZMod n₁ × ZMod n₂)) (ξ : ZMod n₁ × ZMod n₂) :
    fourierInd A ξ = charSum A (prodZModDualEquiv n₁ n₂ ξ) := by rfl
@[simp] lemma fourierInd_empty (ξ : ZMod n₁ × ZMod n₂) :
    fourierInd (∅ : Set (ZMod n₁ × ZMod n₂)) ξ = 0 := by simp [fourierInd]
@[simp] lemma fourierInd_singleton (a ξ : ZMod n₁ × ZMod n₂) :
    fourierInd {a} ξ = ZMod.stdAddChar (ξ.1 * a.1) * ZMod.stdAddChar (ξ.2 * a.2) := by
  simp [fourierInd]
@[simp] lemma fourierInd_zero (A : Set (ZMod n₁ × ZMod n₂)) : fourierInd A 0 = A.ncard := by
  rw [fourierInd_def, map_zero, charSum_zero]
lemma fourierInd_eq_sum_toFinset (A : Set (ZMod n₁ × ZMod n₂)) [Fintype A]
    (ξ : ZMod n₁ × ZMod n₂) : fourierInd A ξ =
      ∑ a ∈ A.toFinset, ZMod.stdAddChar (ξ.1 * a.1) * ZMod.stdAddChar (ξ.2 * a.2) := by
  rw [fourierInd_def, charSum_eq_sum_toFinset]; simp only [prodZModDualEquiv_apply]
lemma fourierInd_coe_finset (s : Finset (ZMod n₁ × ZMod n₂)) (ξ : ZMod n₁ × ZMod n₂) :
    fourierInd (s : Set (ZMod n₁ × ZMod n₂)) ξ =
      ∑ a ∈ s, ZMod.stdAddChar (ξ.1 * a.1) * ZMod.stdAddChar (ξ.2 * a.2) := by
  rw [fourierInd_def, charSum_coe_finset]; simp only [prodZModDualEquiv_apply]
lemma fourierInd_neg (A : Set (ZMod n₁ × ZMod n₂)) (ξ : ZMod n₁ × ZMod n₂) :
    fourierInd A (-ξ) = star (fourierInd A ξ) := by
  rw [fourierInd_def, map_neg, charSum_neg, fourierInd_def]

/-- Self-dual spectrality on $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ via `prodZModDualEquiv`. -/
def IsSpectrum2D (A Λ : Set (ZMod n₁ × ZMod n₂)) : Prop :=
  IsDualSpectrum A (prodZModDualEquiv n₁ n₂ '' Λ)
lemma isSpectrum2D_def (A Λ : Set (ZMod n₁ × ZMod n₂)) :
    IsSpectrum2D A Λ = IsDualSpectrum A (prodZModDualEquiv n₁ n₂ '' Λ) := by rfl
@[grind =] lemma isSpectrum2D_iff {A Λ : Set (ZMod n₁ × ZMod n₂)} :
    IsSpectrum2D A Λ ↔ IsDualSpectrum A (prodZModDualEquiv n₁ n₂ '' Λ) := by rfl

/-- Characterization of `IsSpectrum2D A Λ` via equal cardinalities and vanishing of `fourierInd A`
on nonzero differences in $\Lambda - \Lambda$. -/
theorem isSpectrum2D_iff_ncard_and_fourierInd {A Λ : Set (ZMod n₁ × ZMod n₂)} :
    IsSpectrum2D A Λ ↔ Λ.ncard = A.ncard ∧
      ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → fourierInd A (ξ₂ - ξ₁) = 0 := by
  let e := prodZModDualEquiv n₁ n₂
  rw [isSpectrum2D_iff, isDualSpectrum_iff_ncard_and_sub_subset_zeroSet,
    Set.ncard_image_of_injective Λ e.injective]
  refine and_congr_right fun _ ↦ ⟨fun h ξ₁ h₁ ξ₂ h₂ hne ↦ ?_, fun h χ ⟨hsub, hne0⟩ ↦ ?_⟩
  · rw [fourierInd_def, ← mem_zeroSet_iff, map_sub]
    refine h ⟨Set.sub_mem_sub ⟨ξ₂, h₂, rfl⟩ ⟨ξ₁, h₁, rfl⟩, fun h0 ↦ ?_⟩
    rw [Set.mem_singleton_iff, ← map_sub] at h0
    exact hne (sub_eq_zero.mp ((map_eq_zero_iff e e.injective).mp h0)).symm
  · obtain ⟨_, ⟨ξ₂, h₂, rfl⟩, _, ⟨ξ₁, h₁, rfl⟩, rfl⟩ := Set.mem_sub.mp hsub
    rw [mem_zeroSet_iff, ← map_sub]; exact h ξ₁ h₁ ξ₂ h₂ fun heq ↦ hne0 (by simp [heq])

/-- $A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ is spectral iff it admits a spectrum
$\Lambda \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ under `IsSpectrum2D`. -/
theorem isSpectralFinite_iff_exists_isSpectrum2D {A : Set (ZMod n₁ × ZMod n₂)} :
    IsSpectralFinite A ↔ ∃ Λ : Set (ZMod n₁ × ZMod n₂), IsSpectrum2D A Λ := by
  rw [isSpectralFinite_iff]
  refine ⟨fun ⟨Λ', hΛ'⟩ ↦ ⟨(prodZModDualEquiv n₁ n₂).symm '' Λ', ?_⟩,
    fun ⟨Λ, hΛ⟩ ↦ ⟨prodZModDualEquiv n₁ n₂ '' Λ, hΛ⟩⟩
  rw [isSpectrum2D_iff]; simpa [Set.image_image] using hΛ'

/-- Exact self-dual symmetry on $\mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$: $\Lambda$ is a spectrum
of $A$ if and only if $A$ is a spectrum of $\Lambda$. -/
theorem isSpectrum2D_comm {A Λ : Set (ZMod n₁ × ZMod n₂)} :
    IsSpectrum2D A Λ ↔ IsSpectrum2D Λ A := by
  let e := prodZModDualEquiv n₁ n₂
  rw [isSpectrum2D_iff, isDualSpectrum_doubleDual_iff,
    isDualSpectrum_image_addEquiv_iff e, isSpectrum2D_iff]
  have himg : dualAddEquiv e '' (AddChar.doubleDualEquiv '' A) = e '' A := by
    rw [Set.image_image]; refine Set.image_congr fun a _ ↦ ?_
    ext ξ; exact prodZModDualEquiv_swap n₁ n₂ ξ a
  rw [himg]
end ZModSelfDual

/-! ### 4. Layer-amplification principles -/

section LayerAmplification

/-- The $t$-layer $X_t = \{h \in H : (h, t) \in X\}$ of $X \subseteq H \times \mathbb{Z}_q$. -/
def layerSlice {H : Type*} {q : ℕ} (X : Set (H × ZMod q)) (t : ZMod q) : Set H := {h | (h, t) ∈ X}
lemma layerSlice_def {H : Type*} {q : ℕ} (X : Set (H × ZMod q)) (t : ZMod q) :
    layerSlice X t = {h | (h, t) ∈ X} := by rfl
@[simp, grind =] lemma mem_layerSlice_iff {H : Type*} {q : ℕ} {X : Set (H × ZMod q)}
    {t : ZMod q} {h : H} : h ∈ layerSlice X t ↔ (h, t) ∈ X := by rfl

/-- The layered union $\mathcal{A} = \bigcup_{t \in \mathbb{Z}_q} (B_{\jmath(t)} \times \{t\})
\subseteq H \times \mathbb{Z}_q$. -/
def layerUnion {H : Type*} {q r : ℕ} (B : Fin r → Set H) (j : ZMod q → Fin r) :
    Set (H × ZMod q) := ⋃ t : ZMod q, B (j t) ×ˢ {t}
lemma layerUnion_def {H : Type*} {q r : ℕ} (B : Fin r → Set H) (j : ZMod q → Fin r) :
    layerUnion B j = ⋃ t : ZMod q, B (j t) ×ˢ {t} := by rfl
@[simp, grind =] lemma mem_layerUnion_iff {H : Type*} {q r : ℕ}
    {B : Fin r → Set H} {j : ZMod q → Fin r} {p : H × ZMod q} :
    p ∈ layerUnion B j ↔ p.1 ∈ B (j p.2) := by simp [layerUnion]
@[simp] lemma layerSlice_layerUnion {H : Type*} {q r : ℕ}
    (B : Fin r → Set H) (j : ZMod q → Fin r) (t : ZMod q) :
    layerSlice (layerUnion B j) t = B (j t) := by ext h; simp

private lemma pairwiseDisjoint_layerFinset {H : Type*} {q : ℕ} [NeZero q]
    (s : ZMod q → Finset H) : ((Finset.univ : Finset (ZMod q)) : Set (ZMod q)).PairwiseDisjoint
      fun t : ZMod q ↦ s t ×ˢ ({t} : Finset (ZMod q)) := by
  intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  rintro ⟨_, t⟩ hp₁ hp₂
  simp only [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
  exact hne (hp₁.2.symm.trans hp₂.2)

/-- If every layer $B_i \subseteq H$ in a finite type $H$ has $m$ elements, then `layerUnion B j`
in $H \times \mathbb{Z}_q$ ($q \ne 0$) has $q m$ elements. -/
theorem ncard_layerUnion {H : Type*} [Finite H] {q r m : ℕ} [NeZero q]
    {B : Fin r → Set H} (hB_card : ∀ i, (B i).ncard = m) (j : ZMod q → Fin r) :
    (layerUnion B j).ncard = q * m := by
  classical
  cases nonempty_fintype H
  have hunion : (layerUnion B j).toFinset =
      Finset.univ.biUnion fun t : ZMod q ↦ (B (j t)).toFinset ×ˢ ({t} : Finset (ZMod q)) := by
    ext ⟨h, t⟩; simp
  rw [Set.ncard_eq_toFinset_card', hunion, Finset.card_biUnion (pairwiseDisjoint_layerFinset _)]
  have hfin : ∀ t : ZMod q, ((B (j t)).toFinset ×ˢ ({t} : Finset (ZMod q))).card = m := fun t ↦ by
    rw [Finset.card_product, Finset.card_singleton, mul_one, ← Set.ncard_eq_toFinset_card',
      hB_card (j t)]
  simp_rw [hfin, Finset.sum_const, Finset.card_univ, ZMod.card q, smul_eq_mul]

/-- Character sum of `layerUnion B j` at $(\xi, \eta) \in \widehat{H} \times
\widehat{\mathbb{Z}_q}$. -/
theorem charSum_layerUnion {H : Type*} [AddCommGroup H] [Finite H] {q r : ℕ} [NeZero q]
    (B : Fin r → Set H) (j : ZMod q → Fin r) (ξ : AddChar H ℂ) (η : AddChar (ZMod q) ℂ) :
    charSum (layerUnion B j) (prodAddCharEquiv (ξ, η)) =
      ∑ t : ZMod q, charSum (B (j t)) ξ * η t := by
  classical
  cases nonempty_fintype H
  have hunion : (layerUnion B j).toFinset =
      Finset.univ.biUnion fun t : ZMod q ↦ (B (j t)).toFinset ×ˢ ({t} : Finset (ZMod q)) := by
    ext ⟨h, t⟩; simp
  rw [charSum_eq_sum_toFinset, hunion, Finset.sum_biUnion (pairwiseDisjoint_layerFinset _)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_product]
  simp_rw [Finset.sum_singleton, prodAddCharEquiv_apply, ← Finset.sum_mul,
    ← charSum_eq_sum_toFinset]

lemma charSum_layerUnion_zero_right {H : Type*} [AddCommGroup H] [Finite H] {q r : ℕ} [NeZero q]
    (B : Fin r → Set H) (j : ZMod q → Fin r) (ξ : AddChar H ℂ) :
    charSum (layerUnion B j) (prodAddCharEquiv (ξ, 0)) = ∑ t : ZMod q, charSum (B (j t)) ξ := by
  simp [charSum_layerUnion]

/-- If $E + B_i = H$ is a direct sum for every $i$, then $(E \times \{0\}) + \mathcal{A} =
H \times \mathbb{Z}_q$ is a direct sum for $\mathcal{A} = \mathrm{layerUnion}\,B\,\jmath$. -/
theorem isDirectSum_prod_zero_layerUnion {H : Type*} [AddCommGroup H] {q r : ℕ}
    {B : Fin r → Set H} {j : ZMod q → Fin r} {E : Set H} (hEB : ∀ i, IsDirectSum E (B i)) :
    IsDirectSum (E ×ˢ {(0 : ZMod q)}) (layerUnion B j) := by
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun ⟨h, t⟩ ↦ ?_, fun p₁ hp₁ p₂ hp₂ q₁ hq₁ q₂ hq₂ heq ↦ ?_⟩
  · obtain ⟨e, he, b, hb, heb⟩ := (hEB (j t)).exists h
    exact Set.mem_add.mpr ⟨(e, 0), ⟨he, rfl⟩, (b, t), by simp [hb], Prod.ext heb (zero_add t)⟩
  · rcases p₁ with ⟨e₁, s₁⟩; rcases p₂ with ⟨e₂, s₂⟩
    rcases q₁ with ⟨b₁, t₁⟩; rcases q₂ with ⟨b₂, t₂⟩
    obtain ⟨he₁, rfl : s₁ = 0⟩ := hp₁; obtain ⟨he₂, rfl : s₂ = 0⟩ := hp₂
    have ht : t₁ = t₂ := by simpa using congrArg Prod.snd heq
    subst ht
    obtain ⟨rfl, rfl⟩ := (hEB (j t₁)).eq_of_add_eq he₁ he₂
      (mem_layerUnion_iff.mp hq₁) (mem_layerUnion_iff.mp hq₂) (congrArg Prod.fst heq)
    exact ⟨rfl, rfl⟩

/-- Layer-amplification obstruction to spectrality when $(\xi, 0) \in \mathcal{Z}_{\mathcal{A}}$
forces $\xi \in \mathcal{Z}_{B_i}$ for all $i$ and the $B_i$ share no common $m$-point spectrum. -/
theorem not_isSpectralFinite_layerUnion {H : Type*} [AddCommGroup H] [Finite H]
    {q r m : ℕ} (hq : 2 ≤ q) {B : Fin r → Set H} (hB_card : ∀ i, (B i).ncard = m)
    {j : ZMod q → Fin r}
    (hzero : ∀ ξ : AddChar H ℂ,
      charSum (layerUnion B j) (prodAddCharEquiv (ξ, 0)) = 0 → ∀ i, charSum (B i) ξ = 0)
    (hno_spec : ¬ ∃ Λ : Set (AddChar H ℂ), Λ.ncard = m ∧ ∀ i, IsDualSpectrum (B i) Λ) :
    ¬ IsSpectralFinite (layerUnion B j) := by
  classical
  cases nonempty_fintype H
  have : NeZero q := ⟨by omega⟩
  rintro ⟨Λ, hΛ⟩
  obtain ⟨hΛ_card, hΛ_sub⟩ := isDualSpectrum_iff_ncard_and_sub_subset_zeroSet.mp hΛ
  rw [ncard_layerUnion hB_card j] at hΛ_card
  let Λ' : Finset (AddChar H ℂ × AddChar (ZMod q) ℂ) := (prodAddCharEquiv.symm '' Λ).toFinset
  have hΛ'_card : Λ'.card = q * m := by
    dsimp only [Λ']
    rw [← Set.ncard_eq_toFinset_card',
      Set.ncard_image_of_injective Λ prodAddCharEquiv.symm.injective, hΛ_card]
  let fib : AddChar (ZMod q) ℂ → Finset (AddChar H ℂ) :=
    fun η ↦ Finset.univ.filter fun ξ ↦ (ξ, η) ∈ Λ'
  have hfib_sum : (∑ η : AddChar (ZMod q) ℂ, (fib η).card) = q * m := by
    have hbij : Λ' = Finset.univ.biUnion fun η ↦ fib η ×ˢ ({η} : Finset (AddChar (ZMod q) ℂ)) := by
      ext ⟨ξ, η⟩; simp [fib]
    rw [← hΛ'_card, hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, mul_one]
    · intro η₁ _ η₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
      rintro ⟨_, η⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_singleton] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  have hex_η : ∃ η : AddChar (ZMod q) ℂ, m ≤ (fib η).card := by
    by_contra! hlt
    have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun η _ ↦ hlt η
    simp only [Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card q, smul_eq_mul]
      at hsum_lt
    omega
  obtain ⟨η₀, hη₀⟩ := hex_η
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hη₀
  apply hno_spec
  refine ⟨(S : Set (AddChar H ℂ)), by rw [Set.ncard_coe_finset, hS_card], fun i ↦ ?_⟩
  rw [isDualSpectrum_iff_ncard_and_sub_subset_zeroSet, Set.ncard_coe_finset, hS_card, hB_card i]
  refine ⟨rfl, fun δ ⟨hmem, hne0⟩ ↦ ?_⟩
  obtain ⟨ξ₂, hξ₂, ξ₁, hξ₁, rfl⟩ := Set.mem_sub.mp hmem
  have hmem_fn : ∀ ξ ∈ S, prodAddCharEquiv (ξ, η₀) ∈ Λ := fun ξ hξ ↦ by
    have h := hS_sub hξ
    simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Λ', Set.mem_toFinset] at h
    obtain ⟨χ, hχ, heq⟩ := h; simpa [← heq] using hχ
  have hsub_eq : prodAddCharEquiv (ξ₂, η₀) - prodAddCharEquiv (ξ₁, η₀) =
      prodAddCharEquiv (ξ₂ - ξ₁, 0) := by rw [← map_sub]; simp
  have hzA : prodAddCharEquiv (ξ₂ - ξ₁, 0) ∈ zeroSet (layerUnion B j) :=
    hΛ_sub ⟨hsub_eq ▸ Set.sub_mem_sub (hmem_fn ξ₂ hξ₂) (hmem_fn ξ₁ hξ₁), fun h0 ↦
      hne0 (Set.mem_singleton_iff.mpr
        (congrArg Prod.fst ((map_eq_zero_iff prodAddCharEquiv prodAddCharEquiv.injective).mp h0)))⟩
  exact mem_zeroSet_iff.mpr (hzero (ξ₂ - ξ₁) (mem_zeroSet_iff.mp hzA) i)

/-- If an $m$-element character set $E \subseteq \widehat{H}$ is a spectrum of every $m$-element
layer $V_i \subseteq H$, then $E \times \widehat{\mathbb{Z}_q}$ is a spectrum of `layerUnion V j`
($q \ge 2$). -/
theorem isDualSpectrum_layerUnion_prod_univ {H : Type*} [AddCommGroup H] [Finite H]
    {q r m : ℕ} (hq : 2 ≤ q) {V : Fin r → Set H} (hV_card : ∀ i, (V i).ncard = m)
    {j : ZMod q → Fin r} {E : Set (AddChar H ℂ)} (hE_card : E.ncard = m)
    (hEV : ∀ i, IsDualSpectrum (V i) E) :
    IsDualSpectrum (layerUnion V j)
      (prodAddCharEquiv '' (E ×ˢ (Set.univ : Set (AddChar (ZMod q) ℂ)))) := by
  have : NeZero q := ⟨by omega⟩
  rw [isDualSpectrum_iff_ncard_and_sub_subset_zeroSet,
    Set.ncard_image_of_injective _ prodAddCharEquiv.injective, Set.ncard_prod, hE_card,
    Set.ncard_univ, Nat.card_eq_fintype_card, AddChar.card_eq, ZMod.card q,
    ncard_layerUnion hV_card j, mul_comm]
  refine ⟨rfl, fun χ ⟨hmem, hne0⟩ ↦ ?_⟩
  obtain ⟨_, ⟨⟨e₂, ρ₂⟩, ⟨he₂, _⟩, rfl⟩, _, ⟨⟨e₁, ρ₁⟩, ⟨he₁, _⟩, rfl⟩, rfl⟩ := Set.mem_sub.mp hmem
  rw [mem_zeroSet_iff, ← map_sub]
  change charSum (layerUnion V j) (prodAddCharEquiv (e₂ - e₁, ρ₂ - ρ₁)) = 0
  rw [charSum_layerUnion]
  by_cases he : e₁ = e₂
  · subst he
    have hρ : ρ₂ - ρ₁ ≠ 0 := fun h0 ↦ hne0 (by simp [← map_sub, h0])
    simp only [sub_self, charSum_zero, hV_card, ← Finset.mul_sum, AddChar.sum_eq_ite,
      hρ, ↓reduceIte, mul_zero]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hz := (isDualSpectrum_iff_ncard_and_sub_subset_zeroSet.mp (hEV (j t))).2
      ⟨Set.sub_mem_sub he₂ he₁, sub_ne_zero.mpr (Ne.symm he)⟩
    rw [mem_zeroSet_iff.mp hz, zero_mul]

/-- Layer-amplification obstruction to tiling when $\jmath$ is surjective,
$H \times (\mathbb{Z}_q \setminus \{0\}) \subseteq \mathcal{A} - \mathcal{A}$, and the layers $V_i$
share no common tiling complement in $H$. -/
theorem not_isGroupTile_layerUnion {H : Type*} [AddCommGroup H] {q r : ℕ}
    {V : Fin r → Set H} {j : ZMod q → Fin r} (hj : Function.Surjective j)
    (hslab : (Set.univ : Set H) ×ˢ ((Set.univ : Set (ZMod q)) \ {0}) ⊆
      layerUnion V j - layerUnion V j)
    (hno_tile : ¬ ∃ C : Set H, ∀ i, IsDirectSum (V i) C) :
    ¬ IsGroupTile (layerUnion V j) := by
  rintro ⟨T, hT⟩
  obtain ⟨⟨h₀, t₀⟩, ht₀⟩ := hT.nonempty_right
  let T' : Set (H × ZMod q) := ((0 : H), -t₀) +ᵥ T
  have hT' : IsDirectSum (layerUnion V j) T' := hT.vadd_right ((0 : H), -t₀)
  have h0_mem : (h₀, (0 : ZMod q)) ∈ T' :=
    ⟨(h₀, t₀), ht₀, Prod.ext (zero_add h₀) (neg_add_cancel t₀)⟩
  have hT'_snd : ∀ p ∈ T', p.2 = 0 := by
    rintro ⟨h, t⟩ hp; by_contra ht_ne
    have hmem_inter : (h - h₀, t) ∈ (layerUnion V j - layerUnion V j) ∩ (T' - T') :=
      ⟨hslab ⟨Set.mem_univ _, Set.mem_univ _, ht_ne⟩,
       ⟨(h, t), hp, (h₀, 0), h0_mem, Prod.ext rfl (sub_zero t)⟩⟩
    have h0 := Set.mem_singleton_iff.mp (hT'.inter_sub_eq_singleton_zero ▸ hmem_inter)
    exact ht_ne (congrArg Prod.snd h0)
  apply hno_tile; refine ⟨layerSlice T' 0, fun i ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hj i
  rw [isDirectSum_iff_add_eq_univ_and_unique]
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, fun v₁ hv₁ v₂ hv₂ c₁ hc₁ c₂ hc₂ heq ↦ ?_⟩
  · obtain ⟨⟨v, s₁⟩, hv, ⟨c, s₂⟩, hc, hsum⟩ := hT'.exists (x, t)
    have hs₂ : s₂ = 0 := hT'_snd (c, s₂) hc; subst hs₂
    have hs₁ : s₁ = t := by simpa using congrArg Prod.snd hsum
    subst hs₁; exact Set.mem_add.mpr ⟨v, mem_layerUnion_iff.mp hv, c, hc, congrArg Prod.fst hsum⟩
  · have hu := hT'.eq_of_add_eq (mem_layerUnion_iff.mpr hv₁) (mem_layerUnion_iff.mpr hv₂)
      hc₁ hc₂ (Prod.ext heq rfl : ((v₁, t) : H × ZMod q) + (c₁, 0) = (v₂, t) + (c₂, 0))
    exact ⟨congrArg Prod.fst hu.1, congrArg Prod.fst hu.2⟩
end LayerAmplification

/-! ### 5. Block lifts, $\mathbb{Z}^2$ carriers, and Euclidean $\mathbb{R}^2$ lifts -/

section LatticeAndEuclideanCarriers

/-- Canonical representative of $(a_1, a_2) \in \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$ in
$[0, n_1) \times [0, n_2) \subseteq \mathbb{Z}^2$. -/
def zmodPairRep {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂) : Fin 2 → ℤ := ![(a.1.val : ℤ), (a.2.val : ℤ)]
lemma zmodPairRep_def {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂) :
    zmodPairRep a = ![(a.1.val : ℤ), (a.2.val : ℤ)] := by rfl
@[simp, grind =] lemma zmodPairRep_apply_zero {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂) :
    zmodPairRep a 0 = (a.1.val : ℤ) := by rfl
@[simp, grind =] lemma zmodPairRep_apply_one {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂) :
    zmodPairRep a 1 = (a.2.val : ℤ) := by rfl
@[simp] lemma zmodPairRep_zero (n₁ n₂ : ℕ) :
    zmodPairRep (0 : ZMod n₁ × ZMod n₂) = 0 := by ext i; fin_cases i <;> simp

/-- For nonzero moduli $n_1, n_2$, `zmodPairRep` is injective. -/
theorem zmodPairRep_injective {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] :
    Function.Injective (@zmodPairRep n₁ n₂) := by
  intro a b h
  exact Prod.ext (ZMod.val_injective n₁ (Int.ofNat.inj (congrFun h 0 : (a.1.val : ℤ) = b.1.val)))
    (ZMod.val_injective n₂ (Int.ofNat.inj (congrFun h 1 : (a.2.val : ℤ) = b.2.val)))

lemma zmodPairRep_nonneg {n₁ n₂ : ℕ} (a : ZMod n₁ × ZMod n₂) (i : Fin 2) :
    0 ≤ zmodPairRep a i := by fin_cases i <;> simp
lemma zmodPairRep_apply_zero_lt {n₁ n₂ : ℕ} [NeZero n₁] (a : ZMod n₁ × ZMod n₂) :
    zmodPairRep a 0 < (n₁ : ℤ) := by rw [zmodPairRep_apply_zero]; exact_mod_cast a.1.val_lt
lemma zmodPairRep_apply_one_lt {n₁ n₂ : ℕ} [NeZero n₂] (a : ZMod n₁ × ZMod n₂) :
    zmodPairRep a 1 < (n₂ : ℤ) := by rw [zmodPairRep_apply_one]; exact_mod_cast a.2.val_lt

/-- The rectangular block grid $Q_k = \{(n_1 j_1, n_2 j_2) : 0 \le j_1, j_2 < k\} \subset
\mathbb{Z}^2$. -/
def blockGrid (n₁ n₂ k : ℕ) : Set (Fin 2 → ℤ) :=
  {v | ∃ j₁ < k, ∃ j₂ < k, v = ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)]}
lemma blockGrid_def (n₁ n₂ k : ℕ) :
    blockGrid n₁ n₂ k = {v | ∃ j₁ < k, ∃ j₂ < k, v = ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)]} := by rfl
@[simp, grind =] lemma mem_blockGrid_iff {n₁ n₂ k : ℕ} {v : Fin 2 → ℤ} :
    v ∈ blockGrid n₁ n₂ k ↔ ∃ j₁ < k, ∃ j₂ < k, v = ![(n₁ * j₁ : ℤ), (n₂ * j₂ : ℤ)] := by rfl

lemma finite_blockGrid (n₁ n₂ k : ℕ) : (blockGrid n₁ n₂ k).Finite := by
  refine ((Finset.range k ×ˢ Finset.range k).finite_toSet.image
    (fun p : ℕ × ℕ ↦ ![(n₁ * p.1 : ℤ), (n₂ * p.2 : ℤ)])).subset ?_
  rintro v ⟨j₁, hj₁, j₂, hj₂, rfl⟩
  exact ⟨(j₁, j₂), Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hj₁, Finset.mem_range.mpr hj₂⟩), rfl⟩

lemma nonempty_blockGrid (n₁ n₂ : ℕ) {k : ℕ} (hk : 1 ≤ k) : (blockGrid n₁ n₂ k).Nonempty :=
  ⟨0, 0, by omega, 0, by omega, by ext i; fin_cases i <;> simp⟩

/-- The $k \times k$ block lift $A[k] = A + Q_k \subset \mathbb{Z}^2$ of
$A \subseteq \mathbb{Z}_{n_1} \times \mathbb{Z}_{n_2}$. -/
def blockLift {n₁ n₂ : ℕ} (A : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) : Set (Fin 2 → ℤ) :=
  (zmodPairRep '' A) + blockGrid n₁ n₂ k
lemma blockLift_def {n₁ n₂ : ℕ} (A : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) :
    blockLift A k = (zmodPairRep '' A) + blockGrid n₁ n₂ k := by rfl

/-- For nonzero moduli $n_1, n_2$, every block lift `blockLift A k` is finite. -/
theorem finite_blockLift {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) : (blockLift A k).Finite :=
  (A.toFinite.image zmodPairRep).add (finite_blockGrid n₁ n₂ k)

/-- If $A$ is nonempty and $k \ge 1$, then `blockLift A k` is nonempty. -/
theorem nonempty_blockLift {n₁ n₂ : ℕ} {A : Set (ZMod n₁ × ZMod n₂)} (hA : A.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) : (blockLift A k).Nonempty :=
  (hA.image zmodPairRep).add (nonempty_blockGrid n₁ n₂ hk)

private lemma add_mul_inj_of_lt {n a a' j j' : ℕ} (ha : a < n) (ha' : a' < n)
    (h : a + n * j = a' + n * j') : a = a' ∧ j = j' := by
  have hn : 0 < n := Nat.zero_le a |>.trans_lt ha
  have hm := congrArg (· % n) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hm
  have hd := congrArg (· / n) h
  rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt ha', zero_add, zero_add] at hd
  exact ⟨hm, hd⟩

/-- For nonzero moduli $n_1, n_2$, `blockLift A k` has cardinality $|A|\,k^2$. -/
theorem ncard_blockLift {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (A : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) : (blockLift A k).ncard = A.ncard * k ^ 2 := by
  let S : Set ((ZMod n₁ × ZMod n₂) × (ℕ × ℕ)) :=
    A ×ˢ ((Finset.range k ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  let φ : (ZMod n₁ × ZMod n₂) × (ℕ × ℕ) → (Fin 2 → ℤ) :=
    fun p ↦ zmodPairRep p.1 + ![(n₁ * p.2.1 : ℤ), (n₂ * p.2.2 : ℤ)]
  have himg : blockLift A k = φ '' S := by
    ext v
    simp only [blockLift_def, Set.mem_add, Set.mem_image, mem_blockGrid_iff, S, Set.mem_prod,
      Finset.mem_coe, Finset.mem_product, Finset.mem_range, φ]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, hsum⟩ ↦
        ⟨(a, (j₁, j₂)), ⟨ha, hj₁, hj₂⟩, hsum⟩,
      fun ⟨⟨a, j₁, j₂⟩, ⟨ha, hj₁, hj₂⟩, hsum⟩ ↦
        ⟨zmodPairRep a, ⟨a, ha, rfl⟩, _, ⟨j₁, hj₁, j₂, hj₂, rfl⟩, hsum⟩⟩
  have hinj : Function.Injective φ := by
    rintro ⟨a, j₁, j₂⟩ ⟨a', j₁', j₂'⟩ heq
    have hc0z := congrFun heq 0; have hc1z := congrFun heq 1
    simp only [φ, Pi.add_apply, zmodPairRep_apply_zero, Matrix.cons_val_zero] at hc0z
    simp only [φ, Pi.add_apply, zmodPairRep_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hc1z
    obtain ⟨ha1, rfl⟩ := add_mul_inj_of_lt a.1.val_lt a'.1.val_lt (by exact_mod_cast hc0z)
    obtain ⟨ha2, rfl⟩ := add_mul_inj_of_lt a.2.val_lt a'.2.val_lt (by exact_mod_cast hc1z)
    exact Prod.ext (Prod.ext (ZMod.val_injective n₁ ha1) (ZMod.val_injective n₂ ha2)) rfl
  rw [himg, Set.ncard_image_of_injective S hinj, Set.ncard_prod, Set.ncard_coe_finset,
    Finset.card_product, Finset.card_range, sq]

/-- Translational tiling of the planar integer lattice $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
def TilesZ2 (F : Set (Fin 2 → ℤ)) : Prop := IsGroupTile F
lemma tilesZ2_def (F : Set (Fin 2 → ℤ)) : TilesZ2 F = IsGroupTile F := by rfl
@[simp, grind =] lemma tilesZ2_iff {F : Set (Fin 2 → ℤ)} : TilesZ2 F ↔ IsGroupTile F := by rfl

/-- A finite subset $\Lambda \subseteq \mathbb{T}^2$ is a spectrum of a finite subset
$F \subseteq \mathbb{Z}^2$ if the restricted exponentials `UnitAddTorus.mFourier` are pairwise
orthogonal and form a $\mathbb{C}$-basis of $F \to \mathbb{C}$. -/
def IsZ2Spectrum (F : Set (Fin 2 → ℤ)) (Λ : Set (UnitAddTorus (Fin 2))) : Prop :=
  F.Finite ∧ Λ.Finite ∧
    (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
      ∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ = 0) ∧
    LinearIndependent ℂ (fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) ∧
    Submodule.span ℂ (Set.range fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) = ⊤
lemma isZ2Spectrum_def (F : Set (Fin 2 → ℤ)) (Λ : Set (UnitAddTorus (Fin 2))) :
    IsZ2Spectrum F Λ = (F.Finite ∧ Λ.Finite ∧
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ = 0) ∧
      LinearIndependent ℂ (fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) ∧
      Submodule.span ℂ (Set.range fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) = ⊤) := by
  rfl
@[grind =] lemma isZ2Spectrum_iff {F : Set (Fin 2 → ℤ)} {Λ : Set (UnitAddTorus (Fin 2))} :
    IsZ2Spectrum F Λ ↔ F.Finite ∧ Λ.Finite ∧
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ = 0) ∧
      LinearIndependent ℂ (fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) ∧
      Submodule.span ℂ (Set.range fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1) = ⊤ := by
  rfl

private lemma star_mFourier_mul_mFourier {d : Type*} [Fintype d] (m : d → ℤ)
    (l₁ l₂ : UnitAddTorus d) :
    star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ =
      UnitAddTorus.mFourier m (l₂ - l₁) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Complex.star_def, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.sub_apply, fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, Circle.coe_mul, ← Circle.coe_inv_eq_conj, ← AddCircle.toCircle_neg,
    mul_comm]

private lemma star_mFourier_mul_self {d : Type*} [Fintype d] (m : d → ℤ) (l : UnitAddTorus d) :
    star (UnitAddTorus.mFourier m l) * UnitAddTorus.mFourier m l = 1 := by
  rw [star_mFourier_mul_mFourier, sub_self]; simp [UnitAddTorus.mFourier]

/-- Characterization of `IsZ2Spectrum F Λ` via finiteness, $|\Lambda| = |F|$, and vanishing of the
Fourier sum over $F$ at $\lambda_2 - \lambda_1$ for all distinct $\lambda_1, \lambda_2 \in
\Lambda$. -/
theorem isZ2Spectrum_iff_ncard_and_finsum_eq_zero
    {F : Set (Fin 2 → ℤ)} {Λ : Set (UnitAddTorus (Fin 2))} :
    IsZ2Spectrum F Λ ↔ F.Finite ∧ Λ.Finite ∧ Λ.ncard = F.ncard ∧
      ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → ∑ᶠ m ∈ F, UnitAddTorus.mFourier m (l₂ - l₁) = 0 := by
  rw [isZ2Spectrum_iff]; refine and_congr_right fun hF ↦ and_congr_right fun hΛ ↦ ?_
  classical
  let _ : Fintype F := hF.fintype; let _ : Fintype Λ := hΛ.fintype
  have hcardF : Fintype.card F = F.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcardΛ : Fintype.card Λ = Λ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_eq : ∀ l₁ l₂ : UnitAddTorus (Fin 2),
      (∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂) =
        ∑ m : F, star (UnitAddTorus.mFourier m.1 l₁) * UnitAddTorus.mFourier m.1 l₂ :=
    fun l₁ l₂ ↦ finsum_mem_eq_sum_coe hF
      (fun m ↦ star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂)
  have hbasis := orthogonal_basis_fun_iff (α := F) (β := Λ)
    (M := fun (l : Λ) (m : F) ↦ UnitAddTorus.mFourier m.1 l.1)
    (fun b m ↦ star_mFourier_mul_self m.1 b.1)
  have horth_iff :
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ = 0) ↔
      (∀ b₁ b₂ : Λ, b₁ ≠ b₂ →
        ∑ m : F, star (UnitAddTorus.mFourier m.1 b₁.1) * UnitAddTorus.mFourier m.1 b₂.1 = 0) :=
    ⟨fun h b₁ b₂ hne ↦ hsum_eq b₁.1 b₂.1 ▸ h b₁.1 b₁.2 b₂.1 b₂.2 (Subtype.coe_ne_coe.mpr hne),
     fun h l₁ h₁ l₂ h₂ hne ↦
       (hsum_eq l₁ l₂).trans (h ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ (Subtype.coe_ne_coe.mp hne))⟩
  have horth_diff :
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
        ∑ᶠ m ∈ F, star (UnitAddTorus.mFourier m l₁) * UnitAddTorus.mFourier m l₂ = 0) ↔
      (∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → ∑ᶠ m ∈ F, UnitAddTorus.mFourier m (l₂ - l₁) = 0) := by
    simp_rw [star_mFourier_mul_mFourier]
  exact (and_congr_left' horth_iff).trans
    (hbasis.trans (and_congr (by rw [hcardΛ, hcardF]) (horth_iff.symm.trans horth_diff)))

/-- A subset $F \subseteq \mathbb{Z}^2$ is spectral in $\mathbb{Z}^2$ if it is finite and admits a
spectrum $\Lambda \subseteq \mathbb{T}^2$. -/
def IsSpectralZ2 (F : Set (Fin 2 → ℤ)) : Prop :=
  ∃ Λ : Set (UnitAddTorus (Fin 2)), IsZ2Spectrum F Λ
lemma isSpectralZ2_def (F : Set (Fin 2 → ℤ)) :
    IsSpectralZ2 F = ∃ Λ : Set (UnitAddTorus (Fin 2)), IsZ2Spectrum F Λ := by rfl
@[simp, grind =] lemma isSpectralZ2_iff {F : Set (Fin 2 → ℤ)} :
    IsSpectralZ2 F ↔ ∃ Λ : Set (UnitAddTorus (Fin 2)), IsZ2Spectrum F Λ := by rfl

/-- Explicit torus spectrum lift $\Lambda[k] = \bigl\{\bigl((\lambda_1 + s_1/k)/n_1,\,
(\lambda_2 + s_2/k)/n_2\bigr) : \lambda \in \Lambda,\ 0 \le s_1, s_2 < k\bigr\} \subset
\mathbb{T}^2$. -/
noncomputable def spectrumLift {n₁ n₂ : ℕ} (Λ : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) :
    Set (UnitAddTorus (Fin 2)) :=
  {u | ∃ l ∈ Λ, ∃ s₁ < k, ∃ s₂ < k,
    u = ![(((l.1.val : ℝ) + (s₁ : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
          (((l.2.val : ℝ) + (s₂ : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))]}
lemma spectrumLift_def {n₁ n₂ : ℕ} (Λ : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) :
    spectrumLift Λ k = {u | ∃ l ∈ Λ, ∃ s₁ < k, ∃ s₂ < k,
      u = ![(((l.1.val : ℝ) + (s₁ : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
            (((l.2.val : ℝ) + (s₂ : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))]} := by rfl
@[simp, grind =] lemma mem_spectrumLift_iff {n₁ n₂ : ℕ} {Λ : Set (ZMod n₁ × ZMod n₂)} {k : ℕ}
    {u : UnitAddTorus (Fin 2)} : u ∈ spectrumLift Λ k ↔ ∃ l ∈ Λ, ∃ s₁ < k, ∃ s₂ < k,
      u = ![(((l.1.val : ℝ) + (s₁ : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
            (((l.2.val : ℝ) + (s₂ : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))] := by rfl

/-- For nonzero moduli $n_1, n_2$, `spectrumLift Λ k` is finite. -/
theorem finite_spectrumLift {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (Λ : Set (ZMod n₁ × ZMod n₂)) (k : ℕ) : (spectrumLift Λ k).Finite := by
  let S : Set ((ZMod n₁ × ZMod n₂) × (ℕ × ℕ)) :=
    Λ ×ˢ ((Finset.range k ×ˢ Finset.range k : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
  refine ((Λ.toFinite.prod (Finset.finite_toSet _)).image (s := S) fun p ↦
    ![(((p.1.1.val : ℝ) + (p.2.1 : ℝ) / (k : ℝ)) / (n₁ : ℝ) : AddCircle (1 : ℝ)),
      (((p.1.2.val : ℝ) + (p.2.2 : ℝ) / (k : ℝ)) / (n₂ : ℝ) : AddCircle (1 : ℝ))]).subset ?_
  rintro u ⟨l, hl, s₁, hs₁, s₂, hs₂, rfl⟩
  exact ⟨(l, (s₁, s₂)), ⟨hl, Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hs₁, Finset.mem_range.mpr hs₂⟩)⟩, rfl⟩

/-- The $\mathbb{Z}^2$-periodic preimage $\Lambda + \mathbb{Z}^2 \subseteq \mathbb{R}^2$ of
$\Lambda \subseteq \mathbb{T}^2$. -/
def torusPreimage (Λ : Set (UnitAddTorus (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | (fun i : Fin 2 ↦ (ξ i : AddCircle (1 : ℝ))) ∈ Λ}
lemma torusPreimage_def (Λ : Set (UnitAddTorus (Fin 2))) :
    torusPreimage Λ = {ξ | (fun i : Fin 2 ↦ (ξ i : AddCircle (1 : ℝ))) ∈ Λ} := by rfl
@[simp, grind =] lemma mem_torusPreimage_iff {Λ : Set (UnitAddTorus (Fin 2))}
    {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ torusPreimage Λ ↔ (fun i : Fin 2 ↦ (ξ i : AddCircle (1 : ℝ))) ∈ Λ := by rfl
lemma add_zLatticeVec_mem_torusPreimage_iff (Λ : Set (UnitAddTorus (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    ξ + zLatticeVec m ∈ torusPreimage Λ ↔ ξ ∈ torusPreimage Λ := by
  have hproj : (fun i : Fin 2 ↦ ((ξ + zLatticeVec m) i : AddCircle (1 : ℝ))) =
      fun i : Fin 2 ↦ (ξ i : AddCircle (1 : ℝ)) := by
    ext i; simp only [PiLp.add_apply, zLatticeVec_apply]
    have hm0 : (((m i : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [show ((m i : ℤ) : ℝ) = (m i) • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero]
    rw [QuotientAddGroup.mk_add, hm0, add_zero]
  rw [mem_torusPreimage_iff, mem_torusPreimage_iff, hproj]

/-- The planar unit-square lift $F + [0, 1)^2 \subseteq \mathbb{R}^2$ of $F \subseteq
\mathbb{Z}^2$. -/
def cubeLift (F : Set (Fin 2 → ℤ)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (zLatticeVec '' F) + unitCubeIco 2
lemma cubeLift_def (F : Set (Fin 2 → ℤ)) : cubeLift F = (zLatticeVec '' F) + unitCubeIco 2 := by rfl

/-- `cubeLift F` decomposes as $\bigcup_{f \in F} (f + [0, 1)^2)$. -/
theorem cubeLift_eq_biUnion (F : Set (Fin 2 → ℤ)) :
    cubeLift F = ⋃ f ∈ F, zLatticeVec f +ᵥ unitCubeIco 2 := by
  ext x; simp only [cubeLift_def, Set.mem_add, Set.mem_image, Set.mem_iUnion, exists_prop,
    Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨f, hf, rfl⟩, u, hu, hsum⟩ ↦ ⟨f, hf, u, hu, hsum⟩,
    fun ⟨f, hf, u, hu, hsum⟩ ↦ ⟨zLatticeVec f, ⟨f, hf, rfl⟩, u, hu, hsum⟩⟩

/-- Distinct integer translates of $[0, 1)^2$ are disjoint. -/
theorem pairwise_disjoint_vadd_unitCubeIco (f₁ f₂ : Fin 2 → ℤ) (hne : f₁ ≠ f₂) :
    Disjoint (zLatticeVec f₁ +ᵥ unitCubeIco 2) (zLatticeVec f₂ +ᵥ unitCubeIco 2) := by
  rw [Set.disjoint_left]; rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩; apply hne; ext i
  have hi : (f₂ i : ℝ) + u₂ i = (f₁ i : ℝ) + u₁ i := by
    simpa [vadd_eq_add] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
  have hfl₁ : ⌊(f₁ i : ℝ) + u₁ i⌋ = f₁ i :=
    Int.floor_eq_iff.mpr ⟨by linarith [(hu₁ i).1], by linarith [(hu₁ i).2]⟩
  have hfl₂ : ⌊(f₂ i : ℝ) + u₂ i⌋ = f₂ i :=
    Int.floor_eq_iff.mpr ⟨by linarith [(hu₂ i).1], by linarith [(hu₂ i).2]⟩
  rw [← hfl₁, ← hi, hfl₂]

/-- Every lattice unit-square lift `cubeLift F` is Borel measurable. -/
theorem measurableSet_cubeLift (F : Set (Fin 2 → ℤ)) : MeasurableSet (cubeLift F) := by
  rw [cubeLift_eq_biUnion]
  exact MeasurableSet.biUnion (Set.to_countable F) fun f _ ↦
    (measurableSet_unitCubeIco 2).const_vadd (zLatticeVec f)

/-- For any finite lattice set $F \subset \mathbb{Z}^2$, `cubeLift F` is bounded in
$\mathbb{R}^2$. -/
theorem isBounded_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite) :
    Bornology.IsBounded (cubeLift F) :=
  (hF.image zLatticeVec).isBounded.add
    ((isCompact_unitCubeIcc 2).isBounded.subset (unitCubeIco_subset_unitCubeIcc 2))

/-- For any finite lattice set $F \subset \mathbb{Z}^2$, $\mathrm{vol}(\mathrm{cubeLift}\,F) =
|F|$. -/
theorem volume_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite) : volume (cubeLift F) = F.ncard := by
  classical
  have hrew : cubeLift F = ⋃ f ∈ hF.toFinset, zLatticeVec f +ᵥ unitCubeIco 2 := by
    rw [cubeLift_eq_biUnion]; ext x; simp only [Set.mem_iUnion]
    exact exists_congr fun f ↦
      ⟨fun ⟨hf, hx⟩ ↦ ⟨hF.mem_toFinset.mpr hf, hx⟩, fun ⟨hf, hx⟩ ↦ ⟨hF.mem_toFinset.mp hf, hx⟩⟩
  rw [hrew, measure_biUnion_finset
    (fun f₁ _ f₂ _ hne ↦ pairwise_disjoint_vadd_unitCubeIco f₁ f₂ hne)
    (fun f _ ↦ (measurableSet_unitCubeIco 2).const_vadd (zLatticeVec f))]
  simp_rw [measure_vadd, volume_unitCubeIco, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card F hF]

lemma volume_cubeLift_pos {F : Set (Fin 2 → ℤ)} (hF : F.Finite) (hne : F.Nonempty) :
    0 < volume (cubeLift F) := by rw [volume_cubeLift hF]; exact_mod_cast (Set.ncard_pos hF).mpr hne
lemma volume_cubeLift_lt_top {F : Set (Fin 2 → ℤ)} (hF : F.Finite) :
    volume (cubeLift F) < ⊤ := by rw [volume_cubeLift hF]; exact ENNReal.natCast_lt_top F.ncard

private lemma indicator_one_summable_tsum_eq_one_iff {d : ℕ}
    (Ω T : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (Summable (fun s : T ↦ (Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (x - s.1)) ∧
      (∑' s : T, (Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (x - s.1)) = 1) ↔
    ∃! t, t ∈ T ∧ x ∈ t +ᵥ Ω := by
  classical
  let g : T → ℝ := fun s ↦ (Ω.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) (x - s.1)
  have hg_val : ∀ s : T, g s = if x ∈ s.1 +ᵥ Ω then 1 else 0 := fun s ↦ by
    dsimp only [g]; rw [Set.indicator_apply, Pi.one_apply]
    simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add]
  have hg_nn : ∀ s : T, 0 ≤ g s := fun s ↦ by rw [hg_val]; split_ifs <;> norm_num
  constructor
  · rintro ⟨hsum, htsum⟩
    change ∑' s : T, g s = 1 at htsum
    have hex : ∃ s : T, x ∈ s.1 +ᵥ Ω := by
      by_contra! hno
      have hg0 : ∀ s : T, g s = 0 := fun s ↦ by simp [hg_val s, hno s]
      simp_rw [hg0, tsum_zero] at htsum
      exact zero_ne_one htsum
    obtain ⟨s₀, hs₀⟩ := hex
    refine ⟨s₀.1, ⟨s₀.2, hs₀⟩, fun t ⟨ht, hxt⟩ ↦ ?_⟩
    by_contra hne
    have hs_ne : (⟨t, ht⟩ : T) ≠ s₀ := fun heq ↦ hne (congrArg Subtype.val heq)
    have hle := hsum.sum_le_tsum ({⟨t, ht⟩, s₀} : Finset T) (fun s _ ↦ hg_nn s)
    change ∑ s ∈ ({⟨t, ht⟩, s₀} : Finset T), g s ≤ ∑' s : T, g s at hle
    rw [Finset.sum_pair hs_ne, hg_val, hg_val, htsum] at hle
    simp only [hxt, hs₀, ↓reduceIte] at hle; linarith
  · rintro ⟨t₀, ⟨ht₀, hxt₀⟩, huniq⟩
    let s₀ : T := ⟨t₀, ht₀⟩
    have hsingle : ∀ s : T, s ≠ s₀ → g s = 0 := fun s hs ↦ by
      have hnot : x ∉ s.1 +ᵥ Ω := fun hxs ↦ hs (Subtype.ext (huniq s.1 ⟨s.2, hxs⟩))
      simp [hg_val s, hnot]
    have hs₀_val : g s₀ = 1 := by rw [hg_val s₀]; simp only [s₀, hxt₀, ↓reduceIte]
    have hhas : HasSum g 1 := hs₀_val ▸ hasSum_single s₀ hsingle
    exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Equivalence between `MeasureTheory.IsTranslationalTile Ω` and the indicator-sum tiling identity
$\sum_{t \in T} \mathbf{1}_\Omega(x - t) = 1$ a.e. for a countable translation set $T$. -/
theorem isTranslationalTile_iff_tilesAtLevelAE_indicator {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmeas : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤) :
    IsTranslationalTile Ω ↔
      ∃ T : Set (EuclideanSpace ℝ (Fin d)), T.Countable ∧
        TilesAtLevelAE (Ω.indicator 1) T 1 := by
  constructor
  · intro h
    obtain ⟨_, _, _, T, hT, hdisj, hcov⟩ := isTranslationalTile_iff.mp h
    refine ⟨T, hT, ?_⟩
    rw [tilesAtLevelAE_iff]; simp_rw [indicator_one_summable_tsum_eq_one_iff]; rw [ae_iff]
    let Over := ⋃ t₁ ∈ T, ⋃ t₂ ∈ T, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff hT).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff hT).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : x ∈ ⋃ t ∈ T, t +ᵥ Ω
    · right; obtain ⟨t₁, ht₁, hxt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot; apply hx; refine ⟨t₁, ⟨ht₁, hxt₁⟩, fun t₂ ⟨ht₂, hxt₂⟩ ↦ ?_⟩
      by_contra hne; exact hnot (Set.mem_iUnion₂.mpr ⟨t₂, ht₂, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne, hxt₂, hxt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ x, hmem⟩
  · rintro ⟨T, _, htiles⟩
    rw [isTranslationalTile_iff_exists_ae_unique]; refine ⟨hmeas, hpos, hfin, T, ?_⟩
    rw [tilesAtLevelAE_iff] at htiles; filter_upwards [htiles] with x hx
    exact (indicator_one_summable_tsum_eq_one_iff Ω T x).mp hx
end LatticeAndEuclideanCarriers

/-! ### 6. Shared seed graph $E \subset \mathbb{Z}_{12}^2$ and Chinese remainder isomorphisms -/

section SeedAndCRT

/-- The profile $f : \mathbb{Z}_{12} \to \mathbb{Z}_{12}$ with values
$(f(0), \dots, f(11)) = (0, 5, 0, 7, 9, 2, 10, 4, 7, 8, 10, 10)$. -/
@[expose] def seedProfile (y : ZMod 12) : ZMod 12 :=
  match y.val with
  | 0 => 0 | 1 => 5 | 2 => 0 | 3 => 7 | 4 => 9 | 5 => 2
  | 6 => 10 | 7 => 4 | 8 => 7 | 9 => 8 | 10 => 10 | _ => 10
@[simp] lemma seedProfile_zero : seedProfile 0 = 0 := rfl
@[simp] lemma seedProfile_one : seedProfile 1 = 5 := rfl
@[simp] lemma seedProfile_two : seedProfile 2 = 0 := rfl
@[simp] lemma seedProfile_three : seedProfile 3 = 7 := rfl
@[simp] lemma seedProfile_four : seedProfile 4 = 9 := rfl
@[simp] lemma seedProfile_five : seedProfile 5 = 2 := rfl
@[simp] lemma seedProfile_six : seedProfile 6 = 10 := rfl
@[simp] lemma seedProfile_seven : seedProfile 7 = 4 := rfl
@[simp] lemma seedProfile_eight : seedProfile 8 = 7 := rfl
@[simp] lemma seedProfile_nine : seedProfile 9 = 8 := rfl
@[simp] lemma seedProfile_ten : seedProfile 10 = 10 := rfl
@[simp] lemma seedProfile_eleven : seedProfile 11 = 10 := rfl

/-- The $12$-point seed graph $E = \{(f(y), y) : y \in \mathbb{Z}_{12}\} \subset
\mathbb{Z}_{12}^2$. -/
def seedGraph : Set (ZMod 12 × ZMod 12) := {p | p.1 = seedProfile p.2}
lemma seedGraph_def : seedGraph = {p : ZMod 12 × ZMod 12 | p.1 = seedProfile p.2} := by rfl
@[simp, grind =] lemma mem_seedGraph_iff {p : ZMod 12 × ZMod 12} :
    p ∈ seedGraph ↔ p.1 = seedProfile p.2 := by rfl
lemma seedGraph_eq_range : seedGraph = Set.range (fun y : ZMod 12 ↦ (seedProfile y, y)) := by
  ext ⟨x, y⟩; simp [eq_comm]

/-- The seed graph $E \subset \mathbb{Z}_{12}^2$ has cardinality $12$. -/
@[simp] theorem ncard_seedGraph : seedGraph.ncard = 12 := by
  rw [seedGraph_eq_range, ← Set.image_univ,
    Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
    Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card 12]

/-- The diagonal map $y \mapsto f(y) + y$ on $\mathbb{Z}_{12}$ is bijective. -/
theorem bijective_seedProfile_add_id :
    Function.Bijective (fun y : ZMod 12 ↦ seedProfile y + y) := by decide

private def liftFirstCRT {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : C →+ A × B) (f : A × B → C) (hL : LeftInverse g f) (hR : RightInverse g f)
    {D : Type*} [AddCommGroup D] : ((A × D) × B) ≃+ (C × D) where
  toFun p := (f (p.1.1, p.2), p.1.2)
  invFun q := (((g q.1).1, q.2), (g q.1).2)
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, t⟩
    change (((g (f (x, t))).1, y), (g (f (x, t))).2) = ((x, y), t); rw [hL]
  right_inv q := by rcases q with ⟨X, Y⟩; exact Prod.ext (hR X) rfl
  map_add' p₁ p₂ := Prod.ext (hR.injective (by
    change g (f ((p₁.1.1, p₁.2) + (p₂.1.1, p₂.2))) = g (f (p₁.1.1, p₁.2) + f (p₂.1.1, p₂.2))
    rw [map_add, hL, hL, hL])) rfl

private def crtPhysical1DHom : ZMod 60 →+ ZMod 12 × ZMod 5 :=
  (ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12)).toAddMonoidHom.prod
    (ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5)).toAddMonoidHom

/-- Physical Chinese remainder isomorphism $\Phi : (\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times
\mathbb{Z}_5 \simeq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$, $((x, y), t) \mapsto
(25x + 36t \bmod 60,\ y)$. -/
def crtPhysicalEquiv : ((ZMod 12 × ZMod 12) × ZMod 5) ≃+ (ZMod 60 × ZMod 12) :=
  liftFirstCRT crtPhysical1DHom (fun p ↦ (25 * p.1.val + 36 * p.2.val : ZMod 60))
    (by decide) (by decide)
@[simp] lemma crtPhysicalEquiv_apply (x y : ZMod 12) (t : ZMod 5) :
    crtPhysicalEquiv ((x, y), t) = ((25 * x.val + 36 * t.val : ZMod 60), y) := by rfl
@[simp] lemma crtPhysicalEquiv_fst (p : (ZMod 12 × ZMod 12) × ZMod 5) :
    (crtPhysicalEquiv p).1 = (25 * p.1.1.val + 36 * p.2.val : ZMod 60) := by rfl
@[simp] lemma crtPhysicalEquiv_snd (p : (ZMod 12 × ZMod 12) × ZMod 5) :
    (crtPhysicalEquiv p).2 = p.1.2 := by rfl

private def crtDual1DHom : ZMod 60 →+ ZMod 12 × ZMod 5 where
  toFun U := (5 * ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) U,
              3 * ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) U)
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp [mul_add]

/-- Dual Chinese remainder isomorphism $\Psi : (\mathbb{Z}_{12} \times \mathbb{Z}_{12}) \times
\mathbb{Z}_5 \simeq \mathbb{Z}_{60} \times \mathbb{Z}_{12}$, $((u, v), r) \mapsto
(5u + 12r \bmod 60,\ v)$. -/
def crtDualEquiv : ((ZMod 12 × ZMod 12) × ZMod 5) ≃+ (ZMod 60 × ZMod 12) :=
  liftFirstCRT crtDual1DHom (fun p ↦ (5 * p.1.val + 12 * p.2.val : ZMod 60))
    (by decide) (by decide)
@[simp] lemma crtDualEquiv_apply (u v : ZMod 12) (r : ZMod 5) :
    crtDualEquiv ((u, v), r) = ((5 * u.val + 12 * r.val : ZMod 60), v) := by rfl
@[simp] lemma crtDualEquiv_fst (q : (ZMod 12 × ZMod 12) × ZMod 5) :
    (crtDualEquiv q).1 = (5 * q.1.1.val + 12 * q.2.val : ZMod 60) := by rfl
@[simp] lemma crtDualEquiv_snd (q : (ZMod 12 × ZMod 12) × ZMod 5) :
    (crtDualEquiv q).2 = q.1.2 := by rfl

private lemma stdAddChar_mul_five_zmod60 (k : ℤ) :
    ZMod.stdAddChar ((5 * k : ℤ) : ZMod 60) = ZMod.stdAddChar (k : ZMod 12) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; push_cast; ring
private lemma stdAddChar_mul_twelve_zmod60 (k : ℤ) :
    ZMod.stdAddChar ((12 * k : ℤ) : ZMod 60) = ZMod.stdAddChar (k : ZMod 5) := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

/-- Character adjointness between `crtDualEquiv` and `crtPhysicalEquiv`:
$\chi_{\Psi(u, v, r)}(\Phi(x, y, t)) = \chi_{(u, v)}(x, y)\,\chi_r(t)$. -/
theorem prodZModDualEquiv_crtDualEquiv_crtPhysicalEquiv (p q : (ZMod 12 × ZMod 12) × ZMod 5) :
    prodZModDualEquiv 60 12 (crtDualEquiv q) (crtPhysicalEquiv p) =
      prodZModDualEquiv 12 12 q.1 p.1 * zmodAddCharEquiv 5 q.2 p.2 := by
  rcases p with ⟨⟨x, y⟩, t⟩; rcases q with ⟨⟨u, v⟩, r⟩
  simp only [crtDualEquiv_apply, crtPhysicalEquiv_apply, prodZModDualEquiv_apply,
    zmodAddCharEquiv_apply]
  have hprod : (5 * (u.val : ZMod 60) + 12 * (r.val : ZMod 60)) *
      (25 * (x.val : ZMod 60) + 36 * (t.val : ZMod 60)) =
      ((5 * ((u.val * x.val : ℕ) : ℤ) : ℤ) : ZMod 60) +
      ((12 * ((r.val * t.val : ℕ) : ℤ) : ℤ) : ZMod 60) := by
    push_cast
    calc (5 * (u.val : ZMod 60) + 12 * (r.val : ZMod 60)) *
          (25 * (x.val : ZMod 60) + 36 * (t.val : ZMod 60))
        = 5 * ((u.val : ZMod 60) * (x.val : ZMod 60)) +
          12 * ((r.val : ZMod 60) * (t.val : ZMod 60)) +
          ((60 : ℕ) : ZMod 60) * (2 * (u.val : ZMod 60) * (x.val : ZMod 60) +
            3 * (u.val : ZMod 60) * (t.val : ZMod 60) +
            5 * (r.val : ZMod 60) * (x.val : ZMod 60) +
            7 * (r.val : ZMod 60) * (t.val : ZMod 60)) := by ring
      _ = 5 * ((u.val : ZMod 60) * (x.val : ZMod 60)) +
          12 * ((r.val : ZMod 60) * (t.val : ZMod 60)) := by
        rw [ZMod.natCast_self 60, zero_mul, add_zero]
  rw [hprod, AddChar.map_add_eq_mul, stdAddChar_mul_five_zmod60, stdAddChar_mul_twelve_zmod60]
  have hux : (((u.val * x.val : ℕ) : ℤ) : ZMod 12) = u * x := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hrt : (((r.val * t.val : ℕ) : ℤ) : ZMod 5) = r * t := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hux, hrt]; ring

/-- Equivalence between `IsSpectrum2D` of Chinese-remainder images $(\Phi(A), \Psi(\Gamma))$ in
$\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ and `IsDualSpectrum` on $\mathbb{Z}_{12}^2 \times
\mathbb{Z}_5$. -/
theorem isSpectrum2D_crtPhysicalEquiv_crtDualEquiv_iff
    (A Γ : Set ((ZMod 12 × ZMod 12) × ZMod 5)) :
    IsSpectrum2D (crtPhysicalEquiv '' A) (crtDualEquiv '' Γ) ↔
      IsDualSpectrum A
        ((((prodZModDualEquiv 12 12).prodCongr (zmodAddCharEquiv 5)).trans
          prodAddCharEquiv) '' Γ) := by
  rw [isSpectrum2D_iff, isDualSpectrum_image_addEquiv_iff crtPhysicalEquiv]
  have himg : dualAddEquiv crtPhysicalEquiv ''
      (prodZModDualEquiv 60 12 '' (crtDualEquiv '' Γ)) =
      (((prodZModDualEquiv 12 12).prodCongr (zmodAddCharEquiv 5)).trans
        prodAddCharEquiv) '' Γ := by
    rw [Set.image_image, Set.image_image]; refine Set.image_congr fun q _ ↦ ?_
    ext p; exact prodZModDualEquiv_crtDualEquiv_crtPhysicalEquiv p q
  rw [himg]

/-- Specialization of `isSpectrum2D_crtPhysicalEquiv_crtDualEquiv_iff` to product spectra
$E_0 \times \mathbb{Z}_5$. -/
theorem isSpectrum2D_crtPhysicalEquiv_prod_univ_iff
    (A : Set ((ZMod 12 × ZMod 12) × ZMod 5)) (E₀ : Set (ZMod 12 × ZMod 12)) :
    IsSpectrum2D (crtPhysicalEquiv '' A)
        (crtDualEquiv '' (E₀ ×ˢ (Set.univ : Set (ZMod 5)))) ↔
      IsDualSpectrum A
        (prodAddCharEquiv ''
          ((prodZModDualEquiv 12 12 '' E₀) ×ˢ (Set.univ : Set (AddChar (ZMod 5) ℂ)))) := by
  rw [isSpectrum2D_crtPhysicalEquiv_crtDualEquiv_iff]
  have himg : (((prodZModDualEquiv 12 12).prodCongr (zmodAddCharEquiv 5)).trans
      prodAddCharEquiv) '' (E₀ ×ˢ (Set.univ : Set (ZMod 5))) =
      prodAddCharEquiv ''
        ((prodZModDualEquiv 12 12 '' E₀) ×ˢ (Set.univ : Set (AddChar (ZMod 5) ℂ))) := by
    rw [AddEquiv.coe_trans, Set.image_comp]
    refine congrArg
      (Set.image (prodAddCharEquiv (H₁ := ZMod 12 × ZMod 12) (H₂ := ZMod 5))) ?_
    ext ⟨χ₁, χ₂⟩
    constructor
    · rintro ⟨⟨e, r⟩, ⟨he, _⟩, h⟩
      exact ⟨⟨e, he, congrArg Prod.fst h⟩, Set.mem_univ _⟩
    · rintro ⟨⟨e, he, rfl⟩, _⟩
      exact ⟨(e, (zmodAddCharEquiv 5).symm χ₂), ⟨he, Set.mem_univ _⟩,
        Prod.ext rfl ((zmodAddCharEquiv 5).apply_symm_apply χ₂)⟩
  rw [himg]

/-- Forward implication transferring a layered spectrum $E_0 \times \widehat{\mathbb{Z}_5}$ of $A$
to $\Psi(E_0 \times \mathbb{Z}_5)$ for $\Phi(A)$ in $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$. -/
theorem isSpectrum2D_crtPhysicalEquiv_of_isDualSpectrum
    {A : Set ((ZMod 12 × ZMod 12) × ZMod 5)} {E₀ : Set (ZMod 12 × ZMod 12)}
    (h : IsDualSpectrum A (prodAddCharEquiv ''
      ((prodZModDualEquiv 12 12 '' E₀) ×ˢ (Set.univ : Set (AddChar (ZMod 5) ℂ))))) :
    IsSpectrum2D (crtPhysicalEquiv '' A) (crtDualEquiv '' (E₀ ×ˢ (Set.univ : Set (ZMod 5)))) :=
  (isSpectrum2D_crtPhysicalEquiv_prod_univ_iff A E₀).mpr h
end SeedAndCRT

end Papers.arxiv_2607_15632
