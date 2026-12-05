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

public import PaperLib.Analysis.Fourier.SpectralMeasure.MomentumExtension
public import Papers.arxiv_2607_15632.Defs

/-!
# Lattice-to-Euclidean Transference for Spectrality and Tiling

Establishes the two-way transference between $\mathbb{Z}^2$ (`Fin 2 → ℤ`) and $\mathbb{R}^2$
(`EuclideanSpace ℝ (Fin 2)`) for nonempty finite subsets $F \subset \mathbb{Z}^2$ and their
unit-square lifts $\mathrm{cubeLift}\,F = F + [0, 1)^2$: explicit Euclidean spectrum lifts
(`isSpectralPair_cubeLift_torusPreimage`, `hasLebesgueSpectrum_cubeLift_torusPreimage`), spectral
set equivalence (`isSpectralZ2_iff_isSpectralSet_cubeLift`), and translational tiling equivalence
(`tilesZ2_iff_isTranslationalTile_cubeLift`).

## Main declarations

In namespace `Papers.arxiv_2607_15632`:

- `isSpectralPair_cubeLift_torusPreimage`
- `hasLebesgueSpectrum_cubeLift_torusPreimage`
- `isSpectralZ2_iff_isSpectralSet_cubeLift`
- `tilesZ2_iff_isTranslationalTile_cubeLift`

## Source correspondence

`Fuglede-dim2-0715.tex` (`arXiv:2607.15632v1`): §2
(`\label{prop:transference}` part (iii), lines 154–166 & 282–337, including `[KM06, Theorem 4.2]`
and `\eqref{eq:generic-x}`–`\eqref{eq:lattice-slice}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_15632

/-! ### 1. Lattice-to-Euclidean tiling transference -/

section TilingTransference
private def floorVec (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℤ := fun i ↦ ⌊x i⌋
private lemma mem_vadd_unitCubeIco_iff (a x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ a +ᵥ unitCubeIco 2 ↔ ∀ i : Fin 2, a i ≤ x i ∧ x i < a i + 1 := by
  refine ⟨fun ⟨u, hu, hux⟩ i ↦ ?_, fun hx ↦ ⟨x - a, mem_unitCubeIco_iff.mpr fun i ↦ ?_,
    by change a + (x - a) = x; abel⟩⟩
  · subst hux; obtain ⟨h0, h1⟩ := mem_unitCubeIco_iff.mp hu i
    change a i ≤ (a + u) i ∧ (a + u) i < a i + 1
    rw [PiLp.add_apply]; exact ⟨by linarith, by linarith⟩
  · rw [PiLp.sub_apply]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
private lemma mem_zLatticeVec_vadd_unitCubeIco_iff (n : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ zLatticeVec n +ᵥ unitCubeIco 2 ↔ n = floorVec x := by
  rw [mem_vadd_unitCubeIco_iff]; refine ⟨fun hx ↦ funext fun i ↦ ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hx i; rw [zLatticeVec_apply] at h0 h1
    exact (Int.floor_eq_iff.mpr ⟨h0, h1⟩).symm
  · rintro rfl i; rw [zLatticeVec_apply]; exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
private lemma mem_zLatticeVec_vadd_cubeLift_iff {F : Set (Fin 2 → ℤ)} (b : Fin 2 → ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ zLatticeVec b +ᵥ cubeLift F ↔ ∃ f ∈ F, f + b = floorVec x := by
  rw [cubeLift_eq_biUnion]; constructor
  · rintro ⟨_, hy, rfl⟩; obtain ⟨f, hf, u, hu, rfl⟩ := Set.mem_iUnion₂.mp hy
    refine ⟨f, hf, (mem_zLatticeVec_vadd_unitCubeIco_iff (f + b) _).mp ?_⟩; rw [zLatticeVec_add]
    exact ⟨u, hu, by
      change (zLatticeVec f + zLatticeVec b) + u = zLatticeVec b + (zLatticeVec f + u); abel⟩
  · rintro ⟨f, hf, hfb⟩
    obtain ⟨u, hu, rfl⟩ := (mem_zLatticeVec_vadd_unitCubeIco_iff (f + b) x).mpr hfb
    refine ⟨zLatticeVec f + u, Set.mem_iUnion₂.mpr ⟨f, hf, u, hu, rfl⟩, ?_⟩; rw [zLatticeVec_add]
    change zLatticeVec b + (zLatticeVec f + u) = (zLatticeVec f + zLatticeVec b) + u; abel
private lemma isTranslationalTile_cubeLift_of_tilesZ2 {F : Set (Fin 2 → ℤ)}
    (hF : F.Finite) (hFne : F.Nonempty) (hTile : TilesZ2 F) :
    MeasureTheory.IsTranslationalTile (cubeLift F) := by
  obtain ⟨B, hFB⟩ := isGroupTile_iff.mp (tilesZ2_iff.mp hTile)
  rw [isTranslationalTile_iff_exists_ae_unique]
  refine ⟨measurableSet_cubeLift F, volume_cubeLift_pos hF hFne, volume_cubeLift_lt_top hF,
    zLatticeVec '' B, ae_of_all volume fun x ↦ ?_⟩
  obtain ⟨f₀, hf₀, b₀, hb₀, hsum₀⟩ := hFB.exists (floorVec x)
  refine ⟨zLatticeVec b₀, ⟨⟨b₀, hb₀, rfl⟩,
    (mem_zLatticeVec_vadd_cubeLift_iff b₀ x).mpr ⟨f₀, hf₀, hsum₀⟩⟩, ?_⟩
  rintro _ ⟨⟨b, hb, rfl⟩, hxb⟩
  obtain ⟨f, hf, hsum⟩ := (mem_zLatticeVec_vadd_cubeLift_iff b x).mp hxb
  obtain ⟨_, rfl⟩ := hFB.eq_of_add_eq hf hf₀ hb hb₀ (hsum.trans hsum₀.symm); rfl
private lemma volume_coord_hyperplane_eq_zero (i : Fin 2) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) | x i = c} = 0 := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun j : Fin 2 ↦ if j = i then {c} else Set.univ
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun j ↦ by
    split_ifs <;> [exact measurableSet_singleton c; exact MeasurableSet.univ]
  have hpre : {x : EuclideanSpace ℝ (Fin 2) | x i = c} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' S := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_univ_pi]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx i⟩
    split_ifs with hj <;> [exact hj ▸ Set.mem_singleton_iff.mpr hx; exact Set.mem_univ _]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hS_meas.nullMeasurableSet, volume_pi_pi, Fintype.prod_eq_mul_prod_compl i]; simp
private def sliceShift (x t : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℤ :=
  fun i ↦ ⌊t i⌋ + if x i < t i - (⌊t i⌋ : ℝ) then 1 else 0
private lemma mem_vadd_vadd_unitCubeIco_lattice_iff {x t : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCubeIco 2) (hne : ∀ i : Fin 2, x i ≠ t i - (⌊t i⌋ : ℝ)) (f n : Fin 2 → ℤ) :
    x + zLatticeVec n ∈ t +ᵥ (zLatticeVec f +ᵥ unitCubeIco 2) ↔ n = f + sliceShift x t := by
  rw [vadd_vadd, mem_vadd_unitCubeIco_iff]
  have hmpr : ∀ i : Fin 2, (t + zLatticeVec f) i ≤ (x + zLatticeVec (f + sliceShift x t)) i ∧
      (x + zLatticeVec (f + sliceShift x t)) i < (t + zLatticeVec f) i + 1 := fun i ↦ by
    obtain ⟨hx0, hx1⟩ := mem_unitCubeIco_iff.mp hx i
    have ht0 : 0 ≤ t i - (⌊t i⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le (t i))
    have ht1 : t i - (⌊t i⌋ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (t i))
    simp only [PiLp.add_apply, zLatticeVec_apply, Pi.add_apply, sliceShift]
    by_cases hlt : x i < t i - (⌊t i⌋ : ℝ)
    · simp only [hlt, ↓reduceIte]; push_cast; exact ⟨by linarith, by linarith⟩
    · simp only [hlt, ↓reduceIte, add_zero]
      have hgt : t i - (⌊t i⌋ : ℝ) < x i := lt_of_le_of_ne (not_lt.mp hlt) (hne i).symm
      push_cast; exact ⟨by linarith, by linarith⟩
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ hmpr⟩
  obtain ⟨hlo, hhi⟩ := h i; obtain ⟨h0lo, h0hi⟩ := hmpr i
  simp only [PiLp.add_apply, zLatticeVec_apply, Pi.add_apply, Int.cast_add] at hlo hhi h0lo h0hi
  let d : ℤ := n i - (f i + sliceShift x t i)
  have hd1 : (-1 : ℤ) < d := (Int.cast_lt (R := ℝ)).mp (by dsimp only [d]; push_cast; linarith)
  have hd2 : d < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by dsimp only [d]; push_cast; linarith)
  dsimp only [d] at hd1 hd2; simp only [Pi.add_apply]; omega
private lemma mem_vadd_cubeLift_lattice_iff {F : Set (Fin 2 → ℤ)} {x t : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitCubeIco 2) (hne : ∀ i : Fin 2, x i ≠ t i - (⌊t i⌋ : ℝ)) (n : Fin 2 → ℤ) :
    x + zLatticeVec n ∈ t +ᵥ cubeLift F ↔ ∃ f ∈ F, n = f + sliceShift x t := by
  rw [cubeLift_eq_biUnion]; refine ⟨fun ⟨y, hy, heq⟩ ↦ ?_, fun ⟨f, hf, hfn⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hfy⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨f, hf, (mem_vadd_vadd_unitCubeIco_lattice_iff hx hne f n).mp
      (heq ▸ Set.vadd_mem_vadd_set hfy)⟩
  · obtain ⟨y, hy, heq⟩ := (mem_vadd_vadd_unitCubeIco_lattice_iff hx hne f n).mpr hfn
    exact ⟨y, Set.mem_iUnion₂.mpr ⟨f, hf, hy⟩, heq⟩
private lemma tilesZ2_of_isTranslationalTile_cubeLift {F : Set (Fin 2 → ℤ)}
    (hTile : MeasureTheory.IsTranslationalTile (cubeLift F)) : TilesZ2 F := by
  obtain ⟨_, _, _, T, hT, hdisj, hcov⟩ := isTranslationalTile_iff.mp hTile
  let Ω := cubeLift F; let N₀ : Set (EuclideanSpace ℝ (Fin 2)) := {y | ¬ ∃! t, t ∈ T ∧ y ∈ t +ᵥ Ω}
  have hN₀ : volume N₀ = 0 := by
    let Over := ⋃ t₁ ∈ T, ⋃ t₂ ∈ T, ⋃ (_ : t₁ ≠ t₂), (t₁ +ᵥ Ω) ∩ (t₂ +ᵥ Ω)
    have hOver : volume Over = 0 := (measure_biUnion_null_iff hT).mpr fun t₁ ht₁ ↦
      (measure_biUnion_null_iff hT).mpr fun t₂ ht₂ ↦
        measure_iUnion_null fun hne ↦ hdisj t₁ ht₁ t₂ ht₂ hne
    refine measure_mono_null (fun y hy ↦ ?_) (measure_union_null hcov hOver)
    by_cases hmem : y ∈ ⋃ t ∈ T, t +ᵥ Ω
    · right; obtain ⟨t₁, ht₁, hyt₁⟩ := Set.mem_iUnion₂.mp hmem
      by_contra hnot; apply hy; refine ⟨t₁, ⟨ht₁, hyt₁⟩, fun t₂ ⟨ht₂, hyt₂⟩ ↦ ?_⟩
      by_contra hne; exact hnot (Set.mem_iUnion₂.mpr ⟨t₂, ht₂, Set.mem_iUnion₂.mpr ⟨t₁, ht₁,
        Set.mem_iUnion.mpr ⟨hne, hyt₂, hyt₁⟩⟩⟩)
    · exact Or.inl ⟨Set.mem_univ y, hmem⟩
  let Bad : Set (EuclideanSpace ℝ (Fin 2)) :=
    (⋃ m : Fin 2 → ℤ, zLatticeVec m +ᵥ N₀) ∪ ⋃ t ∈ T, ⋃ i : Fin 2, {x | x i = t i - (⌊t i⌋ : ℝ)}
  have hBad : volume Bad = 0 := measure_union_null
    (measure_iUnion_null fun m ↦ by rw [measure_vadd, hN₀])
    ((measure_biUnion_null_iff hT).mpr fun t _ ↦
      measure_iUnion_null fun i ↦ volume_coord_hyperplane_eq_zero i (t i - (⌊t i⌋ : ℝ)))
  have hne_good : (unitCubeIco 2 \ Bad).Nonempty := by
    by_contra hemp
    have h0 := measure_mono_null (fun x hx ↦ by by_contra hxB; exact hemp ⟨x, hx, hxB⟩) hBad
    rw [volume_unitCubeIco] at h0; exact one_ne_zero h0
  obtain ⟨x, hxCube, hxBad⟩ := hne_good
  have hxUnique : ∀ n : Fin 2 → ℤ, ∃! t, t ∈ T ∧ x + zLatticeVec n ∈ t +ᵥ Ω := fun n ↦ by
    by_contra hnot; apply hxBad; left; refine Set.mem_iUnion.mpr ⟨-n, ⟨x + zLatticeVec n, hnot, ?_⟩⟩
    rw [zLatticeVec_neg]; change -zLatticeVec n + (x + zLatticeVec n) = x; abel
  have hxAvoid : ∀ t ∈ T, ∀ i : Fin 2, x i ≠ t i - (⌊t i⌋ : ℝ) := fun t ht i heq ↦
    hxBad (Or.inr (Set.mem_iUnion₂.mpr ⟨t, ht, Set.mem_iUnion.mpr ⟨i, heq⟩⟩))
  rw [tilesZ2_iff, isGroupTile_iff]
  refine ⟨sliceShift x '' T, isDirectSum_iff_add_eq_univ_and_unique.mpr ⟨?_, ?_⟩⟩
  · refine Set.eq_univ_iff_forall.mpr fun n ↦ ?_
    obtain ⟨t, ⟨ht, hxt⟩, _⟩ := hxUnique n
    obtain ⟨f, hf, rfl⟩ := (mem_vadd_cubeLift_lattice_iff hxCube (hxAvoid t ht) n).mp hxt
    exact Set.mem_add.mpr ⟨f, hf, sliceShift x t, ⟨t, ht, rfl⟩, rfl⟩
  · rintro f₁ hf₁ f₂ hf₂ _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ heq
    let n := f₁ + sliceShift x t₁
    have hmem₁ := (mem_vadd_cubeLift_lattice_iff hxCube (hxAvoid t₁ ht₁) n).mpr ⟨f₁, hf₁, rfl⟩
    have hmem₂ := (mem_vadd_cubeLift_lattice_iff hxCube (hxAvoid t₂ ht₂) n).mpr ⟨f₂, hf₂, heq⟩
    obtain rfl : t₁ = t₂ := (hxUnique n).unique ⟨ht₁, hmem₁⟩ ⟨ht₂, hmem₂⟩
    exact ⟨add_right_cancel heq, rfl⟩
/-- A nonempty finite subset $F \subset \mathbb{Z}^2$ tiles $\mathbb{Z}^2$ by translations if and
only if its unit-square lift $F + [0, 1)^2$ is a translational tile in $\mathbb{R}^2$. -/
theorem tilesZ2_iff_isTranslationalTile_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite)
    (hFne : F.Nonempty) : TilesZ2 F ↔ MeasureTheory.IsTranslationalTile (cubeLift F) :=
  ⟨isTranslationalTile_cubeLift_of_tilesZ2 hF hFne, tilesZ2_of_isTranslationalTile_cubeLift⟩
end TilingTransference

/-! ### 2. Trigonometric polynomial factorization and explicit Euclidean spectrum lift -/

section ForwardSpectralLift
private def latticeTrigPoly (F : Set (Fin 2 → ℤ)) (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ᶠ f ∈ F, expChar ξ (zLatticeVec f)
private def projTorus (ξ : EuclideanSpace ℝ (Fin 2)) : UnitAddTorus (Fin 2) :=
  fun i ↦ (ξ i : AddCircle (1 : ℝ))
private lemma projTorus_sub (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 2)) :
    projTorus (ξ₁ - ξ₂) = projTorus ξ₁ - projTorus ξ₂ := by
  ext i; simp only [projTorus, PiLp.sub_apply, Pi.sub_apply, QuotientAddGroup.mk_sub]
private lemma projTorus_add_zLatticeVec (ξ : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    projTorus (ξ + zLatticeVec m) = projTorus ξ :=
  Set.mem_singleton_iff.mp <| mem_torusPreimage_iff.mp <|
    (add_zLatticeVec_mem_torusPreimage_iff {projTorus ξ} ξ m).mpr (mem_torusPreimage_iff.mpr rfl)
private lemma finsum_mem_eq_sum_subtype {α : Type*} {s : Set α} (hs : s.Finite) [Fintype s]
    (g : α → ℂ) : (∑ᶠ x ∈ s, g x) = ∑ x : s, g x.1 := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_bij (fun x hx ↦ ⟨x, hs.mem_toFinset.mp hx⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨x, hx⟩ _ ↦ ⟨x, hs.mem_toFinset.mpr hx, rfl⟩)
    (fun _ _ ↦ rfl)
private lemma expChar_zLatticeVec_right_eq_star_mFourier (ξ : EuclideanSpace ℝ (Fin 2))
    (f : Fin 2 → ℤ) :
    expChar ξ (zLatticeVec f) = star (UnitAddTorus.mFourier f (projTorus ξ)) := by
  rw [expChar_def, PiLp.inner_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, projTorus, Complex.star_def, map_prod]
  have hterm : ∀ i : Fin 2, (starRingEnd ℂ) (fourier (f i) (ξ i : AddCircle (1 : ℝ))) =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((f i : ℂ) * (ξ i : ℂ))) := fun i ↦ by
    rw [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]; ring
  simp_rw [hterm, ← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [zLatticeVec_apply, RCLike.inner_apply, conj_trivial]; push_cast; ring
private lemma expChar_zLatticeVec_zLatticeVec (m f : Fin 2 → ℤ) :
    expChar (zLatticeVec m) (zLatticeVec f) = 1 := by
  rw [expChar_def, PiLp.inner_apply]
  refine Complex.exp_eq_one_iff.mpr ⟨-(∑ i : Fin 2, f i * m i), ?_⟩
  simp only [zLatticeVec_apply, RCLike.inner_apply, conj_trivial]; push_cast; ring
private lemma latticeTrigPoly_add_zLatticeVec (F : Set (Fin 2 → ℤ)) (ξ : EuclideanSpace ℝ (Fin 2))
    (m : Fin 2 → ℤ) : latticeTrigPoly F (ξ + zLatticeVec m) = latticeTrigPoly F ξ :=
  finsum_mem_congr rfl fun _ _ ↦ by rw [expChar_add_left, expChar_zLatticeVec_zLatticeVec, mul_one]
private lemma latticeTrigPoly_eq_star_finsum_mFourier {F : Set (Fin 2 → ℤ)} (hF : F.Finite)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    latticeTrigPoly F ξ = star (∑ᶠ f ∈ F, UnitAddTorus.mFourier f (projTorus ξ)) := by
  dsimp only [latticeTrigPoly]
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF,
    Complex.star_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [expChar_zLatticeVec_right_eq_star_mFourier, Complex.star_def]
private lemma fourierMeasure_restrict_vadd_unitCubeIco (f : Fin 2 → ℤ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure (volume.restrict (zLatticeVec f +ᵥ unitCubeIco 2)) ξ =
      expChar ξ (zLatticeVec f) * fourierMeasure (volume.restrict (unitCubeIco 2)) ξ := by
  have hrest : (volume.restrict (unitCubeIco 2)).map (· + zLatticeVec f) =
      volume.restrict (zLatticeVec f +ᵥ unitCubeIco 2) := by
    rw [show zLatticeVec f +ᵥ unitCubeIco 2 = (· + zLatticeVec f) '' unitCubeIco 2 by
      ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume (zLatticeVec f)).restrict_image_emb
      (measurableEmbedding_addRight (zLatticeVec f)) (unitCubeIco 2)).map_eq
  rw [← hrest, fourierMeasure_map_add_const]
private lemma fourierMeasure_restrict_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite)
    (ξ : EuclideanSpace ℝ (Fin 2)) : fourierMeasure (volume.restrict (cubeLift F)) ξ =
      latticeTrigPoly F ξ * fourierMeasure (volume.restrict (unitCubeIco 2)) ξ := by
  classical
  have hrew : cubeLift F = ⋃ f ∈ hF.toFinset, zLatticeVec f +ᵥ unitCubeIco 2 := by
    rw [cubeLift_eq_biUnion]; simp only [Finite.mem_toFinset]
  rw [hrew]; dsimp only [latticeTrigPoly]
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, Finset.sum_mul]
  generalize hF.toFinset = S; induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (zLatticeVec a +ᵥ unitCubeIco 2)
        (⋃ f ∈ s, zLatticeVec f +ᵥ unitCubeIco 2) := Set.disjoint_iUnion₂_right.mpr fun f hf ↦
      pairwise_disjoint_vadd_unitCubeIco a f (fun heq ↦ ha (heq ▸ hf))
    have hmeas_s : MeasurableSet (⋃ f ∈ s, zLatticeVec f +ᵥ unitCubeIco 2) :=
      s.measurableSet_biUnion fun f _ ↦ (measurableSet_unitCubeIco 2).const_vadd (zLatticeVec f)
    have : IsFiniteMeasure (volume.restrict (zLatticeVec a +ᵥ unitCubeIco 2)) := ⟨by
      rw [Measure.restrict_apply_univ, measure_vadd, volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (⋃ f ∈ s, zLatticeVec f +ᵥ unitCubeIco 2)) := ⟨by
      rw [Measure.restrict_apply_univ, measure_biUnion_finset
        (fun f₁ _ f₂ _ hne ↦ pairwise_disjoint_vadd_unitCubeIco f₁ f₂ hne)
        (fun f _ ↦ (measurableSet_unitCubeIco 2).const_vadd (zLatticeVec f))]
      exact ENNReal.sum_lt_top.mpr fun f _ ↦ by
        rw [measure_vadd, volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
    rw [Finset.set_biUnion_insert, Measure.restrict_union hdisj hmeas_s, fourierMeasure_add,
      Finset.sum_insert ha, fourierMeasure_restrict_vadd_unitCubeIco, ih]
private lemma fourierMeasure_normalized_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierMeasure ((volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)) ξ =
      (F.ncard : ℂ)⁻¹ * latticeTrigPoly F ξ *
        fourierMeasure (volume.restrict (unitCubeIco 2)) ξ := by
  rw [volume_cubeLift hF, fourierMeasure_smul, fourierMeasure_restrict_cubeLift hF,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
    mul_assoc]
private def torusRep (l : UnitAddTorus (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  WithLp.toLp 2 fun i ↦ (AddCircle.equivIco (1 : ℝ) 0 (l i) : ℝ)
private lemma torusRep_mem_unitCubeIco (l : UnitAddTorus (Fin 2)) : torusRep l ∈ unitCubeIco 2 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; refine mem_unitCubeIco_iff.mpr fun i ↦ ?_
  obtain ⟨h0, h1⟩ := (AddCircle.equivIco (1 : ℝ) 0 (l i)).2; dsimp only [torusRep]
  exact ⟨h0, by linarith⟩
private lemma projTorus_torusRep (l : UnitAddTorus (Fin 2)) : projTorus (torusRep l) = l := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩; ext i; exact AddCircle.coe_equivIco
private def torusPreimageEquiv (Λ : Set (UnitAddTorus (Fin 2))) :
    (Λ × (Fin 2 → ℤ)) ≃ torusPreimage Λ := let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  Equiv.ofBijective
    (fun p ↦ ⟨torusRep p.1.1 + zLatticeVec p.2, by
      rw [add_zLatticeVec_mem_torusPreimage_iff, mem_torusPreimage_iff]
      change projTorus (torusRep p.1.1) ∈ Λ; rw [projTorus_torusRep]; exact p.1.2⟩)
    ⟨fun ⟨l₁, m₁⟩ ⟨l₂, m₂⟩ heq ↦ by
      have hval := congrArg Subtype.val heq
      have hm : m₁ = m₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwise_disjoint_vadd_unitCubeIco m₁ m₂ hne)
          ⟨torusRep l₁.1, torusRep_mem_unitCubeIco l₁.1, add_comm (zLatticeVec m₁) _⟩
          ⟨torusRep l₂.1, torusRep_mem_unitCubeIco l₂.1,
            (add_comm (zLatticeVec m₂) _).trans hval.symm⟩
      subst hm; have hrep : torusRep l₁.1 = torusRep l₂.1 := add_right_cancel hval
      exact Prod.ext (Subtype.ext (by
        rw [← projTorus_torusRep l₁.1, ← projTorus_torusRep l₂.1, hrep])) rfl, fun ⟨η, hη⟩ ↦ by
      let l : UnitAddTorus (Fin 2) := projTorus η; let m : Fin 2 → ℤ := floorVec η
      let u : EuclideanSpace ℝ (Fin 2) := η - zLatticeVec m
      have hu_proj : projTorus u = l := by
        dsimp only [u, l]; rw [sub_eq_add_neg, ← zLatticeVec_neg, projTorus_add_zLatticeVec]
      have hu_eq : torusRep l = u := by
        ext i; obtain ⟨h10, h11⟩ := mem_unitCubeIco_iff.mp (torusRep_mem_unitCubeIco l) i
        have h1 : torusRep l i ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨h10, by linarith⟩
        have h2 : u i ∈ Set.Ico (0 : ℝ) (0 + 1) := by
          dsimp only [u, m]; rw [PiLp.sub_apply, zLatticeVec_apply]; dsimp only [floorVec]
          exact ⟨by linarith [Int.floor_le (η i)], by linarith [Int.lt_floor_add_one (η i)]⟩
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp
          ((congrFun (projTorus_torusRep l) i).trans (congrFun hu_proj i).symm)
      exact ⟨(⟨l, mem_torusPreimage_iff.mp hη⟩, m),
        Subtype.ext (by dsimp only; rw [hu_eq]; exact sub_add_cancel η (zLatticeVec m))⟩⟩
private lemma sum_norm_latticeTrigPoly_sq_eq {F : Set (Fin 2 → ℤ)} {Λ : Set (UnitAddTorus (Fin 2))}
    (hFne : F.Nonempty) (hΛ : IsZ2Spectrum F Λ) [Fintype Λ] (ξ : EuclideanSpace ℝ (Fin 2)) :
    (∑ l : Λ, ‖latticeTrigPoly F (ξ + torusRep l.1)‖ ^ 2) = (F.ncard : ℝ) ^ 2 := by
  classical
  obtain ⟨hF, _, hcard, horth⟩ := isZ2Spectrum_iff_ncard_and_finsum_eq_zero.mp hΛ
  let _ : Fintype F := hF.fintype
  have hcardF : Fintype.card F = F.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcardΛ : Fintype.card Λ = Λ.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hm_ne : (F.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Set.ncard_pos hF).mpr hFne).ne'
  obtain ⟨eqv⟩ := Fintype.truncEquivOfCardEq (hcardΛ.trans (hcard.trans hcardF.symm))
  let P : Matrix F F ℂ := fun i f ↦ expChar (torusRep (eqv.symm i).1) (zLatticeVec f.1)
  let Q : Matrix F F ℂ := fun f i ↦ (F.ncard : ℂ)⁻¹ * star (P i f)
  have hsum_F : ∀ η, latticeTrigPoly F η = ∑ f : F, expChar η (zLatticeVec f.1) :=
    fun η ↦ finsum_mem_eq_sum_subtype hF (fun f ↦ expChar η (zLatticeVec f))
  have hQP : Q * P = 1 := mul_eq_one_comm.mp <| by
    ext i₁ i₂; rw [Matrix.mul_apply, Matrix.one_apply]; dsimp only [P, Q]
    rw [show (∑ f : F, expChar (torusRep (eqv.symm i₁).1) (zLatticeVec f.1) *
        ((F.ncard : ℂ)⁻¹ * star (expChar (torusRep (eqv.symm i₂).1) (zLatticeVec f.1)))) =
        (F.ncard : ℂ)⁻¹ * ∑ f : F,
          expChar (torusRep (eqv.symm i₁).1 - torusRep (eqv.symm i₂).1) (zLatticeVec f.1) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [expChar_sub_left]; ring]
    split_ifs with heq
    · subst heq; simp only [sub_self, expChar_zero_left, Finset.sum_const, Finset.card_univ,
        hcardF, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hm_ne]
    · rw [← hsum_F, latticeTrigPoly_eq_star_finsum_mFourier hF, projTorus_sub, projTorus_torusRep,
        projTorus_torusRep, horth (eqv.symm i₂).1 (eqv.symm i₂).2 (eqv.symm i₁).1 (eqv.symm i₁).2
          (Subtype.coe_ne_coe.mpr (eqv.symm.injective.ne (Ne.symm heq))), star_zero, mul_zero]
  have hcol : ∀ f₁ f₂ : F,
      (∑ i : F, star (P i f₁) * P i f₂) = if f₁ = f₂ then (F.ncard : ℂ) else 0 := fun f₁ f₂ ↦ by
    have hentry := congr_fun (congr_fun hQP f₁) f₂
    rw [Matrix.mul_apply, Matrix.one_apply, show (∑ i : F, Q f₁ i * P i f₂) =
      (F.ncard : ℂ)⁻¹ * ∑ i : F, star (P i f₁) * P i f₂ by
        dsimp only [Q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _]
      at hentry
    have hmul := congrArg ((F.ncard : ℂ) * ·) hentry
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul] at hmul
    simpa [mul_ite, mul_one, mul_zero] using hmul
  refine Complex.ofReal_injective ?_; push_cast
  rw [← eqv.symm.sum_comp (fun l : Λ ↦ (‖latticeTrigPoly F (ξ + torusRep l.1)‖ : ℂ) ^ 2)]
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    rw [← Complex.ofReal_pow, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq, hsum_F, expChar_add_left]
  trans ∑ f₁ : F, ∑ f₂ : F, (star (expChar ξ (zLatticeVec f₁.1)) * expChar ξ (zLatticeVec f₂.1)) *
      ∑ i : F, star (P i f₁) * P i f₂
  · trans ∑ i : F, ∑ f₁ : F, ∑ f₂ : F,
        (star (expChar ξ (zLatticeVec f₁.1)) * expChar ξ (zLatticeVec f₂.1)) *
          (star (P i f₁) * P i f₂)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f₂ _ ↦ by simp only [map_mul, ← Complex.star_def, P]; ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f₁ _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun f₂ _ ↦ by rw [Finset.mul_sum]
  · simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      star_mul_expChar, sub_self, expChar_zero_left, one_mul, Finset.sum_const,
      Finset.card_univ, hcardF, nsmul_eq_mul, sq]
private lemma tsum_ofReal_fourierMeasure_unitCubeIco_sq (η : EuclideanSpace ℝ (Fin 2)) :
    (∑' m : Fin 2 → ℤ, ENNReal.ofReal
      (‖fourierMeasure (volume.restrict (unitCubeIco 2)) (η + zLatticeVec m)‖ ^ 2)) = 1 := by
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (unitCubeIco 2)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
  have hQ := (isSpectralPair_iff_spectralSum_eq_one ν _).mp
    (isSpectralPair_restrict_unitCubeIco 2) η
  have hsum := summable_of_spectralSum_eq_one hQ
  let e := Equiv.ofInjective _ (zLatticeVec_injective 2); rw [spectralSum_def, ← e.tsum_eq] at hQ
  change (∑' m : Fin 2 → ℤ, ENNReal.ofReal (‖fourierMeasure ν (η + (e m).1)‖ ^ 2)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (e.summable_iff.mpr hsum), hQ,
    ENNReal.ofReal_one]
/-- If $\Lambda \subset \mathbb{T}^2$ is a spectrum of a nonempty finite subset
$F \subset \mathbb{Z}^2$, then its $\mathbb{Z}^2$-periodic preimage $\Lambda + \mathbb{Z}^2$ forms
a spectral pair with the normalized Lebesgue measure on $F + [0, 1)^2$. -/
theorem isSpectralPair_cubeLift_torusPreimage {F : Set (Fin 2 → ℤ)} {Λ : Set (UnitAddTorus (Fin 2))}
    (hFne : F.Nonempty) (hΛ : IsZ2Spectrum F Λ) : MeasureTheory.IsSpectralPair
      ((volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)) (torusPreimage Λ) := by
  classical
  have hF : F.Finite := (isZ2Spectrum_iff.mp hΛ).1
  have hΛfin : Λ.Finite := (isZ2Spectrum_iff.mp hΛ).2.1; let _ : Fintype Λ := hΛfin.fintype
  let μ := (volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (unitCubeIco 2)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_restrict
    (volume_cubeLift_pos hF hFne) (volume_cubeLift_lt_top hF)
  have hm_pos : (0 : ℝ) < F.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hF).mpr hFne)
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ; rw [spectralSum_def]
  let g : torusPreimage Λ → ℝ := fun p ↦ ‖fourierMeasure μ (ξ + p.1)‖ ^ 2
  have hg_nn : ∀ p : torusPreimage Λ, 0 ≤ g p := fun _ ↦ sq_nonneg _
  have henn : (∑' p : torusPreimage Λ, ENNReal.ofReal (g p)) = 1 := by
    rw [← (torusPreimageEquiv Λ).tsum_eq, tsum_prod']
    have hinner : ∀ l : Λ, (∑' m : Fin 2 → ℤ, ENNReal.ofReal (g (torusPreimageEquiv Λ (l, m)))) =
        ENNReal.ofReal ((F.ncard : ℝ)⁻¹ ^ 2 * ‖latticeTrigPoly F (ξ + torusRep l.1)‖ ^ 2) :=
      fun l ↦ by
        have hterm : ∀ m : Fin 2 → ℤ, g (torusPreimageEquiv Λ (l, m)) =
            ((F.ncard : ℝ)⁻¹ ^ 2 * ‖latticeTrigPoly F (ξ + torusRep l.1)‖ ^ 2) *
              ‖fourierMeasure ν (ξ + torusRep l.1 + zLatticeVec m)‖ ^ 2 := fun m ↦ by
          change ‖fourierMeasure μ (ξ + (torusRep l.1 + zLatticeVec m))‖ ^ 2 = _
          rw [← add_assoc, fourierMeasure_normalized_cubeLift hF, latticeTrigPoly_add_zLatticeVec,
            norm_mul, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, mul_pow]
        simp_rw [hterm, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        rw [ENNReal.tsum_mul_left, tsum_ofReal_fourierMeasure_unitCubeIco_sq, mul_one]
    simp_rw [hinner]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (sq_nonneg _)), ← Finset.mul_sum, sum_norm_latticeTrigPoly_sq_eq hFne hΛ ξ,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hm_pos.ne'), ENNReal.ofReal_one]
  have hg_sum : Summable g := summable_of_sum_le (c := 1) hg_nn fun u ↦
    ENNReal.ofReal_le_one.mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hg_nn p), ← henn]; exact sum_le_tsum u
  have htr := congrArg ENNReal.toReal (henn ▸ ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum)
  rwa [ENNReal.toReal_ofReal (tsum_nonneg hg_nn), ENNReal.toReal_one] at htr
/-- If $\Lambda \subset \mathbb{T}^2$ is a spectrum of a nonempty finite subset
$F \subset \mathbb{Z}^2$, then its $\mathbb{Z}^2$-periodic preimage $\Lambda + \mathbb{Z}^2$ is a
Lebesgue spectrum of $F + [0, 1)^2$. -/
theorem hasLebesgueSpectrum_cubeLift_torusPreimage {F : Set (Fin 2 → ℤ)}
    {Λ : Set (UnitAddTorus (Fin 2))} (hFne : F.Nonempty) (hΛ : IsZ2Spectrum F Λ) :
    MeasureTheory.HasLebesgueSpectrum (cubeLift F) (torusPreimage Λ) := by
  have hF : F.Finite := (isZ2Spectrum_iff.mp hΛ).1
  exact MeasureTheory.hasLebesgueSpectrum_iff_isSpectralPair.mpr
    ⟨measurableSet_cubeLift F, volume_cubeLift_pos hF hFne, volume_cubeLift_lt_top hF,
      isSpectralPair_cubeLift_torusPreimage hFne hΛ⟩
end ForwardSpectralLift

/-! ### 3. Euclidean-to-lattice spectral transference -/

section BackwardSpectralTransference
private def unitSinc (u : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)
private def unitSincSq (u : ℝ) : ℝ := ‖unitSinc u‖ ^ 2
private lemma unitSincSq_nonneg (u : ℝ) : 0 ≤ unitSincSq u := sq_nonneg _
private lemma unitSinc_eq_fourierMeasure_one (u : ℝ) : unitSinc u =
    fourierMeasure (volume.restrict (unitCubeIco 1)) (WithLp.toLp 2 fun _ : Fin 1 ↦ u) := by
  rw [unitCubeIco_def, fourierMeasure_restrict_pi_Ico (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one), Fin.prod_univ_one]; rfl
private lemma continuous_unitSincSq : Continuous unitSincSq := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIco 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
  have hvec : Continuous (fun u : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ u) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hsinc : Continuous unitSinc := by
    rw [show unitSinc = fun u : ℝ ↦ fourierMeasure (volume.restrict (unitCubeIco 1))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u) from funext unitSinc_eq_fourierMeasure_one]
    exact (continuous_fourierMeasure _).comp hvec
  exact (continuous_norm.comp hsinc).pow 2
private lemma norm_fourierMeasure_unitCubeIco_two_sq (η : EuclideanSpace ℝ (Fin 2)) :
    ‖fourierMeasure (volume.restrict (unitCubeIco 2)) η‖ ^ 2 =
      unitSincSq (η 0) * unitSincSq (η 1) := by
  rw [unitCubeIco_def, fourierMeasure_restrict_pi_Ico (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one), Fin.prod_univ_two, norm_mul, mul_pow]; rfl
private lemma neg_two_pi_mul_I_ne_zero {u : ℝ} (hu : u ≠ 0) :
    (-(2 * Real.pi * u : ℝ) * Complex.I) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hu))) Complex.I_ne_zero
private lemma unitSinc_eq_div {u : ℝ} (hu : u ≠ 0) :
    unitSinc u = (Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) - 1) /
      (-(2 * Real.pi * u : ℝ) * Complex.I) := by
  let c : ℂ := -(2 * Real.pi * u : ℝ) * Complex.I; have hc : c ≠ 0 := neg_two_pi_mul_I_ne_zero hu
  have harg : ∀ t : ℝ, c * (t : ℂ) = -(2 * Real.pi * u * t : ℝ) * Complex.I := fun t ↦ by
    dsimp only [c]; push_cast; ring
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
      (Complex.exp (-(2 * Real.pi * u * x : ℝ) * Complex.I)) x := fun x _ ↦ by
    simpa [mul_one, mul_div_cancel_right₀ _ hc, harg x] using
      ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c
  rw [unitSinc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1), harg 1, harg 0]
  simp only [mul_one, mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero,
    ← sub_div, c]
private lemma unitSinc_ne_zero_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    unitSinc u ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0; simp [unitSinc]
  · rw [unitSinc_eq_div hu0, div_ne_zero_iff]
    refine ⟨sub_ne_zero.mpr fun hexp ↦ ?_, neg_two_pi_mul_I_ne_zero hu0⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hre : -u = (k : ℝ) := by
      have hmul : (-(u : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I) =
          (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by push_cast at hk ⊢; linear_combination hk
      simpa using congrArg Complex.re (mul_right_cancel₀ hpi hmul)
    obtain ⟨hlo, hhi⟩ := hu
    have hk_gt : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have hk_lt : k < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, neg_eq_zero] at hre; exact hu0 hre
private lemma fourierMeasure_unitCubeIco_ne_zero_of_mem_Ioo {η : EuclideanSpace ℝ (Fin 2)}
    (hη : ∀ i : Fin 2, η i ∈ Set.Ioo (-1 : ℝ) 1) :
    fourierMeasure (volume.restrict (unitCubeIco 2)) η ≠ 0 := by
  rw [unitCubeIco_def, fourierMeasure_restrict_pi_Ico (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one), Fin.prod_univ_two]
  exact mul_ne_zero (unitSinc_ne_zero_of_mem_Ioo (hη 0)) (unitSinc_ne_zero_of_mem_Ioo (hη 1))
private lemma unitSincSq_le_inv_sq {u : ℝ} (hu : u ≠ 0) : unitSincSq u ≤ 1 / u ^ 2 := by
  have habs_pos : 0 < |u| := abs_pos.mpr hu
  have hnorm : ‖unitSinc u‖ ≤ 1 / |u| := by
    rw [unitSinc_eq_div hu, norm_div]
    have hnum : ‖Complex.exp (-(2 * Real.pi * u : ℝ) * Complex.I) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq <| by
        rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    have hden : 2 * |u| ≤ ‖-(2 * Real.pi * u : ℝ) * Complex.I‖ := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]; nlinarith [Real.two_le_pi, habs_pos]
    exact (div_le_div₀ zero_le_two hnum (mul_pos two_pos habs_pos) hden).trans_eq
      (by field_simp [habs_pos.ne'])
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by rw [div_pow, one_pow, sq_abs])
private lemma tsum_ofReal_unitSincSq_add_int (u : ℝ) :
    (∑' k : ℤ, ENNReal.ofReal (unitSincSq (u + k))) = 1 := by
  let ν₁ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIco 1)
  have : IsProbabilityMeasure ν₁ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
  let ξ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ u
  have hQ := (isSpectralPair_iff_spectralSum_eq_one ν₁ _).mp
    (isSpectralPair_restrict_unitCubeIco 1) ξ₁
  have hsum := summable_of_spectralSum_eq_one hQ
  let e : ℤ ≃ Set.range (zLatticeVec (d := 1)) :=
    (Equiv.funUnique (Fin 1) ℤ).symm.trans (Equiv.ofInjective _ (zLatticeVec_injective 1))
  have hterm : ∀ k : ℤ, unitSincSq (u + k) = ‖fourierMeasure ν₁ (ξ₁ + (e k).1)‖ ^ 2 := fun k ↦ by
    dsimp only [unitSincSq]; rw [unitSinc_eq_fourierMeasure_one]
    exact congrArg (fun v ↦ ‖fourierMeasure ν₁ v‖ ^ 2) (by ext i; simp [ξ₁, e, PiLp.add_apply])
  simp_rw [hterm]; rw [spectralSum_def, ← e.tsum_eq] at hQ
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (e.summable_iff.mpr hsum), hQ,
    ENNReal.ofReal_one]
private lemma lintegral_unitSincSq_eq_one : (∫⁻ x : ℝ, ENNReal.ofReal (unitSincSq x)) = 1 := by
  have huniv : (Set.univ : Set ℝ) = ⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Int.floor_eq_iff.mpr hx₁).symm.trans (Int.floor_eq_iff.mpr hx₂))
  have hshift : ∀ k : ℤ, (∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal (unitSincSq x)) =
      ∫⁻ u in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (unitSincSq (u + k)) := fun k ↦ by
    have himg : (· + (k : ℝ)) '' Set.Ico (0 : ℝ) 1 = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x; simp only [Set.mem_image, Set.mem_Ico]; constructor
      · rintro ⟨u, ⟨h0, h1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩; exact ⟨x - k, ⟨by linarith, by linarith⟩, sub_add_cancel x k⟩
    rw [← himg, ← (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_emb
      (measurableEmbedding_addRight (k : ℝ)) (fun x ↦ ENNReal.ofReal (unitSincSq x)) (Set.Ico 0 1)]
  rw [← setLIntegral_univ, huniv, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj]
  simp_rw [hshift]
  rw [← lintegral_tsum (f := fun (k : ℤ) (u : ℝ) ↦ ENNReal.ofReal (unitSincSq (u + k)))
    fun k ↦ (continuous_unitSincSq.comp (by fun_prop)).measurable.ennreal_ofReal.aemeasurable]
  simp_rw [tsum_ofReal_unitSincSq_add_int]
  rw [setLIntegral_one, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
private def bound1D (N K : ℕ) (n₀ : ℤ) : ℝ := if (N + K : ℤ) < n₀ then (N : ℝ) / ((n₀ - N : ℝ) ^ 2)
  else if n₀ < -(K : ℤ) then (N : ℝ) / ((-n₀ - 1 : ℝ) ^ 2) else 1
private lemma bound1D_nonneg (N K : ℕ) (n₀ : ℤ) : 0 ≤ bound1D N K n₀ := by
  dsimp only [bound1D]; split_ifs <;> positivity
private lemma setLIntegral_unitSincSq_le_div_sq (N : ℕ) {c r : ℝ} (hc : 0 < c)
    (hdist : ∀ t ∈ Set.Ico (0 : ℝ) (N : ℝ), c ≤ |t - r|) :
    (∫⁻ t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (unitSincSq (t - r))) ≤
      ENNReal.ofReal ((N : ℝ) / c ^ 2) := by
  calc (∫⁻ t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (unitSincSq (t - r)))
      ≤ ∫⁻ _t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (1 / c ^ 2) :=
        setLIntegral_mono' measurableSet_Ico fun t ht ↦ ENNReal.ofReal_le_ofReal <|
          (unitSincSq_le_inv_sq (abs_pos.mp (hc.trans_le (hdist t ht)))).trans <|
            one_div_le_one_div_of_le (sq_pos_of_pos hc)
              ((pow_le_pow_left₀ hc.le (hdist t ht) 2).trans_eq (sq_abs _))
    _ = ENNReal.ofReal ((N : ℝ) / c ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ico, sub_zero,
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
private lemma setLIntegral_unitSincSq_le_bound1D (N K : ℕ) (hK : 2 ≤ K) (n₀ : ℤ) {r : ℝ}
    (hr : r ∈ Set.Ico (n₀ : ℝ) ((n₀ : ℝ) + 1)) :
    (∫⁻ t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (unitSincSq (t - r))) ≤
      ENNReal.ofReal (bound1D N K n₀) := by
  obtain ⟨hr0, hr1⟩ := hr; dsimp only [bound1D]; split_ifs with hright hleft
  · have hpos : (0 : ℝ) < (n₀ : ℝ) - (N : ℝ) := by
      have : ((N + K : ℤ) : ℝ) < (n₀ : ℝ) := Int.cast_lt.mpr hright; push_cast at this; linarith
    exact setLIntegral_unitSincSq_le_div_sq N hpos fun t ⟨_, htN⟩ ↦
      le_abs.mpr (Or.inr (by linarith))
  · have hpos : (0 : ℝ) < -(n₀ : ℝ) - 1 := by
      have : (n₀ : ℝ) ≤ (-(K : ℤ) - 1 : ℤ) := Int.cast_le.mpr (by omega)
      push_cast at this; linarith [show (2 : ℝ) ≤ (K : ℝ) from Nat.ofNat_le_cast.mpr hK]
    exact setLIntegral_unitSincSq_le_div_sq N hpos fun t ⟨ht0, _⟩ ↦
      le_abs.mpr (Or.inl (by linarith))
  · rw [ENNReal.ofReal_one]
    exact (setLIntegral_le_lintegral _ _).trans_eq <|
      (lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (unitSincSq x)) r).trans
        lintegral_unitSincSq_eq_one
private lemma sum_range_inv_add_sq_le {K : ℕ} (hK : 2 ≤ K) (L : ℕ) :
    (∑ j ∈ Finset.range L, (1 / ((K + j : ℕ) : ℝ) ^ 2)) ≤ 1 / ((K : ℝ) - 1) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K from Nat.ofNat_le_cast.mpr hK]
  have hterm : ∀ j : ℕ, 1 / ((K + j : ℕ) : ℝ) ^ 2 ≤
      1 / (((K + j : ℕ) : ℝ) - 1) - 1 / (((K + j + 1 : ℕ) : ℝ) - 1) := fun j ↦ by
    let m : ℝ := ((K + j : ℕ) : ℝ); have hm1 : 0 < m - 1 := by dsimp only [m]; push_cast; linarith
    have hm : 0 < m := by linarith
    have heq : (((K + j + 1 : ℕ) : ℝ) - 1) = m := by dsimp only [m]; push_cast; ring
    rw [heq, show 1 / (m - 1) - 1 / m = 1 / ((m - 1) * m) by field_simp [hm1.ne', hm.ne']; ring]
    exact one_div_le_one_div_of_le (mul_pos hm1 hm) (by nlinarith)
  have htele : ∀ n : ℕ,
      (∑ j ∈ Finset.range n, (1 / (((K + j : ℕ) : ℝ) - 1) - 1 / (((K + j + 1 : ℕ) : ℝ) - 1))) =
        1 / ((K : ℝ) - 1) - 1 / (((K + n : ℕ) : ℝ) - 1) := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hlast_nn : 0 ≤ 1 / (((K + L : ℕ) : ℝ) - 1) := one_div_nonneg.mpr (by push_cast; linarith)
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans ((htele L).le.trans (by linarith))
private lemma sum_tail_injOn_le (N : ℕ) {K : ℕ} (hK : 2 ≤ K) (t : Finset ℤ) (φ : ℤ → ℕ)
    (hinj : Set.InjOn φ t)
    (hval : ∀ n₀ ∈ t, bound1D N K n₀ = (N : ℝ) / ((K + φ n₀ : ℕ) : ℝ) ^ 2) :
    (∑ n₀ ∈ t, bound1D N K n₀) ≤ (N : ℝ) / ((K : ℝ) - 1) := by
  classical
  let L : ℕ := t.sup φ + 1
  have hsub : t.image φ ⊆ Finset.range L := Finset.image_subset_iff.mpr fun n₀ hn₀ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hn₀))
  rw [Finset.sum_congr rfl hval]
  calc (∑ n₀ ∈ t, (N : ℝ) / ((K + φ n₀ : ℕ) : ℝ) ^ 2)
      = ∑ j ∈ t.image φ, (N : ℝ) / ((K + j : ℕ) : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun j : ℕ ↦ (N : ℝ) / ((K + j : ℕ) : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ j ∈ Finset.range L, (N : ℝ) / ((K + j : ℕ) : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ = (N : ℝ) * ∑ j ∈ Finset.range L, (1 / ((K + j : ℕ) : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm
    _ ≤ (N : ℝ) * (1 / ((K : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_add_sq_le hK L) (Nat.cast_nonneg N)
    _ = (N : ℝ) / ((K : ℝ) - 1) := mul_one_div _ _
private lemma sum_bound1D_le {N K : ℕ} (hK : 2 ≤ K) (s : Finset ℤ) :
    (∑ n₀ ∈ s, bound1D N K n₀) ≤ (N + 2 * K + 1 : ℝ) + 2 * (N : ℝ) / ((K : ℝ) - 1) := by
  classical
  let sRight := s.filter fun n₀ ↦ (N + K : ℤ) < n₀
  let sRest := s.filter fun n₀ ↦ ¬ ((N + K : ℤ) < n₀)
  let sLeft := sRest.filter fun n₀ ↦ n₀ < -(K : ℤ)
  let sMid := sRest.filter fun n₀ ↦ ¬ (n₀ < -(K : ℤ))
  have hpart : (∑ n₀ ∈ s, bound1D N K n₀) = (∑ n₀ ∈ sRight, bound1D N K n₀) +
      ((∑ n₀ ∈ sLeft, bound1D N K n₀) + (∑ n₀ ∈ sMid, bound1D N K n₀)) := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun n₀ ↦ (N + K : ℤ) < n₀),
      ← Finset.sum_filter_add_sum_filter_not sRest (fun n₀ ↦ n₀ < -(K : ℤ))]
  have hRight : (∑ n₀ ∈ sRight, bound1D N K n₀) ≤ (N : ℝ) / ((K : ℝ) - 1) :=
    sum_tail_injOn_le N hK sRight (fun n₀ ↦ (n₀ - ((N + K : ℕ) : ℤ)).toNat)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        obtain ⟨_, h₁⟩ := Finset.mem_filter.mp hn₁; obtain ⟨_, h₂⟩ := Finset.mem_filter.mp hn₂
        dsimp only at heq; omega)
      (fun n₀ hn₀ ↦ by
        obtain ⟨_, hgt⟩ := Finset.mem_filter.mp hn₀
        dsimp only [bound1D]; simp only [hgt, ↓reduceIte]
        have hz : n₀ - (N : ℤ) = ((K + (n₀ - ((N + K : ℕ) : ℤ)).toNat : ℕ) : ℤ) := by omega
        rw [show (n₀ : ℝ) - (N : ℝ) = ((K + (n₀ - ((N + K : ℕ) : ℤ)).toNat : ℕ) : ℝ) by
          exact_mod_cast hz])
  have hLeft : (∑ n₀ ∈ sLeft, bound1D N K n₀) ≤ (N : ℝ) / ((K : ℝ) - 1) :=
    sum_tail_injOn_le N hK sLeft (fun n₀ ↦ (-n₀ - 1 - (K : ℤ)).toNat)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        obtain ⟨_, h₁⟩ := Finset.mem_filter.mp hn₁; obtain ⟨_, h₂⟩ := Finset.mem_filter.mp hn₂
        dsimp only at heq; omega)
      (fun n₀ hn₀ ↦ by
        obtain ⟨hrest, hlt⟩ := Finset.mem_filter.mp hn₀
        obtain ⟨_, hnotR⟩ := Finset.mem_filter.mp hrest
        dsimp only [bound1D]; simp only [hnotR, hlt, ↓reduceIte]
        have hz : -n₀ - 1 = ((K + (-n₀ - 1 - (K : ℤ)).toNat : ℕ) : ℤ) := by omega
        rw [show -(n₀ : ℝ) - 1 = ((K + (-n₀ - 1 - (K : ℤ)).toNat : ℕ) : ℝ) by exact_mod_cast hz])
  have hMid : (∑ n₀ ∈ sMid, bound1D N K n₀) ≤ (N + 2 * K + 1 : ℝ) := by
    have hval : ∀ n₀ ∈ sMid, bound1D N K n₀ = 1 := fun n₀ hn₀ ↦ by
      obtain ⟨hrest, hnotL⟩ := Finset.mem_filter.mp hn₀
      obtain ⟨_, hnotR⟩ := Finset.mem_filter.mp hrest
      dsimp only [bound1D]; simp only [hnotR, hnotL, ↓reduceIte]
    have hsub : sMid ⊆ Finset.Icc (-(K : ℤ)) (((N + K : ℕ) : ℤ)) := fun n₀ hn₀ ↦ by
      obtain ⟨hrest, hnotL⟩ := Finset.mem_filter.mp hn₀
      obtain ⟨_, hnotR⟩ := Finset.mem_filter.mp hrest
      push_cast at hnotR ⊢; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : sMid.card ≤ N + 2 * K + 1 :=
      (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Icc]; omega)
    exact_mod_cast hcard
  have htwo : (N : ℝ) / ((K : ℝ) - 1) + (N : ℝ) / ((K : ℝ) - 1) =
      2 * (N : ℝ) / ((K : ℝ) - 1) := by ring
  rw [hpart]; linarith
private lemma hasSum_norm_fourierMeasure_unitCubeIco_sq_of_isSpectralPair
    {F : Set (Fin 2 → ℤ)} {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hF : F.Finite) (hFne : F.Nonempty)
    (hΓ : MeasureTheory.IsSpectralPair ((volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)) Γ)
    (ξ : EuclideanSpace ℝ (Fin 2)) : HasSum (fun l : Γ ↦
      ‖fourierMeasure (volume.restrict (unitCubeIco 2)) (ξ - l.1)‖ ^ 2) (F.ncard : ℝ) := by
  let Ω := cubeLift F; let μ := (volume Ω)⁻¹ • volume.restrict Ω
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (unitCubeIco 2)
  have : IsProbabilityMeasure μ := hΓ.isProbabilityMeasure
  have hm_pos : (0 : ℝ) < F.ncard := Nat.cast_pos.mpr ((Set.ncard_pos hF).mpr hFne)
  obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis μ Γ).mp hΓ; obtain ⟨f₀, hf₀⟩ := hFne
  let Q₀ : Set (EuclideanSpace ℝ (Fin 2)) := zLatticeVec f₀ +ᵥ unitCubeIco 2
  have hQ₀_meas : MeasurableSet Q₀ := (measurableSet_unitCubeIco 2).const_vadd (zLatticeVec f₀)
  have hQ₀_sub : Q₀ ⊆ Ω := fun x hx ↦ by
    dsimp only [Ω]; rw [cubeLift_eq_biUnion]; exact Set.mem_iUnion₂.mpr ⟨f₀, hf₀, hx⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := Q₀.indicator (expChar ξ)
  have hφ_lp : MemLp φ 2 μ := MemLp.of_bound
    (((measurable_expChar ξ).indicator hQ₀_meas).aestronglyMeasurable) 1
    (ae_of_all μ fun x ↦ (norm_indicator_le_norm_self (expChar ξ) x).trans (norm_expChar ξ x).le)
  let g : Lp ℂ 2 μ := hφ_lp.toLp φ
  have h_int : ∀ η : EuclideanSpace ℝ (Fin 2), ∫ x, ⟪expChar η x, (g : _ → ℂ) x⟫_ℂ ∂μ =
      (F.ncard : ℂ)⁻¹ * expChar (ξ - η) (zLatticeVec f₀) * fourierMeasure ν (ξ - η) := fun η ↦ by
    have hcongr : ∫ x, ⟪expChar η x, (g : _ → ℂ) x⟫_ℂ ∂μ =
        ∫ x, Q₀.indicator (expChar (ξ - η)) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hφ_lp.coeFn_toLp] with x hx; rw [hx]; dsimp only [φ]
      by_cases hxQ : x ∈ Q₀
      · rw [Set.indicator_of_mem hxQ, Set.indicator_of_mem hxQ, RCLike.inner_apply,
          ← Complex.star_def, ← expChar_sub_left]
      · simp [hxQ]
    rw [hcongr, integral_indicator hQ₀_meas]; dsimp only [μ]
    rw [Measure.restrict_smul, Measure.restrict_restrict hQ₀_meas,
      Set.inter_eq_self_of_subset_left hQ₀_sub, integral_smul_measure, Complex.real_smul,
      volume_cubeLift hF, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv,
      Complex.ofReal_natCast, ← fourierMeasure_def, fourierMeasure_restrict_vadd_unitCubeIco,
      ← mul_assoc]
  have hgg : (⟪g, g⟫_ℂ).re = (F.ncard : ℝ)⁻¹ := by
    have h1 : ⟪g, g⟫_ℂ = ∫ x, ⟪expChar ξ x, (g : _ → ℂ) x⟫_ℂ ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hφ_lp.coeFn_toLp] with x hx; rw [hx]; dsimp only [φ]
      by_cases hxQ : x ∈ Q₀ <;> simp [hxQ]
    rw [h1, h_int ξ, sub_self, expChar_zero_left, fourierMeasure_zero, Measure.real_def,
      Measure.restrict_apply_univ, volume_unitCubeIco, ENNReal.toReal_one, Complex.ofReal_one,
      mul_one, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hterm : ∀ l : Γ, (⟪g, b l⟫_ℂ * ⟪b l, g⟫_ℂ).re =
      (F.ncard : ℝ)⁻¹ ^ 2 * ‖fourierMeasure ν (ξ - l.1)‖ ^ 2 := fun l ↦ by
    rw [hb l, ← inner_conj_symm g (expCharLp μ l.1), mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hinner : ⟪expCharLp μ l.1, g⟫_ℂ = ∫ x, ⟪expChar l.1 x, (g : _ → ℂ) x⟫_ℂ ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [expCharLp_ae_eq μ l.1] with x hx; rw [hx]
    rw [hinner, h_int l.1, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_expChar,
      mul_one, mul_pow]
  have hparseval := Complex.reCLM.hasSum (b.hasSum_inner_mul_inner g g)
  simp only [Complex.reCLM_apply, hterm, hgg] at hparseval
  have hscaled := hparseval.mul_left ((F.ncard : ℝ) ^ 2)
  rw [sq, mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one, ← sq] at hscaled
  exact hscaled.congr_fun fun l ↦ by
    rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hm_pos.ne'), one_mul]
private lemma cube_slice_finite_and_ncard_le
    {F : Set (Fin 2 → ℤ)} {Γ : Set (EuclideanSpace ℝ (Fin 2))} (hF : F.Finite) (hFne : F.Nonempty)
    (hΓ : MeasureTheory.IsSpectralPair ((volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)) Γ)
    (n : Fin 2 → ℤ) : let S := Γ ∩ (zLatticeVec n +ᵥ unitCubeIco 2)
    S.Finite ∧ S.ncard ≤ F.ncard ∧ (S.ncard = F.ncard → IsSpectralZ2 F) := by
  classical
  intro S; let μ := (volume (cubeLift F))⁻¹ • volume.restrict (cubeLift F)
  have : IsProbabilityMeasure μ := hΓ.isProbabilityMeasure; let _ : Fintype F := hF.fintype
  have hcardF : Fintype.card F = F.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hm_ne : (F.ncard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ((Set.ncard_pos hF).mpr hFne).ne'
  have hinj : Set.InjOn projTorus S := by
    intro l₁ hl₁ l₂ hl₂ hp; let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    obtain ⟨_, u₁, hu₁, rfl⟩ := hl₁; obtain ⟨_, u₂, hu₂, rfl⟩ := hl₂
    have hsh : ∀ u, projTorus (zLatticeVec n + u) = projTorus u := fun u ↦ by
      rw [add_comm, projTorus_add_zLatticeVec]
    have hpu : projTorus u₁ = projTorus u₂ := (hsh u₁).symm.trans (hp.trans (hsh u₂))
    have hu_eq : u₁ = u₂ := by
      ext i; obtain ⟨h10, h11⟩ := mem_unitCubeIco_iff.mp hu₁ i
      obtain ⟨h20, h21⟩ := mem_unitCubeIco_iff.mp hu₂ i
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨h10, by linarith⟩
        ⟨h20, by linarith⟩).mp (congrFun hpu i)
    rw [hu_eq]
  have horth_S : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ →
      ∑ᶠ f ∈ F, UnitAddTorus.mFourier f (projTorus l₂ - projTorus l₁) = 0 := by
    intro l₁ hl₁ l₂ hl₂ hne; obtain ⟨hl₁Λ, u₁, hu₁, rfl⟩ := hl₁; obtain ⟨hl₂Λ, u₂, hu₂, rfl⟩ := hl₂
    have h0 := (orthonormal_expCharLp_iff μ Γ).mp hΓ.orthonormal _ hl₁Λ _ hl₂Λ hne
    dsimp only [μ] at h0; rw [fourierMeasure_normalized_cubeLift hF] at h0
    have hIoo : ∀ i : Fin 2,
        ((zLatticeVec n + u₂) - (zLatticeVec n + u₁)) i ∈ Set.Ioo (-1 : ℝ) 1 := fun i ↦ by
      obtain ⟨h10, h11⟩ := mem_unitCubeIco_iff.mp hu₁ i
      obtain ⟨h20, h21⟩ := mem_unitCubeIco_iff.mp hu₂ i
      simp only [PiLp.sub_apply, PiLp.add_apply, Set.mem_Ioo]; exact ⟨by linarith, by linarith⟩
    have htrig0 : latticeTrigPoly F ((zLatticeVec n + u₂) - (zLatticeVec n + u₁)) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right
        (fourierMeasure_unitCubeIco_ne_zero_of_mem_Ioo hIoo))).resolve_left (inv_ne_zero hm_ne)
    rwa [latticeTrigPoly_eq_star_finsum_mFourier hF, projTorus_sub, star_eq_zero] at htrig0
  let v : S → (F → ℂ) := fun x f ↦ UnitAddTorus.mFourier f.1 (projTorus x.1)
  have hmul : ∀ x₁ x₂ : S, ∀ f : F, star (v x₁ f) * v x₂ f =
      UnitAddTorus.mFourier f.1 (projTorus x₂.1 - projTorus x₁.1) := fun x₁ x₂ f ↦ by
    simp only [v, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Complex.star_def, map_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Pi.sub_apply, fourier_apply, fourier_apply, fourier_apply, zsmul_sub, sub_eq_add_neg,
        AddCircle.toCircle_add, Circle.coe_mul, ← Circle.coe_inv_eq_conj,
        ← AddCircle.toCircle_neg, mul_comm]
  have hpair_v : ∀ x₁ x₂ : S, x₁ ≠ x₂ → ∑ f : F, star (v x₁ f) * v x₂ f = 0 := fun x₁ x₂ hne ↦ by
    simp_rw [hmul x₁ x₂]; rw [← finsum_mem_eq_sum_subtype hF
      (fun m ↦ UnitAddTorus.mFourier m (projTorus x₂.1 - projTorus x₁.1))]
    exact horth_S x₁.1 x₁.2 x₂.1 x₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hdiag_v : ∀ x : S, ∀ f : F, star (v x f) * v x f = 1 := fun x f ↦ by
    rw [hmul x x f, sub_self]; simp [UnitAddTorus.mFourier]
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']; intro s c hc x₀ hx₀
    have hsum0 : ∑ f : F, star (v x₀ f) * (∑ x ∈ s, c x • v x) f = 0 := by rw [hc]; simp
    have hexp : (∑ f : F, star (v x₀ f) * (∑ x ∈ s, c x • v x) f) =
        ∑ x ∈ s, c x * ∑ f : F, star (v x₀ f) * v x f := by
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, Finset.sum_eq_single x₀ (fun x _ hne ↦ by rw [hpair_v x₀ x hne.symm, mul_zero])
      (fun hnot ↦ (hnot hx₀).elim)] at hsum0
    simp_rw [hdiag_v x₀, Finset.sum_const, Finset.card_univ, hcardF, nsmul_eq_mul, mul_one] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_right hm_ne
  have : Finite S := hli.finite; have hSfin : S.Finite := Set.toFinite S; let _ := hSfin.fintype
  have hcardS : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hle : S.ncard ≤ F.ncard := by
    simpa [Module.finrank_fintype_fun_eq_card, hcardS, hcardF] using hli.fintype_card_le_finrank
  refine ⟨hSfin, hle, fun heq_card ↦ isSpectralZ2_iff.mpr ⟨projTorus '' S, ?_⟩⟩
  rw [isZ2Spectrum_iff_ncard_and_finsum_eq_zero]
  refine ⟨hF, hSfin.image projTorus, hinj.ncard_image.trans heq_card, ?_⟩
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne; exact horth_S l₁ hl₁ l₂ hl₂ (hne ∘ congrArg _)
private lemma box_volume_and_setLIntegral_unitSincSq_prod (N : ℕ) (l : EuclideanSpace ℝ (Fin 2)) :
    volume {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i, ξ i ∈ Set.Ico (0 : ℝ) (N : ℝ)} =
      ENNReal.ofReal ((N : ℝ) ^ 2) ∧
    (∫⁻ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i, ξ i ∈ Set.Ico (0 : ℝ) (N : ℝ)},
      ENNReal.ofReal (‖fourierMeasure (volume.restrict (unitCubeIco 2)) (ξ - l)‖ ^ 2)) =
    (∫⁻ t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (unitSincSq (t - l 0))) *
      (∫⁻ t in Set.Ico (0 : ℝ) (N : ℝ), ENNReal.ofReal (unitSincSq (t - l 1))) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let I : Set ℝ := Set.Ico (0 : ℝ) (N : ℝ)
  have hpre : e ⁻¹' (I ×ˢ I) = {ξ : EuclideanSpace ℝ (Fin 2) | ∀ i, ξ i ∈ I} := by
    ext ξ; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, e,
      MeasurableEquiv.trans_apply, MeasurableEquiv.finTwoArrow_apply]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  refine ⟨by
    rw [← hpre, hmp.measure_preimage (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, sq,
      ENNReal.ofReal_mul (Nat.cast_nonneg N)], ?_⟩
  let g₀ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (unitSincSq (t - l 0))
  let g₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (unitSincSq (t - l 1))
  have hg₀ : Measurable g₀ := (continuous_unitSincSq.comp (by fun_prop)).measurable.ennreal_ofReal
  have hg₁ : Measurable g₁ := (continuous_unitSincSq.comp (by fun_prop)).measurable.ennreal_ofReal
  have hfun : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (‖fourierMeasure (volume.restrict (unitCubeIco 2)) (ξ - l)‖ ^ 2) =
        (fun p : ℝ × ℝ ↦ g₀ p.1 * g₁ p.2) (e ξ) := fun ξ ↦ by
    rw [norm_fourierMeasure_unitCubeIco_two_sq, PiLp.sub_apply, PiLp.sub_apply,
      ENNReal.ofReal_mul (unitSincSq_nonneg _)]; rfl
  simp_rw [hfun]
  rw [← hpre, hmp.setLIntegral_comp_emb e.measurableEmbedding
    (fun p : ℝ × ℝ ↦ g₀ p.1 * g₁ p.2) (e ⁻¹' (I ×ˢ I)), e.image_preimage, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_mul hg₀.aemeasurable hg₁.aemeasurable]
private lemma isSpectralZ2_of_isSpectralSet_cubeLift {F : Set (Fin 2 → ℤ)}
    (hF : F.Finite) (hFne : F.Nonempty) (hSpec : MeasureTheory.IsSpectralSet (cubeLift F)) :
    IsSpectralZ2 F := by
  classical
  obtain ⟨_, _, _, Γ, hΓ⟩ := isSpectralSet_iff.mp hSpec; by_contra hnotSpec
  have hslice : ∀ n : Fin 2 → ℤ, (Γ ∩ (zLatticeVec n +ᵥ unitCubeIco 2)).Finite ∧
      (Γ ∩ (zLatticeVec n +ᵥ unitCubeIco 2)).ncard ≤ F.ncard - 1 := fun n ↦ by
    obtain ⟨hfin, hle, heq_imp⟩ := cube_slice_finite_and_ncard_le hF hFne hΓ n
    exact ⟨hfin, Nat.le_sub_one_of_lt (lt_of_le_of_ne hle fun heq ↦ hnotSpec (heq_imp heq))⟩
  let M : ℕ := F.ncard; have hM_pos : 1 ≤ M := (Set.ncard_pos hF).mpr hFne
  let K : ℕ := 8 * M + 1; have hK : 2 ≤ K := by dsimp only [K]; omega
  let N : ℕ := 8 * M * (2 * K + 1)
  let Box : Set (EuclideanSpace ℝ (Fin 2)) := {ξ | ∀ i, ξ i ∈ Set.Ico (0 : ℝ) (N : ℝ)}
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (unitCubeIco 2)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
  have : Countable Γ := hΓ.countable.to_subtype
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      (∑' l : Γ, ENNReal.ofReal (‖fourierMeasure ν (ξ - l.1)‖ ^ 2)) = ENNReal.ofReal (M : ℝ) :=
    fun ξ ↦ by
      have hhas := hasSum_norm_fourierMeasure_unitCubeIco_sq_of_isSpectralPair hF hFne hΓ ξ
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hhas.summable, hhas.tsum_eq]
  have hint_eq : (∑' l : Γ, ∫⁻ ξ in Box, ENNReal.ofReal (‖fourierMeasure ν (ξ - l.1)‖ ^ 2)) =
      ENNReal.ofReal ((M : ℝ) * (N : ℝ) ^ 2) := by
    rw [← lintegral_tsum (f := fun (l : Γ) (ξ : EuclideanSpace ℝ (Fin 2)) ↦
        ENNReal.ofReal (‖fourierMeasure ν (ξ - l.1)‖ ^ 2)) fun l ↦
      (((continuous_fourierMeasure ν).comp (by fun_prop)).norm.pow 2
        |>.measurable.ennreal_ofReal.aemeasurable)]
    simp_rw [hpt]; rw [setLIntegral_const, (box_volume_and_setLIntegral_unitSincSq_prod N 0).1,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  let B : ℝ := (N + 2 * K + 1 : ℝ) + 2 * (N : ℝ) / ((K : ℝ) - 1)
  have hB_nn : 0 ≤ B := by
    have : (0 : ℝ) < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K from Nat.ofNat_le_cast.mpr hK]
    dsimp only [B]; positivity
  have hl_le : ∀ l : Γ, (∫⁻ ξ in Box, ENNReal.ofReal (‖fourierMeasure ν (ξ - l.1)‖ ^ 2)) ≤
      ENNReal.ofReal (bound1D N K (floorVec l.1 0) * bound1D N K (floorVec l.1 1)) := fun l ↦ by
    rw [(box_volume_and_setLIntegral_unitSincSq_prod N l.1).2,
      ENNReal.ofReal_mul (bound1D_nonneg N K _)]
    exact mul_le_mul'
      (setLIntegral_unitSincSq_le_bound1D N K hK _ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩)
      (setLIntegral_unitSincSq_le_bound1D N K hK _ ⟨Int.floor_le _, Int.lt_floor_add_one _⟩)
  have hfinset_le : ∀ u : Finset Γ,
      (∑ l ∈ u, bound1D N K (floorVec l.1 0) * bound1D N K (floorVec l.1 1)) ≤
        ((M - 1 : ℕ) : ℝ) * B ^ 2 := fun u ↦ by
    let s₀ : Finset ℤ := u.image fun l ↦ floorVec l.1 0
    let s₁ : Finset ℤ := u.image fun l ↦ floorVec l.1 1
    let π : Γ → ℤ × ℤ := fun l ↦ (floorVec l.1 0, floorVec l.1 1)
    have hmaps : ∀ l ∈ u, π l ∈ s₀ ×ˢ s₁ := fun l hl ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ p ∈ s₀ ×ˢ s₁, (∑ l ∈ u.filter (fun l ↦ π l = p),
        bound1D N K (floorVec l.1 0) * bound1D N K (floorVec l.1 1)) ≤
          ((M - 1 : ℕ) : ℝ) * (bound1D N K p.1 * bound1D N K p.2) := fun ⟨n₀, n₁⟩ _ ↦ by
      rw [Finset.sum_congr rfl fun l hl ↦ by
        obtain ⟨h0, h1⟩ := Prod.mk.inj (Finset.mem_filter.mp hl).2; rw [h0, h1],
        Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (bound1D_nonneg N K n₀) (bound1D_nonneg N K n₁))
      let n : Fin 2 → ℤ := ![n₀, n₁]; obtain ⟨hSn_fin, hSn_card⟩ := hslice n
      exact Nat.cast_le.mpr <| by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        refine (Finset.card_le_card (t := hSn_fin.toFinset) fun x hx ↦ ?_).trans
          ((Set.ncard_eq_toFinset_card _ hSn_fin).symm.trans_le hSn_card)
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h0, h1⟩ := Prod.mk.inj (Finset.mem_filter.mp hl).2
        refine hSn_fin.mem_toFinset.mpr ⟨l.2, (mem_zLatticeVec_vadd_unitCubeIco_iff n l.1).mpr ?_⟩
        ext i; fin_cases i <;> [exact h0.symm; exact h1.symm]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.sum_product, sq]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (sum_bound1D_le hK s₀) (sum_bound1D_le hK s₁)
      (Finset.sum_nonneg fun _ _ ↦ bound1D_nonneg N K _) hB_nn) (Nat.cast_nonneg _)
  have hineq : (M : ℝ) * (N : ℝ) ^ 2 ≤ ((M - 1 : ℕ) : ℝ) * B ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <| hint_eq ▸
      (tsum_le_tsum hl_le).trans (tsum_eq_iSup_sum.le.trans (iSup_le fun u ↦ by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          mul_nonneg (bound1D_nonneg N K _) (bound1D_nonneg N K _)]
        exact ENNReal.ofReal_le_ofReal (hfinset_le u)))
  let m : ℝ := (M : ℝ); let q : ℝ := 2 * (K : ℝ) + 1
  have hm1 : (1 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast hM_pos
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos (by dsimp only [q]; positivity)
  have hm_sub : ((M - 1 : ℕ) : ℝ) = m - 1 := by dsimp [m]; rw [Nat.cast_sub hM_pos, Nat.cast_one]
  have hK_sub : (K : ℝ) - 1 = 8 * m := by dsimp only [K, m]; push_cast; ring
  have hN_eq : (N : ℝ) = 8 * m * q := by dsimp only [N, m, q]; push_cast; ring
  have hB_eq : B = (8 * m + 3) * q := by
    dsimp only [B]; rw [hK_sub, hN_eq]
    field_simp [show 8 * m ≠ 0 by positivity]; dsimp only [q]; ring
  rw [hm_sub, hN_eq, hB_eq] at hineq; nlinarith [sq_nonneg (m - 1)]
/-- A nonempty finite subset $F \subset \mathbb{Z}^2$ is spectral in $\mathbb{Z}^2$ if and only if
its unit-square lift $F + [0, 1)^2$ is a spectral set in $\mathbb{R}^2$. -/
theorem isSpectralZ2_iff_isSpectralSet_cubeLift {F : Set (Fin 2 → ℤ)} (hF : F.Finite)
    (hFne : F.Nonempty) : IsSpectralZ2 F ↔ MeasureTheory.IsSpectralSet (cubeLift F) := by
  rw [isSpectralZ2_iff]
  refine ⟨fun ⟨Λ, hΛ⟩ ↦ isSpectralSet_iff.mpr ⟨measurableSet_cubeLift F,
    volume_cubeLift_pos hF hFne, volume_cubeLift_lt_top hF,
    ⟨torusPreimage Λ, isSpectralPair_cubeLift_torusPreimage hFne hΛ⟩⟩,
    fun h ↦ isSpectralZ2_iff.mp (isSpectralZ2_of_isSpectralSet_cubeLift hF hFne h)⟩
end BackwardSpectralTransference

end Papers.arxiv_2607_15632
