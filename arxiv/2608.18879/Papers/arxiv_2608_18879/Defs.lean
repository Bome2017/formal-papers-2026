module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

/-!
# Adaptive Resolution Frames: Partitions and Frame Predicates

Index partitions, weighted Bessel families, adaptive resolution frames (`AR`-frames), tight and
Parseval `AR`-frames, and reduction to classical Hilbert frames, inside
`namespace Papers.«arxiv-2608.18879»`.

## Main declarations

- **Index partitions**: `Papers.«arxiv-2608.18879».IsIndexPartition`,
  `Papers.«arxiv-2608.18879».IsIndexPartition.existsUnique_mem`,
  `Papers.«arxiv-2608.18879».IsIndexPartition.sigmaEquiv`,
  `Papers.«arxiv-2608.18879».IsIndexPartition.summable_iff_iterated`,
  `Papers.«arxiv-2608.18879».IsIndexPartition.tsum_eq_iterated`,
  `Papers.«arxiv-2608.18879».singleLevelPartition`,
  `Papers.«arxiv-2608.18879».isIndexPartition_singleLevelPartition`.
- **Weighted Bessel families and `AR`-frames**:
  `Papers.«arxiv-2608.18879».IsWeightedBesselWithBound`,
  `Papers.«arxiv-2608.18879».IsWeightedBessel`,
  `Papers.«arxiv-2608.18879».isWeightedBesselWithBound_iff_isBesselFamily_sqrt_smul`,
  `Papers.«arxiv-2608.18879».IsARFrameWithBounds`, `Papers.«arxiv-2608.18879».IsARFrame`,
  `Papers.«arxiv-2608.18879».IsTightARFrameWithBound`,
  `Papers.«arxiv-2608.18879».IsTightARFrame`,
  `Papers.«arxiv-2608.18879».IsParsevalARFrame`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_iff_isHilbertFrame_sqrt_smul`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_singleLevel_one_iff_isHilbertFrame`.

## Source correspondence

Corresponds to Section 1 (`\label{Sec1}`, lines 196--231) of `AR-Frames.tex`
(`arXiv:2608.18879v1`):
- `\label{def.1}` & `\label{form1}` (lines 202--224): `IsARFrameWithBounds`, `IsARFrame`,
  `IsTightARFrameWithBound`, `IsTightARFrame`, `IsParsevalARFrame`.
- Remark 1.2(ii) (lines 224--231): `singleLevelPartition`,
  `isARFrameWithBounds_singleLevel_one_iff_isHilbertFrame`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

/-! ### 1. Index Partitions and Nonnegative Iterated Series -/

section IndexPartition

variable {ι : Type*} {I_part : ℕ → Set ι}

/-- A sequence `I_part : ℕ → Set ι` partitions `ι` into pairwise disjoint resolution levels. -/
def IsIndexPartition (I_part : ℕ → Set ι) : Prop :=
  Pairwise (Disjoint on I_part) ∧ (⋃ k : ℕ, I_part k) = Set.univ

/-- Definitional equation for `IsIndexPartition`. -/
theorem isIndexPartition_def (I_part : ℕ → Set ι) :
    IsIndexPartition I_part =
      (Pairwise (Disjoint on I_part) ∧ (⋃ k : ℕ, I_part k) = Set.univ) := by
  rfl

@[simp, grind =] theorem isIndexPartition_iff :
    IsIndexPartition I_part ↔ Pairwise (Disjoint on I_part) ∧ (⋃ k : ℕ, I_part k) = Set.univ := by
  rfl

/-- Every index `i : ι` belongs to a unique resolution level `k : ℕ` of an index partition. -/
theorem IsIndexPartition.existsUnique_mem (hI : IsIndexPartition I_part) (i : ι) :
    ∃! k : ℕ, i ∈ I_part k := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hI.2.symm ▸ Set.mem_univ i)
  exact ⟨k, hk, fun j hj ↦ by by_contra hjk; exact Set.disjoint_left.mp (hI.1 hjk) hj hk⟩

/-- Canonical bijection `(Σ k : ℕ, ↥(I_part k)) ≃ ι` induced by an index partition `I_part`. -/
def IsIndexPartition.sigmaEquiv (hI : IsIndexPartition I_part) :
    (Σ k : ℕ, ↥(I_part k)) ≃ ι :=
  Set.sigmaEquiv I_part hI.existsUnique_mem

/-- Definitional equation for `IsIndexPartition.sigmaEquiv`. -/
theorem IsIndexPartition.sigmaEquiv_def (hI : IsIndexPartition I_part) :
    hI.sigmaEquiv = Set.sigmaEquiv I_part hI.existsUnique_mem := by
  rfl

@[simp, grind =] theorem IsIndexPartition.sigmaEquiv_apply (hI : IsIndexPartition I_part)
    (p : Σ k : ℕ, ↥(I_part k)) : hI.sigmaEquiv p = p.2.1 := by
  rfl

/-- Nonnegative Fubini characterization of summability across an index partition `I_part`. -/
theorem IsIndexPartition.summable_iff_iterated (hI : IsIndexPartition I_part) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) : Summable g ↔ (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ g i)) ∧
      Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), g i) :=
  summable_partition hg hI.existsUnique_mem

/-- Iterated sum identity `(∑' k, ∑' i : I_part k, g i) = ∑' i, g i` across an index partition. -/
theorem IsIndexPartition.tsum_eq_iterated {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hI : IsIndexPartition I_part) {g : ι → E} (hg : Summable g) :
    (∑' k : ℕ, ∑' i : ↥(I_part k), g i) = ∑' i : ι, g i :=
  (hI.sigmaEquiv.summable_iff.mpr hg).tsum_sigma.symm.trans (hI.sigmaEquiv.tsum_eq g)

/-- Single-level partition concentrating `ι` at level `0` and `∅` at higher levels. -/
def singleLevelPartition (ι : Type*) : ℕ → Set ι
  | 0 => Set.univ
  | _ + 1 => ∅

/-- Definitional equation for `singleLevelPartition`. -/
theorem singleLevelPartition_def (ι : Type*) (k : ℕ) :
    singleLevelPartition ι k = match k with | 0 => Set.univ | _ + 1 => ∅ := by
  rfl

@[simp, grind =] theorem singleLevelPartition_zero (ι : Type*) :
    singleLevelPartition ι 0 = Set.univ := by
  rfl

@[simp, grind =] theorem singleLevelPartition_succ (ι : Type*) (k : ℕ) :
    singleLevelPartition ι (k + 1) = ∅ := by
  rfl

/-- `singleLevelPartition ι` is a valid index partition of `ι`. -/
theorem isIndexPartition_singleLevelPartition (ι : Type*) :
    IsIndexPartition (singleLevelPartition ι) := by
  refine ⟨fun j k hjk ↦ ?_, Set.eq_univ_iff_forall.mpr fun i ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩⟩
  dsimp only [Function.onFun]
  rcases j with _ | j <;> rcases k with _ | k <;> simp at hjk ⊢

end IndexPartition

/-! ### 2. Weighted Bessel Families and Adaptive Resolution Frames -/

section WeightedBesselAndARFrame

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {f : ι → H} {w : ι → ℝ} {I_part : ℕ → Set ι} {A B : ℝ}

private lemma norm_sqrt_mul_inner_sq {r : ℝ} (hr : 0 ≤ r) (v x : H) :
    ‖(Real.sqrt r : 𝕜) * ⟪v, x⟫_𝕜‖ ^ 2 = r * ‖⟪v, x⟫_𝕜‖ ^ 2 := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr]

private lemma norm_inner_sqrt_smul_sq {r : ℝ} (hr : 0 ≤ r) (v x : H) :
    ‖⟪(Real.sqrt r : 𝕜) • v, x⟫_𝕜‖ ^ 2 = r * ‖⟪v, x⟫_𝕜‖ ^ 2 := by
  rw [inner_smul_left, RCLike.conj_ofReal, norm_sqrt_mul_inner_sq hr]

variable (𝕜) in
/-- Weighted `B`-Bessel predicate for `f : ι → H` with positive weights `w : ι → ℝ`. -/
def IsWeightedBesselWithBound (f : ι → H) (w : ι → ℝ) (B : ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ 0 ≤ B ∧ ∀ x : H,
    Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsWeightedBesselWithBound`. -/
theorem isWeightedBesselWithBound_def (f : ι → H) (w : ι → ℝ) (B : ℝ) :
    IsWeightedBesselWithBound 𝕜 f w B = ((∀ i, 0 < w i) ∧ 0 ≤ B ∧ ∀ x : H,
      Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by
  rfl

@[simp, grind =] theorem isWeightedBesselWithBound_iff :
    IsWeightedBesselWithBound 𝕜 f w B ↔ (∀ i, 0 < w i) ∧ 0 ≤ B ∧ ∀ x : H,
      Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  rfl

/-- Positivity of weights `w i` for a weighted Bessel family. -/
theorem IsWeightedBesselWithBound.pos_weight (hf : IsWeightedBesselWithBound 𝕜 f w B) (i : ι) :
    0 < w i := hf.1 i

/-- Nonnegativity of the Bessel bound `B` for a weighted Bessel family. -/
theorem IsWeightedBesselWithBound.nonneg (hf : IsWeightedBesselWithBound 𝕜 f w B) : 0 ≤ B := hf.2.1

/-- Summability of `i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2` for a weighted Bessel family. -/
theorem IsWeightedBesselWithBound.summable (hf : IsWeightedBesselWithBound 𝕜 f w B) (x : H) :
    Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) := (hf.2.2 x).1

/-- Upper bound `(∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2` for a weighted Bessel family. -/
theorem IsWeightedBesselWithBound.tsum_le (hf : IsWeightedBesselWithBound 𝕜 f w B) (x : H) :
    (∑' i, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := (hf.2.2 x).2

/-- Equivalence between `IsWeightedBesselWithBound 𝕜 f w B` and positivity of `w` together with
`IsBesselFamily 𝕜 (fun i ↦ (√(w i) : 𝕜) • f i) B`. -/
theorem isWeightedBesselWithBound_iff_isBesselFamily_sqrt_smul :
    IsWeightedBesselWithBound 𝕜 f w B ↔
      (∀ i, 0 < w i) ∧ IsBesselFamily 𝕜 (fun i ↦ (Real.sqrt (w i) : 𝕜) • f i) B := by
  rw [isWeightedBesselWithBound_iff, isBesselFamily_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  have heq : (fun i ↦ ‖⟪(Real.sqrt (w i) : 𝕜) • f i, x⟫_𝕜‖ ^ 2) =
      fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
    funext fun i ↦ norm_inner_sqrt_smul_sq (hw i).le (f i) x
  rw [heq]

/-- Every weighted `B`-Bessel family induces an unweighted `B`-Bessel family by `√w`-scaling. -/
theorem IsWeightedBesselWithBound.isBesselFamily_sqrt_smul
    (hf : IsWeightedBesselWithBound 𝕜 f w B) :
    IsBesselFamily 𝕜 (fun i ↦ (Real.sqrt (w i) : 𝕜) • f i) B :=
  (isWeightedBesselWithBound_iff_isBesselFamily_sqrt_smul.mp hf).2

/-- Membership of `i ↦ (√(w i) : 𝕜) * ⟪f i, x⟫_𝕜` in `ℓ²(ι, 𝕜)` for a weighted `B`-Bessel family.
-/
theorem IsWeightedBesselWithBound.memℓp (hf : IsWeightedBesselWithBound 𝕜 f w B) (x : H) :
    Memℓp (fun i ↦ (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_; rw [h2]; simp_rw [Real.rpow_two, norm_sqrt_mul_inner_sq (hf.pos_weight _).le]
  exact hf.summable x

variable (𝕜) in
/-- Existential weighted Bessel predicate asserting `IsWeightedBesselWithBound` for some `B`. -/
def IsWeightedBessel (f : ι → H) (w : ι → ℝ) : Prop :=
  ∃ B : ℝ, IsWeightedBesselWithBound 𝕜 f w B

variable (𝕜) in
/-- Definitional equation for `IsWeightedBessel`. -/
theorem isWeightedBessel_def (f : ι → H) (w : ι → ℝ) :
    IsWeightedBessel 𝕜 f w = ∃ B : ℝ, IsWeightedBesselWithBound 𝕜 f w B := by
  rfl

@[simp, grind =] theorem isWeightedBessel_iff :
    IsWeightedBessel 𝕜 f w ↔ ∃ B : ℝ, IsWeightedBesselWithBound 𝕜 f w B := by
  rfl

/-- Forget the explicit bound `B` of a weighted Bessel family. -/
theorem IsWeightedBesselWithBound.isWeightedBessel (hf : IsWeightedBesselWithBound 𝕜 f w B) :
    IsWeightedBessel 𝕜 f w := ⟨B, hf⟩

/-- Positivity of weights `w i` for a weighted Bessel family. -/
theorem IsWeightedBessel.pos_weight (hf : IsWeightedBessel 𝕜 f w) (i : ι) : 0 < w i :=
  let ⟨_, hB⟩ := hf; hB.pos_weight i

/-- Summability of `i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2` for a weighted Bessel family. -/
theorem IsWeightedBessel.summable (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) :=
  let ⟨_, hB⟩ := hf; hB.summable x

/-- Membership of `i ↦ (√(w i) : 𝕜) * ⟪f i, x⟫_𝕜` in `ℓ²(ι, 𝕜)` for a weighted Bessel family. -/
theorem IsWeightedBessel.memℓp (hf : IsWeightedBessel 𝕜 f w) (x : H) :
    Memℓp (fun i ↦ (Real.sqrt (w i) : 𝕜) * ⟪f i, x⟫_𝕜) 2 :=
  let ⟨_, hB⟩ := hf; hB.memℓp x

variable (𝕜) in
/-- An adaptive resolution frame (`AR`-frame) over `𝕜` with positive weights `w`, index partition
`I_part`, and positive bounds `A, B > 0`. -/
def IsARFrameWithBounds (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) (A B : ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ 0 < B ∧ ∀ x : H,
    (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
    Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
    A * ‖x‖ ^ 2 ≤ (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
    (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsARFrameWithBounds`. -/
theorem isARFrameWithBounds_def (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) (A B : ℝ) :
    IsARFrameWithBounds 𝕜 f w I_part A B =
      ((∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ 0 < B ∧ ∀ x : H,
        (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
        Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := by
  rfl

@[simp, grind =] theorem isARFrameWithBounds_iff :
    IsARFrameWithBounds 𝕜 f w I_part A B ↔
      (∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ 0 < B ∧ ∀ x : H,
        (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
        Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := by
  rfl

/-- Positivity of weights `w i` for an `AR`-frame. -/
theorem IsARFrameWithBounds.pos_weight (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (i : ι) :
    0 < w i := hf.1 i

/-- Underlying index partition of an `AR`-frame. -/
theorem IsARFrameWithBounds.isIndexPartition (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    IsIndexPartition I_part := hf.2.1

/-- Positivity of the lower `AR`-frame bound `A`. -/
theorem IsARFrameWithBounds.lower_pos (hf : IsARFrameWithBounds 𝕜 f w I_part A B) : 0 < A :=
  hf.2.2.1

/-- Positivity of the upper `AR`-frame bound `B`. -/
theorem IsARFrameWithBounds.upper_pos (hf : IsARFrameWithBounds 𝕜 f w I_part A B) : 0 < B :=
  hf.2.2.2.1

/-- On a nontrivial Hilbert space, the frame bounds of an `AR`-frame satisfy `A ≤ B`. -/
theorem IsARFrameWithBounds.le_of_nontrivial [Nontrivial H]
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) : A ≤ B := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact le_of_mul_le_mul_right ((hf.2.2.2.2 x).2.2.1.trans (hf.2.2.2.2 x).2.2.2)
    (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- Unconditional summability of `i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2` over `ι`. -/
theorem IsARFrameWithBounds.summable_total (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) :=
  (hf.isIndexPartition.summable_iff_iterated
    (fun i ↦ mul_nonneg (hf.pos_weight i).le (sq_nonneg _))).mpr
    ⟨(hf.2.2.2.2 x).1, (hf.2.2.2.2 x).2.1⟩

/-- Equality between the iterated multi-level energy and the unconditional `tsum` over `ι`. -/
theorem IsARFrameWithBounds.iterated_tsum_eq_tsum (hf : IsARFrameWithBounds 𝕜 f w I_part A B)
    (x : H) : (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) =
      ∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
  hf.isIndexPartition.tsum_eq_iterated (hf.summable_total x)

/-- Lower `AR`-frame inequality over the full index set `ι`. -/
theorem IsARFrameWithBounds.lower_le_tsum (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    A * ‖x‖ ^ 2 ≤ ∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
  hf.iterated_tsum_eq_tsum x ▸ (hf.2.2.2.2 x).2.2.1

/-- Upper `AR`-frame inequality over the full index set `ι`. -/
theorem IsARFrameWithBounds.tsum_le_upper (hf : IsARFrameWithBounds 𝕜 f w I_part A B) (x : H) :
    (∑' i : ι, w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
  hf.iterated_tsum_eq_tsum x ▸ (hf.2.2.2.2 x).2.2.2

/-- Every `(A, B)`-`AR`-frame is a weighted `B`-Bessel family. -/
theorem IsARFrameWithBounds.isWeightedBesselWithBound
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) : IsWeightedBesselWithBound 𝕜 f w B :=
  ⟨hf.pos_weight, hf.upper_pos.le, fun x ↦ ⟨hf.summable_total x, hf.tsum_le_upper x⟩⟩

/-- Every `(A, B)`-`AR`-frame is a weighted Bessel family. -/
theorem IsARFrameWithBounds.isWeightedBessel (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    IsWeightedBessel 𝕜 f w := hf.isWeightedBesselWithBound.isWeightedBessel

/-- An `AR`-frame is total in `H`: any vector orthogonal to all frame elements vanishes. -/
theorem IsARFrameWithBounds.eq_zero_of_forall_inner_eq_zero
    (hf : IsARFrameWithBounds 𝕜 f w I_part A B) {x : H} (hx : ∀ i, ⟪f i, x⟫_𝕜 = 0) : x = 0 := by
  have hle := hf.lower_le_tsum x
  simp only [hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    tsum_zero] at hle
  exact norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hf.lower_pos) (sq_nonneg _)))

/-- Under `A ≤ B`, `(f, w, I_part)` is an `(A, B)`-`AR`-frame iff `w > 0`, `I_part` partitions
`ι`, and `i ↦ (√(w i) : 𝕜) • f i` is a classical `(A, B)`-Hilbert frame. -/
theorem isARFrameWithBounds_iff_isHilbertFrame_sqrt_smul (hAB : A ≤ B) :
    IsARFrameWithBounds 𝕜 f w I_part A B ↔ (∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧
      IsHilbertFrame 𝕜 (fun i ↦ (Real.sqrt (w i) : 𝕜) • f i) A B := by
  rw [isARFrameWithBounds_iff, isHilbertFrame_iff]
  refine and_congr_right fun hw ↦ and_congr_right fun hI ↦
    ⟨fun ⟨hA, _, hx⟩ ↦ ⟨hA, hAB, fun x ↦ ?_⟩, fun ⟨hA, _, hx⟩ ↦ ⟨hA, hA.trans_le hAB, fun x ↦ ?_⟩⟩
  · have hsum : Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) :=
      (hI.summable_iff_iterated (fun i ↦ mul_nonneg (hw i).le (sq_nonneg _))).mpr
        ⟨(hx x).1, (hx x).2.1⟩
    have heq : (fun i ↦ ‖⟪(Real.sqrt (w i) : 𝕜) • f i, x⟫_𝕜‖ ^ 2) =
        fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
      funext fun i ↦ norm_inner_sqrt_smul_sq (hw i).le (f i) x
    rw [heq, ← hI.tsum_eq_iterated hsum]
    exact ⟨hsum, (hx x).2.2⟩
  · have heq : (fun i ↦ ‖⟪(Real.sqrt (w i) : 𝕜) • f i, x⟫_𝕜‖ ^ 2) =
        fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2 :=
      funext fun i ↦ norm_inner_sqrt_smul_sq (hw i).le (f i) x
    have hsum : Summable (fun i ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) := heq ▸ (hx x).1
    have hiter := (hI.summable_iff_iterated (fun i ↦ mul_nonneg (hw i).le (sq_nonneg _))).mp hsum
    rw [hI.tsum_eq_iterated hsum, ← heq]; exact ⟨hiter.1, hiter.2, (hx x).2⟩

/-- With unit weights and `singleLevelPartition ι`, an `(A, B)`-`AR`-frame (with `A ≤ B`) reduces
to a classical `(A, B)`-Hilbert frame. -/
theorem isARFrameWithBounds_singleLevel_one_iff_isHilbertFrame (hAB : A ≤ B) :
    IsARFrameWithBounds 𝕜 f (fun _ ↦ 1) (singleLevelPartition ι) A B ↔
      IsHilbertFrame 𝕜 f A B := by
  rw [isARFrameWithBounds_iff_isHilbertFrame_sqrt_smul hAB]
  exact ⟨fun h ↦ by simpa using h.2.2,
    fun hf ↦ ⟨fun _ ↦ zero_lt_one, isIndexPartition_singleLevelPartition ι, by simpa using hf⟩⟩

variable (𝕜) in
/-- Existential `AR`-frame predicate asserting `IsARFrameWithBounds` for some `A, B`. -/
def IsARFrame (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) : Prop :=
  ∃ A B : ℝ, IsARFrameWithBounds 𝕜 f w I_part A B

variable (𝕜) in
/-- Definitional equation for `IsARFrame`. -/
theorem isARFrame_def (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) :
    IsARFrame 𝕜 f w I_part = ∃ A B : ℝ, IsARFrameWithBounds 𝕜 f w I_part A B := by
  rfl

@[simp, grind =] theorem isARFrame_iff :
    IsARFrame 𝕜 f w I_part ↔ ∃ A B : ℝ, IsARFrameWithBounds 𝕜 f w I_part A B := by
  rfl

/-- Forget the explicit bounds `A, B` of an `AR`-frame. -/
theorem IsARFrameWithBounds.isARFrame (hf : IsARFrameWithBounds 𝕜 f w I_part A B) :
    IsARFrame 𝕜 f w I_part := ⟨A, B, hf⟩

variable (𝕜) in
/-- An `A`-tight `AR`-frame has exact multi-level weighted energy `A * ‖x‖ ^ 2` with `A > 0`. -/
def IsTightARFrameWithBound (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) (A : ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ ∀ x : H,
    (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
    Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
    (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsTightARFrameWithBound`. -/
theorem isTightARFrameWithBound_def (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) (A : ℝ) :
    IsTightARFrameWithBound 𝕜 f w I_part A =
      ((∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ ∀ x : H,
        (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
        Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2) := by
  rfl

@[simp, grind =] theorem isTightARFrameWithBound_iff :
    IsTightARFrameWithBound 𝕜 f w I_part A ↔
      (∀ i, 0 < w i) ∧ IsIndexPartition I_part ∧ 0 < A ∧ ∀ x : H,
        (∀ k : ℕ, Summable (fun i : ↥(I_part k) ↦ w i * ‖⟪f i, x⟫_𝕜‖ ^ 2)) ∧
        Summable (fun k : ℕ ↦ ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) ∧
        (∑' k : ℕ, ∑' i : ↥(I_part k), w i * ‖⟪f i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := by
  rfl

/-- An `A`-tight `AR`-frame is equivalently an `(A, A)`-`AR`-frame. -/
theorem isTightARFrameWithBound_iff_isARFrameWithBounds_self :
    IsTightARFrameWithBound 𝕜 f w I_part A ↔ IsARFrameWithBounds 𝕜 f w I_part A A := by
  rw [isTightARFrameWithBound_iff, isARFrameWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hA, hx⟩ ↦ ⟨hA, hA, fun x ↦ ⟨(hx x).1, (hx x).2.1, (hx x).2.2.ge, (hx x).2.2.le⟩⟩,
      fun ⟨hA, _, hx⟩ ↦ ⟨hA, fun x ↦
        ⟨(hx x).1, (hx x).2.1, le_antisymm (hx x).2.2.2 (hx x).2.2.1⟩⟩⟩

variable (𝕜) in
/-- Existential tight `AR`-frame predicate asserting `IsTightARFrameWithBound` for some `A > 0`. -/
def IsTightARFrame (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) : Prop :=
  ∃ A : ℝ, IsTightARFrameWithBound 𝕜 f w I_part A

variable (𝕜) in
/-- Definitional equation for `IsTightARFrame`. -/
theorem isTightARFrame_def (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) :
    IsTightARFrame 𝕜 f w I_part = ∃ A : ℝ, IsTightARFrameWithBound 𝕜 f w I_part A := by
  rfl

@[simp, grind =] theorem isTightARFrame_iff :
    IsTightARFrame 𝕜 f w I_part ↔ ∃ A : ℝ, IsTightARFrameWithBound 𝕜 f w I_part A := by
  rfl

variable (𝕜) in
/-- A Parseval `AR`-frame is a `1`-tight adaptive resolution frame. -/
def IsParsevalARFrame (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) : Prop :=
  IsTightARFrameWithBound 𝕜 f w I_part 1

variable (𝕜) in
/-- Definitional equation for `IsParsevalARFrame`. -/
theorem isParsevalARFrame_def (f : ι → H) (w : ι → ℝ) (I_part : ℕ → Set ι) :
    IsParsevalARFrame 𝕜 f w I_part = IsTightARFrameWithBound 𝕜 f w I_part 1 := by
  rfl

@[simp, grind =] theorem isParsevalARFrame_iff :
    IsParsevalARFrame 𝕜 f w I_part ↔ IsTightARFrameWithBound 𝕜 f w I_part 1 := by
  rfl

end WeightedBesselAndARFrame

end Papers.arxiv_2608_18879
