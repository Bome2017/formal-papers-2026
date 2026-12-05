module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BaireRegularity
public import PaperLib.MeasureTheory.Measure.RadonDecomposition

import PaperLib.Topology.Compactification.Realcompact

/-!
# Zero-Sigma ($Z_\sigma$) Sets and Universal Baire Zero-Set Regularity

Establishes the $Z_\sigma$ hierarchy and universal zero-set regularity of finite Baire measures on
arbitrary topological spaces, used throughout David Preiss's note *"A note on Rainwater's Theorem"*
(`arXiv:2609.36306`, Section 1 and the concluding remark on $Z_\sigma$ sets):

- $Z_\sigma$ sets (`IsZSigma`), defined as countable unions of zero sets
  `TopologicalSpace.zeroSets`.
- Universal zero-set regularity (`isZeroSetRegularBaireMeasure_of_isFiniteMeasure`) for
  every finite Baire measure on an arbitrary topological space, proved directly via the
  $\sigma$-algebra of sandwichable sets.
- Inner $Z_\sigma$ approximation (`exists_zSigma_subset_null_diff`) for the concluding remark, and
  separation of mutually singular signed Baire measures by disjoint zero sets
  (`exists_disjoint_zeroSets_of_mutuallySingular`).

## Main declarations

- `IsZSigma`: countable union of zero sets.
- `isZeroSetRegularBaireMeasure_of_isFiniteMeasure`, `exists_zSigma_subset_null_diff`: every
  finite Baire measure on an arbitrary topological space is zero-set regular.
- `exists_disjoint_zeroSets_of_mutuallySingular`: separation of mutually singular signed Baire
  measures up to arbitrary tolerance by disjoint zero sets.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:60-65` (Preliminaries): `IsZSigma`.
- `Remark_on_Rainwaters_Theorem.tex:73-77` (Preliminaries):
  `exists_disjoint_zeroSets_of_mutuallySingular`.
- `Remark_on_Rainwaters_Theorem.tex:475-478` (Remark, zero-set regularity part):
  `exists_zSigma_subset_null_diff`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2609_36306

/-! ### 1. Zero-sigma ($Z_\sigma$) sets -/

section ZSigma

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is a $Z_\sigma$ set if it is a countable union of zero sets of
continuous real-valued functions on $X$. -/
def IsZSigma (S : Set X) : Prop :=
  ∃ Z : ℕ → Set X, (∀ n, Z n ∈ TopologicalSpace.zeroSets X) ∧ S = ⋃ n, Z n

/-- Definitional formula for `IsZSigma`. -/
theorem isZSigma_def (S : Set X) :
    IsZSigma S ↔
      ∃ Z : ℕ → Set X, (∀ n, Z n ∈ TopologicalSpace.zeroSets X) ∧ S = ⋃ n, Z n :=
  Iff.rfl

/-- Characterization of `IsZSigma`. -/
@[simp, grind =]
theorem isZSigma_iff {S : Set X} :
    IsZSigma S ↔ ∃ Z : ℕ → Set X, (∀ n, Z n ∈ TopologicalSpace.zeroSets X) ∧ S = ⋃ n, Z n :=
  Iff.rfl

/-- Every zero set is $Z_\sigma$. -/
theorem IsZSigma.of_mem_zeroSets {Z : Set X} (hZ : Z ∈ TopologicalSpace.zeroSets X) :
    IsZSigma Z :=
  ⟨fun _ ↦ Z, fun _ ↦ hZ, (iUnion_const Z).symm⟩

/-- The empty set is $Z_\sigma$. -/
theorem IsZSigma.empty : IsZSigma (∅ : Set X) :=
  IsZSigma.of_mem_zeroSets TopologicalSpace.empty_mem_zeroSets

/-- The whole space is $Z_\sigma$. -/
theorem IsZSigma.univ : IsZSigma (Set.univ : Set X) :=
  IsZSigma.of_mem_zeroSets TopologicalSpace.univ_mem_zeroSets

/-- A countable union of $Z_\sigma$ sets is $Z_\sigma$. -/
theorem IsZSigma.iUnion {ι : Type*} [Countable ι] {S : ι → Set X}
    (hS : ∀ i, IsZSigma (S i)) : IsZSigma (⋃ i, S i) := by
  classical
  by_cases hι : IsEmpty ι
  · simpa [iUnion_of_empty] using IsZSigma.empty
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    choose Z hZ_mem hZ_eq using hS
    obtain ⟨f, hf⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n ↦ Z (f n).1 (f n).2, fun n ↦ hZ_mem _ _, ?_⟩
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      rw [hZ_eq i, mem_iUnion] at hx
      obtain ⟨k, hxk⟩ := hx
      obtain ⟨n, hn⟩ := hf (i, k)
      exact ⟨n, by simpa [hn] using hxk⟩
    · rintro ⟨n, hxn⟩
      exact ⟨(f n).1, by rw [hZ_eq]; exact mem_iUnion.mpr ⟨(f n).2, hxn⟩⟩

/-- Every $Z_\sigma$ set is Baire measurable. -/
theorem IsZSigma.measurableSet_baire {S : Set X} (hS : IsZSigma S) :
    MeasurableSet[TauCeti.baire X] S := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨Z, hZ, rfl⟩ := hS
  exact MeasurableSet.iUnion fun n ↦ measurableSet_baire_of_mem_zeroSets (hZ n)

end ZSigma

/-! ### 2. Universal Baire zero-set regularity and $Z_\sigma$ inner approximation -/

section BaireRegularity

variable {X : Type*} [TopologicalSpace X]

private lemma zeroSet_approx_by_cozero {ρ : @Measure X (TauCeti.baire X)}
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] {Z : Set X}
    (hZ : Z ∈ TopologicalSpace.zeroSets X) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U ∈ TopologicalSpace.cozeroSets X, Z ⊆ U ∧ ρ (U \ Z) ≤ ε := by
  let _ : MeasurableSpace X := TauCeti.baire X
  obtain ⟨f, hf⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ
  let U : ℕ → Set X := fun n ↦ {x : X | (f x : ℝ) < 1 / ((n : ℝ) + 1)}
  have hU_coz : ∀ n, U n ∈ TopologicalSpace.cozeroSets X := fun n ↦ by
    rw [← TopologicalSpace.compl_mem_zeroSets_iff]
    have hcomp : (U n)ᶜ =
        (⟨fun x ↦ (f x : ℝ), continuous_subtype_val.comp f.continuous⟩ : C(X, ℝ)) ⁻¹'
          Set.Ici (1 / ((n : ℝ) + 1)) := by
      ext x; simp [U]
    rw [hcomp]
    exact TopologicalSpace.preimage_Ici_mem_zeroSets _ _
  have hU_sub : ∀ n, Z ⊆ U n := fun n x hx ↦ by
    rw [hf, mem_preimage, mem_singleton_iff] at hx
    have hfx : (f x : ℝ) = 0 := congrArg Subtype.val hx
    simp only [U, mem_ofPred_eq, hfx]
    positivity
  have hU_anti : Antitone U := fun m n hmn x hx ↦ by
    dsimp only [U, mem_ofPred_eq] at hx ⊢
    refine hx.trans_le (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hiInter : (⋂ n, U n \ Z) = ∅ := by
    ext x
    simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    intro h
    by_cases hxZ : x ∈ Z
    · exact (h 0).2 hxZ
    · have hpos : (0 : ℝ) < (f x : ℝ) := lt_of_le_of_ne (f x).2.1 fun h0 ↦
        hxZ (by rw [hf]; exact Subtype.ext h0.symm)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact absurd (h n).1 (not_lt.mpr hn.le)
  have hdiff_anti : Antitone (fun n ↦ U n \ Z) := fun m n hmn ↦
    sdiff_subset_sdiff_left (hU_anti hmn)
  have hmeas : ∀ n, NullMeasurableSet (U n \ Z) ρ := fun n ↦
    ((measurableSet_baire_of_mem_cozeroSets (hU_coz n)).diff
      (measurableSet_baire_of_mem_zeroSets hZ)).nullMeasurableSet
  have htend : Tendsto (fun n ↦ ρ (U n \ Z)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hmeas hdiff_anti ⟨0, measure_ne_top ρ _⟩
    rwa [hiInter, measure_empty] at h
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htend ε hε
  exact ⟨U N, hU_coz N, hU_sub N, hN N le_rfl⟩

/-- Every finite measure on `TauCeti.baire X` for an arbitrary topological space $X$ is zero-set
regular (`MeasureTheory.IsZeroSetRegularBaireMeasure`). -/
theorem isZeroSetRegularBaireMeasure_of_isFiniteMeasure
    (ρ : @Measure X (TauCeti.baire X)) [@IsFiniteMeasure X (TauCeti.baire X) ρ] :
    IsZeroSetRegularBaireMeasure ρ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  let 𝒜 : Set (Set X) :=
    {B : Set X | ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ Z ∈ TopologicalSpace.zeroSets X, ∃ U ∈ TopologicalSpace.cozeroSets X,
        Z ⊆ B ∧ B ⊆ U ∧ ρ (U \ Z) ≤ ε}
  let m𝒜 : MeasurableSpace X :=
    { MeasurableSet' := fun B ↦ B ∈ 𝒜
      measurableSet_empty := fun _ _ ↦
        ⟨∅, TopologicalSpace.empty_mem_zeroSets, ∅, TopologicalSpace.empty_mem_cozeroSets,
          Subset.rfl, Subset.rfl, by simp⟩
      measurableSet_compl := fun B hB ε hε ↦ by
        obtain ⟨Z, hZ, U, hU, hZB, hBU, hle⟩ := hB ε hε
        refine ⟨Uᶜ, TopologicalSpace.compl_mem_zeroSets_iff.mpr hU,
          Zᶜ, TopologicalSpace.compl_mem_cozeroSets_iff.mpr hZ,
          compl_subset_compl.mpr hBU, compl_subset_compl.mpr hZB, ?_⟩
        simpa only [compl_sdiff_compl] using hle
      measurableSet_iUnion := fun f hf ε hε ↦ by
        by_cases hε_top : ε = ⊤
        · subst hε_top
          exact ⟨∅, TopologicalSpace.empty_mem_zeroSets, Set.univ,
            TopologicalSpace.univ_mem_cozeroSets, empty_subset _, subset_univ _, le_top⟩
        · have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
          have hε_half : 0 < ε / 2 := ENNReal.div_pos hε.ne' h2_ne_top
          have hε_geom : ∀ n : ℕ, 0 < (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦
            ENNReal.mul_pos hε_half.ne'
              (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr h2_ne_top))
          choose Z hZ U hU hZf hfU hZU using fun n ↦ hf n _ (hε_geom n)
          have hfin : ∑' n : ℕ, ρ (U n \ Z n) ≤ ε / 2 := by
            calc ∑' n : ℕ, ρ (U n \ Z n)
                ≤ ∑' n : ℕ, (ε / 2) * (2⁻¹ : ℝ≥0∞) ^ (n + 1) := tsum_le_tsum hZU
              _ = (ε / 2) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := ENNReal.tsum_mul_left
              _ = (ε / 2) * 1 := by
                  congr 1
                  rw [ENNReal.tsum_geometric_add_one]
                  have hhalf : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
                    calc (1 : ℝ≥0∞) - 2⁻¹ = (2⁻¹ + 2⁻¹) - 2⁻¹ := by
                          rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
                      _ = 2⁻¹ := ENNReal.add_sub_cancel_right (by simp)
                  rw [hhalf, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]
              _ = ε / 2 := mul_one _
          let U_tot := ⋃ n : ℕ, U n
          let S_part : ℕ → Set X := fun N ↦ ⋃ n < N, Z n
          have hU_tot_coz : U_tot ∈ TopologicalSpace.cozeroSets X :=
            TopologicalSpace.iUnion_mem_cozeroSets hU
          have hS_part_zero : ∀ N, S_part N ∈ TopologicalSpace.zeroSets X := fun N ↦ by
            induction N with
            | zero => simpa [S_part] using TopologicalSpace.empty_mem_zeroSets
            | succ N ih =>
              have heq : S_part (N + 1) = S_part N ∪ Z N := by
                ext x
                simp only [S_part, mem_iUnion, mem_union, Nat.lt_succ_iff]
                exact ⟨fun ⟨i, hi, hxi⟩ ↦ hi.lt_or_eq.elim
                  (fun hlt ↦ Or.inl ⟨i, hlt, hxi⟩) (fun heq ↦ Or.inr (heq ▸ hxi)),
                  fun h ↦ h.elim (fun ⟨i, hi, hxi⟩ ↦ ⟨i, hi.le, hxi⟩) fun hx ↦ ⟨N, le_rfl, hx⟩⟩
              rw [heq]
              exact TopologicalSpace.union_mem_zeroSets ih (hZ N)
          have hS_mono : Monotone S_part := fun m n hmn x hx ↦ by
            rcases mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
            exact mem_iUnion₂.mpr ⟨k, hk.trans_le hmn, hxk⟩
          have hU_Z_meas : (⋃ n : ℕ, Z n) ⊆ ⋃ n : ℕ, f n := iUnion_mono hZf
          have hZ_diff_anti : Antitone (fun N ↦ (⋃ n : ℕ, Z n) \ S_part N) := fun m n hmn ↦
            sdiff_subset_sdiff Subset.rfl (hS_mono hmn)
          have hiInter_Z : (⋂ N : ℕ, (⋃ n : ℕ, Z n) \ S_part N) = ∅ := by
            ext x
            simp only [mem_iInter, Set.mem_sdiff, mem_empty_iff_false, iff_false]
            intro h
            obtain ⟨k, hxk⟩ := mem_iUnion.mp (h 0).1
            exact (h (k + 1)).2 (mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, hxk⟩)
          have hZ_union_meas : MeasurableSet[TauCeti.baire X] (⋃ n : ℕ, Z n) :=
            (IsZSigma.measurableSet_baire ⟨Z, hZ, rfl⟩)
          have hS_meas : ∀ N, MeasurableSet[TauCeti.baire X] (S_part N) := fun N ↦
            measurableSet_baire_of_mem_zeroSets (hS_part_zero N)
          have htend : Tendsto (fun N ↦ ρ ((⋃ n : ℕ, Z n) \ S_part N)) atTop (𝓝 0) := by
            have h := tendsto_measure_iInter_atTop
              (fun N ↦ (hZ_union_meas.diff (hS_meas N)).nullMeasurableSet)
              hZ_diff_anti ⟨0, measure_ne_top ρ _⟩
            rwa [hiInter_Z, measure_empty] at h
          obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp htend (ε / 2) hε_half
          have hSN_sub : S_part N ⊆ ⋃ n : ℕ, f n :=
            (iUnion₂_subset fun n _ ↦ subset_iUnion Z n).trans hU_Z_meas
          have hf_sub_U : (⋃ n : ℕ, f n) ⊆ U_tot := iUnion_mono hfU
          have hdiff_sub : U_tot \ S_part N ⊆
              (⋃ n : ℕ, U n \ Z n) ∪ ((⋃ n : ℕ, Z n) \ S_part N) := by
            intro x ⟨hxU, hxS⟩
            rcases mem_iUnion.mp hxU with ⟨n, hxn⟩
            by_cases hxz : ∃ m, x ∈ Z m
            · exact Or.inr ⟨mem_iUnion.mpr hxz, hxS⟩
            · push Not at hxz
              exact Or.inl (mem_iUnion.mpr ⟨n, hxn, hxz n⟩)
          have hbound : ρ (U_tot \ S_part N) ≤ ε := by
            calc ρ (U_tot \ S_part N)
                ≤ ρ ((⋃ n : ℕ, U n \ Z n) ∪ ((⋃ n : ℕ, Z n) \ S_part N)) :=
                  measure_mono hdiff_sub
              _ ≤ ρ (⋃ n : ℕ, U n \ Z n) + ρ ((⋃ n : ℕ, Z n) \ S_part N) :=
                  measure_union_le _ _
              _ ≤ (∑' n : ℕ, ρ (U n \ Z n)) + ε / 2 :=
                  add_le_add (measure_iUnion_le _) (hN N le_rfl)
              _ ≤ ε / 2 + ε / 2 := add_le_add hfin le_rfl
              _ = ε := ENNReal.add_halves ε
          exact ⟨S_part N, hS_part_zero N, U_tot, hU_tot_coz, hSN_sub, hf_sub_U, hbound⟩ }
  have hle : TauCeti.baire X ≤ m𝒜 := by
    rw [← generateFrom_zeroSets_eq_baire X]
    refine MeasurableSpace.generateFrom_le fun Z hZ ε hε ↦ ?_
    obtain ⟨U, hU, hZU, hle⟩ := zeroSet_approx_by_cozero (ρ := ρ) hZ hε
    exact ⟨Z, hZ, U, hU, Subset.rfl, hZU, hle⟩
  exact ⟨fun B hB ε hε ↦ hle B hB ε hε⟩

/-- For any finite Baire measure $\rho$ and any Baire set $B \subseteq X$, there is a $Z_\sigma$
set $Z \subseteq B$ such that $\rho(B \setminus Z) = 0$. -/
theorem exists_zSigma_subset_null_diff (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] {B : Set X} (hB : MeasurableSet[TauCeti.baire X] B) :
    ∃ Z : Set X, Z ⊆ B ∧ IsZSigma Z ∧ ρ (B \ Z) = 0 := by
  have hreg : IsZeroSetRegularBaireMeasure ρ := isZeroSetRegularBaireMeasure_of_isFiniteMeasure ρ
  choose Zn hZn_mem hZn_sub hZn_le using fun n : ℕ ↦
    hreg.exists_zeroSet_subset_measure_diff_le hB (ε := (2⁻¹ : ℝ≥0∞) ^ n)
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) n)
  refine ⟨⋃ n, Zn n, iUnion_subset hZn_sub, ⟨Zn, hZn_mem, rfl⟩, ?_⟩
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  obtain ⟨n, hn⟩ := ENNReal.tendsto_atTop_zero.mp htend (ε : ℝ≥0∞) (by exact_mod_cast hε)
  calc ρ (B \ ⋃ k, Zn k)
      ≤ ρ (B \ Zn n) := measure_mono (sdiff_subset_sdiff_right (subset_iUnion Zn n))
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ n := hZn_le n
    _ ≤ 0 + (ε : ℝ≥0∞) := by simpa using hn n le_rfl

/-- Any two mutually singular signed Baire measures can be separated up to arbitrary tolerance
$\delta > 0$ by disjoint zero sets. -/
theorem exists_disjoint_zeroSets_of_mutuallySingular
    {μ ν : @SignedMeasure X (TauCeti.baire X)} (hperp : μ ⟂ᵥ ν) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ Z₁ ∈ TopologicalSpace.zeroSets X, ∃ Z₂ ∈ TopologicalSpace.zeroSets X,
      Disjoint Z₁ Z₂ ∧
        @Measure.toOuterMeasure X (TauCeti.baire X)
          (@SignedMeasure.totalVariation X (TauCeti.baire X) μ) Z₁ᶜ < δ ∧
        @Measure.toOuterMeasure X (TauCeti.baire X)
          (@SignedMeasure.totalVariation X (TauCeti.baire X) ν) Z₂ᶜ < δ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [SignedMeasure.mutuallySingular_iff] at hperp
  obtain ⟨A, hA_meas, hμA, hνAc⟩ := hperp
  have hregμ := isZeroSetRegularBaireMeasure_of_isFiniteMeasure μ.totalVariation
  have hregν := isZeroSetRegularBaireMeasure_of_isFiniteMeasure ν.totalVariation
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hhalf : 0 < min (δ / 2) 1 := lt_min (ENNReal.div_pos hδ.ne' h2_ne_top) one_pos
  have hlt : min (δ / 2) 1 < δ := by
    by_cases htop : δ = ⊤
    · subst htop; simp
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hδ.ne' htop)
  obtain ⟨Z₁, hZ₁, hZ₁_sub, hZ₁_le⟩ :=
    hregμ.exists_zeroSet_subset_measure_diff_le hA_meas.compl hhalf
  obtain ⟨Z₂, hZ₂, hZ₂_sub, hZ₂_le⟩ :=
    hregν.exists_zeroSet_subset_measure_diff_le hA_meas hhalf
  have hdisj : Disjoint Z₁ Z₂ := disjoint_compl_left.mono hZ₁_sub hZ₂_sub
  refine ⟨Z₁, hZ₁, Z₂, hZ₂, hdisj, ?_, ?_⟩
  · have hcov : Z₁ᶜ ⊆ A ∪ (Aᶜ \ Z₁) := fun x hx ↦
      by_cases Or.inl (fun hxA : x ∉ A ↦ Or.inr ⟨hxA, hx⟩)
    have hμ_le : μ.totalVariation Z₁ᶜ ≤ μ.totalVariation A + μ.totalVariation (Aᶜ \ Z₁) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hμA, zero_add] at hμ_le
    exact hμ_le.trans_lt (hZ₁_le.trans_lt hlt)
  · have hcov : Z₂ᶜ ⊆ Aᶜ ∪ (A \ Z₂) := fun x hx ↦
      by_cases (fun hxA : x ∈ A ↦ Or.inr ⟨hxA, hx⟩) Or.inl
    have hν_le : ν.totalVariation Z₂ᶜ ≤ ν.totalVariation Aᶜ + ν.totalVariation (A \ Z₂) :=
      (measure_mono hcov).trans (measure_union_le _ _)
    rw [hνAc, zero_add] at hν_le
    exact hν_le.trans_lt (hZ₂_le.trans_lt hlt)

end BaireRegularity

end Papers.arxiv_2609_36306
