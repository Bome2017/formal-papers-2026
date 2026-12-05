module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2607_02832.Defs
public import Papers.arxiv_2607_02832.Encoding
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Weighted Dyadic Boundary Process and Gap Rank Estimate

This module formalizes the weighted random dyadic boundary process, deterministic coarse-block
bridges, global diagonal walk realization, dyadic subinterval lemma, and weighted gap rank
estimate from Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices*
(`arXiv:2607.02832v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_02832.DyadicIndex`, `Papers.arxiv_2607_02832.dyadicInterval`:
  dyadic subintervals `[p 2^s, (p + 1) 2^s)` of `[0, 2^J)`.
- `Papers.arxiv_2607_02832.scaleAmplitude`, `Papers.arxiv_2607_02832.DyadicSample`,
  `Papers.arxiv_2607_02832.dyadicMeasure`, `Papers.arxiv_2607_02832.dyadicVar`:
  finite uniform product probability space of independent dyadic random variables `Z_I`.
- `Papers.arxiv_2607_02832.rawHeight`, `Papers.arxiv_2607_02832.roundedHeight`,
  `Papers.arxiv_2607_02832.bridgeWalk`, `Papers.arxiv_2607_02832.globalDiagWalk`,
  `Papers.arxiv_2607_02832.realizedPath`: boundary heights, bridges, and realized path.
- `Papers.arxiv_2607_02832.exists_dyadic_subinterval_int`,
  `Papers.arxiv_2607_02832.exists_dyadicIndex_subset_Ico`.
- `Papers.arxiv_2607_02832.prob_roundedHeight_gap_eq_le`,
  `Papers.arxiv_2607_02832.exists_const_prob_roundedHeight_gap_eq_le`.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`),
  (lines 442–661), , and .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

open MeasureTheory ProbabilityTheory

/-! ### Coarse-block parameters and dyadic intervals -/

/-- Fixed even coarse-block length `T_0 = 100`. -/
def coarseBlockLen : ℕ := 100
lemma coarseBlockLen_def : coarseBlockLen = 100 := by rfl

/-- Number of coarse blocks `N = 2^J` at dyadic depth `J`. -/
def coarseBlockCount (J : ℕ) : ℕ := 2 ^ J
@[simp] lemma coarseBlockCount_apply (J : ℕ) : coarseBlockCount J = 2 ^ J := by rfl

/-- Total move count `T = N * T_0 = 2^J * 100` of the realized north-east path. -/
def totalPathLen (J : ℕ) : ℕ := coarseBlockCount J * coarseBlockLen
lemma totalPathLen_apply (J : ℕ) : totalPathLen J = coarseBlockCount J * coarseBlockLen := by rfl
lemma totalPathLen_pos (J : ℕ) : 0 < totalPathLen J := by
  rw [totalPathLen_apply, coarseBlockCount_apply, coarseBlockLen_def]; positivity

/-- Index `(s, p)` of a dyadic interval `[p 2^s, (p + 1) 2^s) ⊆ [0, 2^J)`. -/
abbrev DyadicIndex (J : ℕ) : Type := Σ s : Fin (J + 1), Fin (2 ^ (J - s.1))

/-- The dyadic coarse-index interval `I = [p 2^s, (p + 1) 2^s)` associated to `idx = (s, p)`. -/
def dyadicInterval {J : ℕ} (idx : DyadicIndex J) : Finset ℕ :=
  Finset.Ico (idx.2.1 * 2 ^ idx.1.1) ((idx.2.1 + 1) * 2 ^ idx.1.1)
lemma dyadicInterval_apply {J : ℕ} (idx : DyadicIndex J) :
    dyadicInterval idx = Finset.Ico (idx.2.1 * 2 ^ idx.1.1) ((idx.2.1 + 1) * 2 ^ idx.1.1) := by
  rfl
@[simp] lemma mem_dyadicInterval_iff {J : ℕ} {idx : DyadicIndex J} {i : ℕ} :
    i ∈ dyadicInterval idx ↔ idx.2.1 * 2 ^ idx.1.1 ≤ i ∧ i < (idx.2.1 + 1) * 2 ^ idx.1.1 := by
  simp [dyadicInterval]
@[simp] lemma card_dyadicInterval {J : ℕ} (idx : DyadicIndex J) :
    (dyadicInterval idx).card = 2 ^ idx.1.1 := by
  rw [dyadicInterval_apply, Nat.card_Ico, add_one_mul, Nat.add_sub_cancel_left]
lemma dyadicInterval_nonempty {J : ℕ} (idx : DyadicIndex J) : (dyadicInterval idx).Nonempty := by
  rw [← Finset.card_pos, card_dyadicInterval]; positivity

lemma dyadicInterval_subset_range {J : ℕ} (idx : DyadicIndex J) :
    dyadicInterval idx ⊆ Finset.range (coarseBlockCount J) := by
  intro i hi; rw [Finset.mem_range, coarseBlockCount_apply]
  calc i < (idx.2.1 + 1) * 2 ^ idx.1.1 := (mem_dyadicInterval_iff.mp hi).2
    _ ≤ 2 ^ (J - idx.1.1) * 2 ^ idx.1.1 := Nat.mul_le_mul_right _ idx.2.2
    _ = 2 ^ J := by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp idx.1.2)]

lemma dyadicInterval_injective {J : ℕ} : Function.Injective (dyadicInterval (J := J)) := by
  intro ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ heq
  have hcard : 2 ^ s₁.1 = 2 ^ s₂.1 := by simpa using congrArg Finset.card heq
  have hs : s₁ = s₂ := Fin.ext (Nat.pow_right_injective (by decide : 2 ≤ 2) hcard)
  subst hs; have hpos : 0 < 2 ^ s₁.1 := by positivity
  have hm₁ : p₁.1 * 2 ^ s₁.1 ∈ dyadicInterval ⟨s₁, p₂⟩ := by
    rw [← heq, mem_dyadicInterval_iff]; dsimp; exact ⟨le_rfl, by rw [add_one_mul]; omega⟩
  have hm₂ : p₂.1 * 2 ^ s₁.1 ∈ dyadicInterval ⟨s₁, p₁⟩ := by
    rw [heq, mem_dyadicInterval_iff]; dsimp; exact ⟨le_rfl, by rw [add_one_mul]; omega⟩
  have hp_val : p₁.1 = p₂.1 := Nat.mul_right_cancel hpos
    (le_antisymm (mem_dyadicInterval_iff.mp hm₂).1 (mem_dyadicInterval_iff.mp hm₁).1)
  exact Sigma.ext rfl (heq_of_eq (Fin.ext hp_val))

/-- The unique dyadic interval index at scale `s` containing a coarse block `i < 2^J`. -/
def dyadicCellIndex {J : ℕ} (s : Fin (J + 1)) {i : ℕ} (hi : i < 2 ^ J) : DyadicIndex J :=
  ⟨s, ⟨i / 2 ^ s.1, by
    have hpow : 2 ^ J = 2 ^ s.1 * 2 ^ (J - s.1) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp s.2)]
    exact Nat.div_lt_of_lt_mul (hpow ▸ hi)⟩⟩
@[simp] lemma dyadicCellIndex_fst {J : ℕ} (s : Fin (J + 1)) {i : ℕ} (hi : i < 2 ^ J) :
    (dyadicCellIndex s hi).1 = s := by rfl
@[simp] lemma dyadicCellIndex_snd_val {J : ℕ} (s : Fin (J + 1)) {i : ℕ} (hi : i < 2 ^ J) :
    (dyadicCellIndex s hi).2.1 = i / 2 ^ s.1 := by rfl

lemma mem_dyadicInterval_dyadicCellIndex {J : ℕ} (s : Fin (J + 1)) {i : ℕ} (hi : i < 2 ^ J) :
    i ∈ dyadicInterval (dyadicCellIndex s hi) := by
  simp only [dyadicInterval, Finset.mem_Ico, dyadicCellIndex]
  have hdiv := Nat.div_add_mod i (2 ^ s.1)
  have hmod := Nat.mod_lt i (by positivity : 0 < 2 ^ s.1)
  exact ⟨Nat.div_mul_le_self i _, by rw [add_one_mul, mul_comm]; omega⟩

lemma eq_dyadicCellIndex_iff {J : ℕ} {idx : DyadicIndex J} {s : Fin (J + 1)} {i : ℕ}
    (hi : i < 2 ^ J) : idx = dyadicCellIndex s hi ↔ idx.1 = s ∧ i ∈ dyadicInterval idx := by
  refine ⟨by rintro rfl; exact ⟨rfl, mem_dyadicInterval_dyadicCellIndex s hi⟩, ?_⟩
  rintro ⟨hs, hmem⟩; cases idx with
  | mk s' p =>
    dsimp at hs; subst hs
    rcases mem_dyadicInterval_iff.mp hmem with ⟨hlo, hhi⟩; dsimp at hlo hhi
    have hp1 : p.1 ≤ i / 2 ^ s'.1 := (Nat.le_div_iff_mul_le (by positivity)).mpr hlo
    have hp2 : i / 2 ^ s'.1 < p.1 + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [dyadicCellIndex]; omega)))

/-! ### Scale amplitude, finite uniform sample space, and dyadic random variables -/

/-- Scale amplitude `R_s = max(1, ⌈2^s / J⌉)` at dyadic depth `J` and scale `s`. -/
noncomputable def scaleAmplitude (J s : ℕ) : ℕ := max 1 (Int.ceil ((2 : ℝ) ^ s / (J : ℝ))).toNat
lemma scaleAmplitude_def (J s : ℕ) :
    scaleAmplitude J s = max 1 (Int.ceil ((2 : ℝ) ^ s / (J : ℝ))).toNat := by rfl
lemma one_le_scaleAmplitude (J s : ℕ) : 1 ≤ scaleAmplitude J s := le_max_left _ _

lemma div_le_scaleAmplitude {J : ℕ} (hJ : 1 ≤ J) (s : ℕ) :
    (2 : ℝ) ^ s / (J : ℝ) ≤ (scaleAmplitude J s : ℝ) := by
  have hdiv_pos : 0 < (2 : ℝ) ^ s / (J : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hJ)
  have hceil_nn : 0 ≤ Int.ceil ((2 : ℝ) ^ s / (J : ℝ)) := Int.ceil_nonneg hdiv_pos.le
  calc (2 : ℝ) ^ s / (J : ℝ) ≤ (Int.ceil ((2 : ℝ) ^ s / (J : ℝ)) : ℝ) := Int.le_ceil _
    _ = ((Int.ceil ((2 : ℝ) ^ s / (J : ℝ))).toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hceil_nn).symm
    _ ≤ (scaleAmplitude J s : ℝ) := by rw [scaleAmplitude_def]; exact_mod_cast le_max_right 1 _

lemma scaleAmplitude_le_div_add_one {J : ℕ} (hJ : 1 ≤ J) (s : ℕ) :
    (scaleAmplitude J s : ℝ) ≤ (2 : ℝ) ^ s / (J : ℝ) + 1 := by
  have hdiv_pos : 0 < (2 : ℝ) ^ s / (J : ℝ) := div_pos (by positivity) (Nat.cast_pos.mpr hJ)
  have hceil_nn : 0 ≤ Int.ceil ((2 : ℝ) ^ s / (J : ℝ)) := Int.ceil_nonneg hdiv_pos.le
  rw [scaleAmplitude_def, Nat.cast_max, Nat.cast_one, max_le_iff]; refine ⟨by linarith, ?_⟩
  have heq : ((Int.ceil ((2 : ℝ) ^ s / (J : ℝ))).toNat : ℝ) =
      (Int.ceil ((2 : ℝ) ^ s / (J : ℝ)) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hceil_nn
  linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ s / (J : ℝ))]

private lemma card_Icc_int (a b : ℤ) (hab : a ≤ b) :
    (Finset.Icc a b).card = (b - a).toNat + 1 := by
  rw [← Finset.card_range ((b - a).toNat + 1)]
  refine Finset.card_bij (fun z _ ↦ (z - a).toNat) ?_ ?_ ?_
  · intro z hz; rw [Finset.mem_Icc] at hz; rw [Finset.mem_range]; omega
  · intro z₁ hz₁ z₂ hz₂ heq; rw [Finset.mem_Icc] at hz₁ hz₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨a + (k : ℤ), Finset.mem_Icc.mpr (by omega), by omega⟩

/-- Symmetric integer support `{-R_s, ..., R_s}` of the dyadic variable `Z_I`. -/
noncomputable def dyadicSupportFinset (J : ℕ) (idx : DyadicIndex J) : Finset ℤ :=
  Finset.Icc (-(scaleAmplitude J idx.1.1 : ℤ)) (scaleAmplitude J idx.1.1 : ℤ)
lemma dyadicSupportFinset_apply (J : ℕ) (idx : DyadicIndex J) :
    dyadicSupportFinset J idx =
      Finset.Icc (-(scaleAmplitude J idx.1.1 : ℤ)) (scaleAmplitude J idx.1.1 : ℤ) := by rfl
@[simp] lemma mem_dyadicSupportFinset_iff {J : ℕ} {idx : DyadicIndex J} {z : ℤ} :
    z ∈ dyadicSupportFinset J idx ↔
      -(scaleAmplitude J idx.1.1 : ℤ) ≤ z ∧ z ≤ (scaleAmplitude J idx.1.1 : ℤ) := by
  simp [dyadicSupportFinset]
lemma zero_mem_dyadicSupportFinset (J : ℕ) (idx : DyadicIndex J) :
    (0 : ℤ) ∈ dyadicSupportFinset J idx := by rw [mem_dyadicSupportFinset_iff]; omega
@[simp] lemma card_dyadicSupportFinset (J : ℕ) (idx : DyadicIndex J) :
    (dyadicSupportFinset J idx).card = 2 * scaleAmplitude J idx.1.1 + 1 := by
  rw [dyadicSupportFinset_apply, card_Icc_int _ _ (by omega)]; omega

/-- Finite support subtype `{-R_s, ..., R_s}` at dyadic index `idx`. -/
abbrev DyadicSupport (J : ℕ) (idx : DyadicIndex J) : Type := ↥(dyadicSupportFinset J idx)
/-- Finite product sample space of all dyadic variables `(Z_I)_{I ∈ 𝒟}`. -/
abbrev DyadicSample (J : ℕ) : Type := ∀ idx : DyadicIndex J, DyadicSupport J idx

lemma nonempty_dyadicSupport (J : ℕ) (idx : DyadicIndex J) : Nonempty (DyadicSupport J idx) :=
  ⟨⟨0, zero_mem_dyadicSupportFinset J idx⟩⟩
lemma nonempty_dyadicSample (J : ℕ) : Nonempty (DyadicSample J) :=
  ⟨fun idx ↦ ⟨0, zero_mem_dyadicSupportFinset J idx⟩⟩
lemma card_dyadicSupport (J : ℕ) (idx : DyadicIndex J) :
    Fintype.card (DyadicSupport J idx) = 2 * scaleAmplitude J idx.1.1 + 1 := by
  rw [Fintype.card_coe, card_dyadicSupportFinset]
lemma card_dyadicSample_pos (J : ℕ) : 0 < Fintype.card (DyadicSample J) := by
  have := nonempty_dyadicSample J; exact Fintype.card_pos

/-- Uniform probability measure on the finite product sample space `DyadicSample J`. -/
noncomputable def dyadicMeasure (J : ℕ) : Measure (DyadicSample J) := uniformOn Set.univ
lemma dyadicMeasure_def (J : ℕ) : dyadicMeasure J = uniformOn Set.univ := by rfl

instance instIsProbabilityMeasureDyadicMeasure (J : ℕ) : IsProbabilityMeasure (dyadicMeasure J) :=
  by have := nonempty_dyadicSample J; rw [dyadicMeasure_def]; exact inferInstance
lemma dyadicMeasure_real_coe_finset (J : ℕ) (S : Finset (DyadicSample J)) :
    (dyadicMeasure J).real (↑S : Set (DyadicSample J)) =
      (S.card : ℝ) / (Fintype.card (DyadicSample J) : ℝ) := by
  classical
  have huniv : (Set.univ : Set (DyadicSample J)) =
      (↑(Finset.univ : Finset (DyadicSample J)) : Set (DyadicSample J)) := by simp
  rw [measureReal_def, dyadicMeasure_def, huniv, uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
lemma dyadicMeasure_real_apply (J : ℕ) (E : Set (DyadicSample J)) [DecidablePred (· ∈ E)] :
    (dyadicMeasure J).real E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) / (Fintype.card (DyadicSample J) : ℝ) := by
  have hE : (↑(Finset.univ.filter (· ∈ E)) : Set (DyadicSample J)) = E := by ext ω; simp
  conv_lhs => rw [← hE]
  exact dyadicMeasure_real_coe_finset J _
lemma integrable_dyadicMeasure (J : ℕ) (f : DyadicSample J → ℝ) :
    Integrable f (dyadicMeasure J) := Integrable.of_finite
lemma integral_dyadicMeasure (J : ℕ) (f : DyadicSample J → ℝ) :
    ∫ ω, f ω ∂(dyadicMeasure J) =
      (∑ ω : DyadicSample J, f ω) / (Fintype.card (DyadicSample J) : ℝ) := by
  have hsing : ∀ ω : DyadicSample J, (dyadicMeasure J).real ({ω} : Set _) =
      (Fintype.card (DyadicSample J) : ℝ)⁻¹ := fun ω ↦ by
    simpa [one_div] using dyadicMeasure_real_coe_finset J {ω}
  rw [integral_fintype (integrable_dyadicMeasure J f)]
  simp only [hsing, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

/-- Integer coordinate random variable `Z_I : DyadicSample J → ℤ` for `I = dyadicInterval idx`. -/
def dyadicVar {J : ℕ} (idx : DyadicIndex J) (ω : DyadicSample J) : ℤ := (ω idx).1
@[simp] lemma dyadicVar_apply {J : ℕ} (idx : DyadicIndex J) (ω : DyadicSample J) :
    dyadicVar idx ω = (ω idx).1 := by rfl
lemma abs_dyadicVar_le {J : ℕ} (idx : DyadicIndex J) (ω : DyadicSample J) :
    |dyadicVar idx ω| ≤ (scaleAmplitude J idx.1.1 : ℤ) :=
  abs_le.mpr (mem_dyadicSupportFinset_iff.mp (ω idx).2)

/-- Product-measure decomposition of `dyadicMeasure J` into uniform marginals. -/
theorem dyadicMeasure_eq_pi (J : ℕ) :
    dyadicMeasure J = Measure.pi (fun idx : DyadicIndex J ↦
      uniformOn (Set.univ : Set (DyadicSupport J idx))) := by
  classical
  refine (Measure.pi_eq fun t _ht ↦ ?_).symm
  let F : ∀ idx, Finset (DyadicSupport J idx) := fun idx ↦ Finset.univ.filter (· ∈ t idx)
  have ht_coe : ∀ idx, (↑(F idx) : Set (DyadicSupport J idx)) = t idx := fun idx ↦ by
    ext z; simp [F]
  have hpi : (Set.univ.pi t : Set (DyadicSample J)) = ↑(Fintype.piFinset F) := by ext ω; simp [F]
  have huniv_top : (Set.univ : Set (DyadicSample J)) =
      (↑(Finset.univ : Finset (DyadicSample J)) : Set (DyadicSample J)) := by simp
  rw [dyadicMeasure_def, hpi, huniv_top, uniformOn_apply_finset, Finset.univ_inter,
    Fintype.card_piFinset, Finset.card_univ, Fintype.card_pi]
  have hmarg : ∀ idx, uniformOn (Set.univ : Set (DyadicSupport J idx)) (t idx) =
      ((F idx).card : ENNReal) / (Fintype.card (DyadicSupport J idx) : ENNReal) := fun idx ↦ by
    have hu : (Set.univ : Set (DyadicSupport J idx)) =
        (↑(Finset.univ : Finset (DyadicSupport J idx)) : Set (DyadicSupport J idx)) := by simp
    rw [← ht_coe idx, hu, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ]
  simp_rw [hmarg]
  rw [ENNReal.prod_div_distrib_of_ne_top] <;> [simp; exact fun _ _ ↦ ENNReal.natCast_ne_top _]

/-- Mutual independence of the dyadic random variables `(Z_I)_{I ∈ 𝒟}` under `dyadicMeasure J`. -/
theorem iIndepFun_dyadicVar (J : ℕ) :
    iIndepFun (fun idx : DyadicIndex J ↦ dyadicVar idx) (dyadicMeasure J) := by
  have hprob : ∀ idx : DyadicIndex J, IsProbabilityMeasure
      (uniformOn (Set.univ : Set (DyadicSupport J idx))) := fun idx ↦ by
    have := nonempty_dyadicSupport J idx; exact inferInstance
  rw [dyadicMeasure_eq_pi J]
  exact @iIndepFun_pi (DyadicIndex J) _ (DyadicSupport J) _
    (fun idx ↦ uniformOn (Set.univ : Set (DyadicSupport J idx))) hprob
    (fun _ ↦ ℤ) _ (fun _ z ↦ z.1) (fun _ ↦ measurable_subtype_coe.aemeasurable)

/-! ### Raw and rounded boundary heights, deterministic bridges, and global walk -/

/-- Raw boundary height `H_i^* = ∑_{I ∈ 𝒟} Z_I * |I ∩ [0, i)| / |I|`. -/
noncomputable def rawHeight (J : ℕ) (ω : DyadicSample J) (i : ℕ) : ℝ :=
  ∑ idx : DyadicIndex J, (dyadicVar idx ω : ℝ) *
    (((dyadicInterval idx ∩ Finset.range i).card : ℝ) / ((dyadicInterval idx).card : ℝ))
lemma rawHeight_def (J : ℕ) (ω : DyadicSample J) (i : ℕ) :
    rawHeight J ω i = ∑ idx : DyadicIndex J, (dyadicVar idx ω : ℝ) *
      (((dyadicInterval idx ∩ Finset.range i).card : ℝ) / ((dyadicInterval idx).card : ℝ)) := by
  rfl
@[simp] lemma rawHeight_zero (J : ℕ) (ω : DyadicSample J) : rawHeight J ω 0 = 0 := by
  simp [rawHeight_def]

lemma rawHeight_sub_eq (J : ℕ) (ω : DyadicSample J) {u v : ℕ} (huv : u ≤ v) :
    rawHeight J ω v - rawHeight J ω u = ∑ idx : DyadicIndex J, (dyadicVar idx ω : ℝ) *
      (((dyadicInterval idx ∩ Finset.Ico u v).card : ℝ) / ((dyadicInterval idx).card : ℝ)) := by
  rw [rawHeight_def, rawHeight_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hunion : Finset.range v = Finset.range u ∪ Finset.Ico u v := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (dyadicInterval idx ∩ Finset.range u)
      (dyadicInterval idx ∩ Finset.Ico u v) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_Ico] at hx₁ hx₂; omega
  rw [hunion, Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  ring

lemma rawHeight_succ_sub_eq {J i : ℕ} (hi : i < coarseBlockCount J) (ω : DyadicSample J) :
    rawHeight J ω (i + 1) - rawHeight J ω i = ∑ s : Fin (J + 1),
      (dyadicVar (dyadicCellIndex s (Nat.lt_of_lt_of_eq hi (coarseBlockCount_apply J))) ω : ℝ) /
        (2 : ℝ) ^ s.1 := by
  let hi' : i < 2 ^ J := Nat.lt_of_lt_of_eq hi (coarseBlockCount_apply J)
  rw [rawHeight_sub_eq J ω (Nat.le_succ i), Nat.Ico_succ_singleton, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine (Fintype.sum_eq_single (dyadicCellIndex s hi').2 fun p hp ↦ ?_).trans ?_
  · simp [show i ∉ dyadicInterval ⟨s, p⟩ from fun hm ↦
      hp (eq_of_heq (Sigma.mk.inj_iff.mp ((eq_dyadicCellIndex_iff hi').mpr ⟨rfl, hm⟩)).2)]
  · have hcell : (⟨s, (dyadicCellIndex s hi').2⟩ : DyadicIndex J) = dyadicCellIndex s hi' :=
      Sigma.ext rfl HEq.rfl
    rw [hcell, Finset.inter_singleton_of_mem (mem_dyadicInterval_dyadicCellIndex s hi'),
      Finset.card_singleton, card_dyadicInterval, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div, dyadicCellIndex_fst]

private lemma sum_inv_two_pow_le_two (n : ℕ) : ∑ k ∈ Finset.range n, ((2 : ℝ) ^ k)⁻¹ ≤ 2 := by
  have haux : ∀ m : ℕ, ∑ k ∈ Finset.range m, ((2 : ℝ) ^ k)⁻¹ ≤ 2 - 2 * ((2 : ℝ) ^ m)⁻¹ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith [show -2 * ((2 : ℝ) ^ m)⁻¹ + ((2 : ℝ) ^ m)⁻¹ = -2 * ((2 : ℝ) ^ m * 2)⁻¹ by
        have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        field_simp; ring]
  linarith [haux n, show (0 : ℝ) ≤ 2 * ((2 : ℝ) ^ n)⁻¹ by positivity]

/-- Deterministic bound `|H_{i+1}^* - H_i^*| ≤ 6` on raw boundary increments for `J ≥ 1`. -/
theorem abs_rawHeight_succ_sub_le {J i : ℕ} (hJ : 1 ≤ J) (hi : i < coarseBlockCount J)
    (ω : DyadicSample J) : |rawHeight J ω (i + 1) - rawHeight J ω i| ≤ 6 := by
  let hi' : i < 2 ^ J := Nat.lt_of_lt_of_eq hi (coarseBlockCount_apply J)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [rawHeight_succ_sub_eq hi ω]
  calc |∑ s : Fin (J + 1), (dyadicVar (dyadicCellIndex s hi') ω : ℝ) / (2 : ℝ) ^ s.1|
      ≤ ∑ s : Fin (J + 1), |(dyadicVar (dyadicCellIndex s hi') ω : ℝ) / (2 : ℝ) ^ s.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin (J + 1), (1 / (J : ℝ) + ((2 : ℝ) ^ s.1)⁻¹) := Finset.sum_le_sum fun s _ ↦ by
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ s.1 := by positivity
        rw [abs_div, abs_of_pos hpow_pos]
        have hv : |(dyadicVar (dyadicCellIndex s hi') ω : ℝ)| ≤ (scaleAmplitude J s.1 : ℝ) := by
          exact_mod_cast abs_dyadicVar_le (dyadicCellIndex s hi') ω
        exact (div_le_div_of_nonneg_right (hv.trans (scaleAmplitude_le_div_add_one hJ s.1))
          hpow_pos.le).trans_eq (by field_simp)
    _ = ((J + 1 : ℕ) : ℝ) / (J : ℝ) + ∑ k ∈ Finset.range (J + 1), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k ↦ ((2 : ℝ) ^ k)⁻¹) (J + 1)]
        simp [div_eq_mul_inv]
    _ ≤ 6 := by
        have h1 : ((J + 1 : ℕ) : ℝ) / (J : ℝ) ≤ 2 := (div_le_iff₀ hJ_pos).mpr
          (by push_cast; linarith [show (1 : ℝ) ≤ (J : ℝ) by exact_mod_cast hJ])
        linarith [sum_inv_two_pow_le_two (J + 1)]

/-- Even-rounded boundary height `H_i = 2 * ⌊H_i^* / 2 + 1 / 2⌋`. -/
noncomputable def roundedHeight (J : ℕ) (ω : DyadicSample J) (i : ℕ) : ℤ :=
  2 * Int.floor (rawHeight J ω i / 2 + 1 / 2)
lemma roundedHeight_def (J : ℕ) (ω : DyadicSample J) (i : ℕ) :
    roundedHeight J ω i = 2 * Int.floor (rawHeight J ω i / 2 + 1 / 2) := by rfl
@[simp] lemma roundedHeight_zero (J : ℕ) (ω : DyadicSample J) : roundedHeight J ω 0 = 0 := by
  rw [roundedHeight_def, rawHeight_zero,
    Int.floor_eq_iff (z := 0) |>.mpr ⟨by norm_num, by norm_num⟩, mul_zero]
lemma even_roundedHeight (J : ℕ) (ω : DyadicSample J) (i : ℕ) : Even (roundedHeight J ω i) :=
  ⟨Int.floor (rawHeight J ω i / 2 + 1 / 2), by rw [roundedHeight_def]; ring⟩
lemma abs_roundedHeight_sub_rawHeight_le_one (J : ℕ) (ω : DyadicSample J) (i : ℕ) :
    |(roundedHeight J ω i : ℝ) - rawHeight J ω i| ≤ 1 := by
  set x : ℝ := rawHeight J ω i / 2 + 1 / 2
  rw [roundedHeight_def, show rawHeight J ω i / 2 + 1 / 2 = x from rfl, Int.cast_mul,
    Int.cast_ofNat, show rawHeight J ω i = 2 * x - 1 by simp [x]; ring, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

/-- Coarse-block rounded height increment `δ_i = H_{i+1} - H_i`. -/
noncomputable def coarseIncrement (J : ℕ) (ω : DyadicSample J) (i : ℕ) : ℤ :=
  roundedHeight J ω (i + 1) - roundedHeight J ω i
lemma coarseIncrement_def (J : ℕ) (ω : DyadicSample J) (i : ℕ) :
    coarseIncrement J ω i = roundedHeight J ω (i + 1) - roundedHeight J ω i := by rfl
lemma even_coarseIncrement (J : ℕ) (ω : DyadicSample J) (i : ℕ) : Even (coarseIncrement J ω i) :=
  (even_roundedHeight J ω (i + 1)).sub (even_roundedHeight J ω i)
lemma abs_coarseIncrement_le_eight {J i : ℕ} (hJ : 1 ≤ J) (hi : i < coarseBlockCount J)
    (ω : DyadicSample J) : |coarseIncrement J ω i| ≤ 8 := by
  have h1 := abs_roundedHeight_sub_rawHeight_le_one J ω (i + 1)
  have h2 := abs_roundedHeight_sub_rawHeight_le_one J ω i
  have h3 := abs_rawHeight_succ_sub_le hJ hi ω
  exact_mod_cast (show |(coarseIncrement J ω i : ℝ)| ≤ 8 by
    rw [coarseIncrement_def, Int.cast_sub]; rw [abs_le] at h1 h2 h3 ⊢
    exact ⟨by linarith, by linarith⟩)

/-- Deterministic `±1`-bridge `ϕ_δ(u)` of length `T_0 = 100` starting at `0` and taking
`(100 + δ) / 2` steps `+1` followed by steps `-1`. -/
def bridgeWalk (δ : ℤ) (u : ℕ) : ℤ :=
  2 * min (u : ℤ) (max 0 (((coarseBlockLen : ℤ) + δ) / 2)) - (u : ℤ)
lemma bridgeWalk_def (δ : ℤ) (u : ℕ) :
    bridgeWalk δ u = 2 * min (u : ℤ) (max 0 (((coarseBlockLen : ℤ) + δ) / 2)) - (u : ℤ) := by rfl
@[simp] lemma bridgeWalk_zero (δ : ℤ) : bridgeWalk δ 0 = 0 := by simp [bridgeWalk_def]
lemma bridgeWalk_coarseBlockLen {δ : ℤ} (hEven : Even δ) (habs : |δ| ≤ (coarseBlockLen : ℤ)) :
    bridgeWalk δ coarseBlockLen = δ := by
  rcases hEven with ⟨m, rfl⟩; rcases abs_le.mp habs with ⟨hlo, hhi⟩
  rw [bridgeWalk_def, coarseBlockLen_def] at *; omega
lemma bridgeWalk_succ_sub (δ : ℤ) (u : ℕ) :
    bridgeWalk δ (u + 1) - bridgeWalk δ u = 1 ∨ bridgeWalk δ (u + 1) - bridgeWalk δ u = -1 := by
  set K : ℤ := max 0 (((coarseBlockLen : ℤ) + δ) / 2)
  by_cases h : (u : ℤ) < K
  · left; have h1 : min ((u + 1 : ℕ) : ℤ) K = ((u + 1 : ℕ) : ℤ) := min_eq_left (by omega)
    have h2 : min (u : ℤ) K = (u : ℤ) := min_eq_left h.le
    simp only [bridgeWalk_def, K] at h1 h2 ⊢; omega
  · right; push Not at h; have h1 : min ((u + 1 : ℕ) : ℤ) K = K := min_eq_right (by omega)
    have h2 : min (u : ℤ) K = K := min_eq_right h
    simp only [bridgeWalk_def, K] at h1 h2 ⊢; omega

/-- Global diagonal walk `D_t` (`0 ≤ t ≤ T`) obtained by concatenating coarse-block bridges
between even-rounded boundary heights `H_i`. -/
noncomputable def globalDiagWalk (J : ℕ) (ω : DyadicSample J)
    (t : Fin (totalPathLen J + 1)) : ℤ :=
  if t.1 < totalPathLen J then roundedHeight J ω (t.1 / coarseBlockLen) +
      bridgeWalk (coarseIncrement J ω (t.1 / coarseBlockLen)) (t.1 % coarseBlockLen)
  else roundedHeight J ω (coarseBlockCount J)
lemma globalDiagWalk_def (J : ℕ) (ω : DyadicSample J) (t : Fin (totalPathLen J + 1)) :
    globalDiagWalk J ω t = if t.1 < totalPathLen J then roundedHeight J ω (t.1 / coarseBlockLen) +
        bridgeWalk (coarseIncrement J ω (t.1 / coarseBlockLen)) (t.1 % coarseBlockLen)
      else roundedHeight J ω (coarseBlockCount J) := by rfl
@[simp] lemma globalDiagWalk_zero (J : ℕ) (ω : DyadicSample J) : globalDiagWalk J ω 0 = 0 := by
  rw [globalDiagWalk_def]; split_ifs with h <;> [simp; exact absurd (totalPathLen_pos J) h]

lemma globalDiagWalk_block_add {J i u : ℕ} (hJ : 1 ≤ J) (hi : i < coarseBlockCount J)
    (hu : u ≤ coarseBlockLen) (ω : DyadicSample J)
    (ht : i * coarseBlockLen + u < totalPathLen J + 1) :
    globalDiagWalk J ω ⟨i * coarseBlockLen + u, ht⟩ =
      roundedHeight J ω i + bridgeWalk (coarseIncrement J ω i) u := by
  have hlen_pos : 0 < coarseBlockLen := by simp [coarseBlockLen_def]
  rcases lt_or_eq_of_le hu with hu_lt | rfl
  · have ht_lt : i * coarseBlockLen + u < totalPathLen J := by
      rw [totalPathLen_apply]
      calc i * coarseBlockLen + u < (i + 1) * coarseBlockLen := by rw [add_one_mul]; omega
        _ ≤ coarseBlockCount J * coarseBlockLen := Nat.mul_le_mul_right _ hi
    have hdiv : (i * coarseBlockLen + u) / coarseBlockLen = i := by
      rw [mul_comm, Nat.mul_add_div hlen_pos, Nat.div_eq_of_lt hu_lt, add_zero]
    have hmod : (i * coarseBlockLen + u) % coarseBlockLen = u := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    simp [globalDiagWalk_def, ht_lt, hdiv, hmod]
  · have hbridge : bridgeWalk (coarseIncrement J ω i) coarseBlockLen = coarseIncrement J ω i :=
      bridgeWalk_coarseBlockLen (even_coarseIncrement J ω i)
        (by have h8 := abs_coarseIncrement_le_eight hJ hi ω; rw [coarseBlockLen_def]; omega)
    have hsum : roundedHeight J ω i + coarseIncrement J ω i = roundedHeight J ω (i + 1) := by
      rw [coarseIncrement_def]; ring
    have heq_mul : i * coarseBlockLen + coarseBlockLen = (i + 1) * coarseBlockLen := by ring
    by_cases hi1 : i + 1 < coarseBlockCount J
    · have ht_lt : i * coarseBlockLen + coarseBlockLen < totalPathLen J := by
        rw [heq_mul, totalPathLen_apply]; exact Nat.mul_lt_mul_of_pos_right hi1 hlen_pos
      have hdiv : (i * coarseBlockLen + coarseBlockLen) / coarseBlockLen = i + 1 := by
        rw [heq_mul, Nat.mul_div_cancel _ hlen_pos]
      have hmod : (i * coarseBlockLen + coarseBlockLen) % coarseBlockLen = 0 := by
        rw [heq_mul, Nat.mul_mod_left]
      simp [globalDiagWalk_def, ht_lt, hdiv, hmod, hbridge, hsum]
    · have hi_eq : i + 1 = coarseBlockCount J := by omega
      have ht_eq : ¬ i * coarseBlockLen + coarseBlockLen < totalPathLen J := by
        rw [heq_mul, hi_eq, totalPathLen_apply]; exact lt_irrefl _
      simp [globalDiagWalk_def, ht_eq, hbridge, hsum, hi_eq]

lemma globalDiagWalk_succ_sub {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (t : Fin (totalPathLen J)) :
    globalDiagWalk J ω t.succ - globalDiagWalk J ω t.castSucc = 1 ∨
      globalDiagWalk J ω t.succ - globalDiagWalk J ω t.castSucc = -1 := by
  have hlen_pos : 0 < coarseBlockLen := by simp [coarseBlockLen_def]
  let i := t.1 / coarseBlockLen; let u := t.1 % coarseBlockLen
  have hi : i < coarseBlockCount J :=
    Nat.div_lt_of_lt_mul (by simpa [totalPathLen_apply, mul_comm] using t.2)
  have hu_lt : u < coarseBlockLen := Nat.mod_lt t.1 hlen_pos
  have ht_decomp : i * coarseBlockLen + u = t.1 := by
    simpa [i, u, mul_comm] using Nat.div_add_mod t.1 coarseBlockLen
  have hcast : t.castSucc = ⟨i * coarseBlockLen + u, by omega⟩ := Fin.ext (by dsimp; omega)
  have hsucc : t.succ = ⟨i * coarseBlockLen + (u + 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hsucc, hcast, globalDiagWalk_block_add hJ hi (Nat.succ_le_of_lt hu_lt) ω,
    globalDiagWalk_block_add hJ hi hu_lt.le ω, add_sub_add_left_eq_sub]
  exact bridgeWalk_succ_sub (coarseIncrement J ω i) u

lemma abs_globalDiagWalk_le {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (t : Fin (totalPathLen J + 1)) : |globalDiagWalk J ω t| ≤ (t.1 : ℤ) := by
  refine Fin.induction (by simp) (fun s ih ↦ ?_) t
  rcases globalDiagWalk_succ_sub hJ ω s with hs | hs <;>
  · rw [abs_le] at ih ⊢
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢; omega

/-- The random north-east lattice path of length `T = 2^J * 100` realized by `globalDiagWalk J ω`
for `J ≥ 1`. -/
noncomputable def realizedPath {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J) :
    NorthEastPath (totalPathLen J) :=
  NorthEastPath.ofDiagWalk (globalDiagWalk J ω) (globalDiagWalk_zero J ω)
    (globalDiagWalk_succ_sub hJ ω)
lemma realizedPath_def {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J) :
    realizedPath hJ ω = NorthEastPath.ofDiagWalk (globalDiagWalk J ω) (globalDiagWalk_zero J ω)
      (globalDiagWalk_succ_sub hJ ω) := by rfl
@[simp] lemma realizedPath_northCount {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (t : Fin (totalPathLen J + 1)) :
    (realizedPath hJ ω).northCount t = (globalDiagWalk J ω t + (t.1 : ℤ)) / 2 :=
  NorthEastPath.ofDiagWalk_northCount _ _ _ t
lemma realizedPath_snd_sub_fst {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (t : Fin (totalPathLen J + 1)) :
    ((realizedPath hJ ω).vertex t).2 - ((realizedPath hJ ω).vertex t).1 = globalDiagWalk J ω t :=
  NorthEastPath.ofDiagWalk_snd_sub_fst _ _ _ t
lemma realizedPath_realVertex_eq {J : ℕ} (hJ : 1 ≤ J) (ω : DyadicSample J)
    (t : Fin (totalPathLen J + 1)) :
    (realizedPath hJ ω).realVertex t = diagCoordEquiv ((t.1 : ℝ), (globalDiagWalk J ω t : ℝ)) :=
  NorthEastPath.ofDiagWalk_realVertex_eq_diagCoordEquiv _ _ _ t

/-! ### Dyadic subinterval lemma and weighted gap rank estimate -/

/-- Dyadic subinterval inside an integer interval: every
integer interval `[u, v)` with `1 ≤ v - u` contains `[p 2^s, (p + 1) 2^s) ⊆ [u, v)` of length
`2^s ≥ (v - u) / 4`. -/
theorem exists_dyadic_subinterval_int {u v : ℤ} (huv : 1 ≤ v - u) :
    ∃ (s : ℕ) (p : ℤ),
      u ≤ p * (2 : ℤ) ^ s ∧ (p + 1) * (2 : ℤ) ^ s ≤ v ∧ ((v - u : ℤ) : ℝ) / 4 ≤ (2 : ℝ) ^ s := by
  let g : ℕ := (v - u).toNat; have hgZ : (g : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  by_cases hg1 : g = 1
  · exact ⟨0, u, by simp, by omega, by rw [show v - u = 1 by omega]; norm_num⟩
  · let s : ℕ := Nat.log 2 (g / 2)
    have hpow_le : 2 ^ s ≤ g / 2 := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : g / 2 < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (g / 2)
    have h2pow_le : 2 * 2 ^ s ≤ g := by omega
    have hg_le_4pow : g ≤ 4 * 2 ^ s := by rw [pow_succ] at hlt_pow; omega
    let ℓ : ℤ := (2 : ℤ) ^ s; have hℓ_pos : 0 < ℓ := by positivity
    let p : ℤ := (u + ℓ - 1) / ℓ
    have hdiv : (u + ℓ - 1) % ℓ = (u + ℓ - 1) - ℓ * p := Int.emod_def (u + ℓ - 1) ℓ
    have hmod_nn := Int.emod_nonneg (u + ℓ - 1) hℓ_pos.ne'
    have hmod_lt := Int.emod_lt_of_pos (u + ℓ - 1) hℓ_pos
    have h2ℓ_le : 2 * ℓ ≤ v - u := by
      simpa [ℓ, hgZ] using (show (2 * (2 ^ s : ℕ) : ℤ) ≤ (g : ℤ) by exact_mod_cast h2pow_le)
    refine ⟨s, p, ?_, ?_, ?_⟩
    · change u ≤ p * ℓ; have : ℓ * p = p * ℓ := mul_comm ℓ p; omega
    · change (p + 1) * ℓ ≤ v; have : (p + 1) * ℓ = ℓ * p + ℓ := (by ring); omega
    · linarith [show ((v - u : ℤ) : ℝ) ≤ 4 * (2 : ℝ) ^ s by rw [← hgZ]; exact_mod_cast hg_le_4pow]

/-- Finite coarse-index form of : for `0 ≤ u < v ≤ 2^J`, there is
`idx : DyadicIndex J` with `dyadicInterval idx ⊆ [u, v)` and `|dyadicInterval idx| ≥ (v - u) / 4`.
-/
theorem exists_dyadicIndex_subset_Ico {J u v : ℕ} (huv : u < v) (hv : v ≤ coarseBlockCount J) :
    ∃ idx : DyadicIndex J, dyadicInterval idx ⊆ Finset.Ico u v ∧
      ((v - u : ℕ) : ℝ) / 4 ≤ ((dyadicInterval idx).card : ℝ) := by
  rcases exists_dyadic_subinterval_int (u := u) (v := v) (by omega) with ⟨s, p, hlo, hhi, hlen⟩
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hp_nonneg : 0 ≤ p := by
    by_contra hp_neg; push Not at hp_neg
    linarith [Nat.cast_nonneg (α := ℤ) u,
      mul_le_mul_of_nonneg_right (show p ≤ -1 by omega) hpow_pos.le]
  let pN : ℕ := p.toNat; have hpZ : (pN : ℤ) = p := Int.toNat_of_nonneg hp_nonneg
  have hloN : u ≤ pN * 2 ^ s := by
    exact_mod_cast (show (u : ℤ) ≤ ((pN * 2 ^ s : ℕ) : ℤ) by simpa [hpZ] using hlo)
  have hhiN : (pN + 1) * 2 ^ s ≤ v := by
    exact_mod_cast (show (((pN + 1) * 2 ^ s : ℕ) : ℤ) ≤ (v : ℤ) by simpa [hpZ] using hhi)
  have hvJ : v ≤ 2 ^ J := by simpa [coarseBlockCount_apply] using hv
  have hsJ : s ≤ J := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (le_trans (Nat.le_mul_of_pos_left (2 ^ s) (Nat.succ_pos pN)) (le_trans hhiN hvJ))
  have hp_lt : pN < 2 ^ (J - s) := by
    have hmul : (pN + 1) * 2 ^ s ≤ 2 ^ (J - s) * 2 ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsJ]; exact le_trans hhiN hvJ
    have hle := Nat.le_of_mul_le_mul_right hmul (by positivity : 0 < 2 ^ s); omega
  refine ⟨⟨⟨s, Nat.lt_succ_of_le hsJ⟩, ⟨pN, hp_lt⟩⟩, Finset.Ico_subset_Ico hloN hhiN, ?_⟩
  rw [card_dyadicInterval]
  simpa [show ((v - u : ℕ) : ℝ) = (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) by
    rw [Nat.cast_sub huv.le]; push_cast; rfl] using hlen

private lemma card_filter_abs_sub_le_two_le (J : ℕ) (idx : DyadicIndex J) (t : ℝ) :
    (Finset.univ.filter fun z : DyadicSupport J idx ↦ |(z.1 : ℝ) - t| ≤ 2).card ≤
      min 5 (Fintype.card (DyadicSupport J idx)) := by
  refine le_min ?_ (Finset.card_le_univ _); let m : ℤ := Int.ceil (t - 2)
  rw [show 5 = (Finset.Icc m (m + 4)).card by rw [card_Icc_int m (m + 4) (by omega)]; omega]
  refine Finset.card_le_card_of_injOn (fun z : DyadicSupport J idx ↦ z.1) ?_
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
  intro z hz
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, abs_le] at hz
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hz_leR : (z.1 : ℝ) ≤ ((m + 4 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil (t - 2)]
  exact ⟨Int.ceil_le.mpr (by linarith), by exact_mod_cast hz_leR⟩

private lemma slab_prob_factor_le {J s g : ℕ} (hJ : 1 ≤ J) (hg : 1 ≤ g)
    (hcov : (g : ℝ) / 4 ≤ (2 : ℝ) ^ s) :
    ((min 5 (2 * scaleAmplitude J s + 1) : ℕ) : ℝ) / ((2 * scaleAmplitude J s + 1 : ℕ) : ℝ) ≤
      10 * min 1 ((J : ℝ) / (g : ℝ)) := by
  let R := scaleAmplitude J s; have hden_pos : (0 : ℝ) < ((2 * R + 1 : ℕ) : ℝ) := by positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 10), le_min_iff]; refine ⟨?_, ?_⟩
  · have hle1 : ((min 5 (2 * R + 1) : ℕ) : ℝ) / ((2 * R + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hden_pos]; exact_mod_cast min_le_right 5 (2 * R + 1)
    linarith
  · rw [div_le_iff₀ hden_pos]
    have hnum5 : ((min 5 (2 * R + 1) : ℕ) : ℝ) ≤ 5 := by exact_mod_cast min_le_left 5 (2 * R + 1)
    have hJR : (2 : ℝ) ^ s ≤ (J : ℝ) * (R : ℝ) := by
      have hdiv := div_le_scaleAmplitude hJ s; rwa [div_le_iff₀ hJ_pos, mul_comm] at hdiv
    have hmul : 5 * (g : ℝ) ≤ 10 * (J : ℝ) * ((2 * R + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hgoal_mul := le_trans (mul_le_mul_of_nonneg_right hnum5 hg_pos.le) hmul
    rw [show 10 * ((J : ℝ) / (g : ℝ)) * ((2 * R + 1 : ℕ) : ℝ) =
        (10 * (J : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) / (g : ℝ) by ring, le_div_iff₀ hg_pos]
    exact hgoal_mul

/-- Weighted gap rank estimate with explicit constant `C = 10`: for
strictly increasing coarse indices `0 ≤ i_0 < i_1 < ... < i_{r-1} < 2^J` and target real gaps `c`,
the probability that `H_{i_{α+1}} - H_{i_α} = c_α` for all `α` is at most
`∏ α, 10 * min 1 (J / (i_{α+1} - i_α))`. -/
theorem prob_roundedHeight_gap_eq_le (J r : ℕ) (i : Fin r → ℕ) (hi_mono : StrictMono i)
    (hi_bound : ∀ α : Fin r, i α < coarseBlockCount J) (c : Fin (r - 1) → ℝ) :
    (dyadicMeasure J).real
      {ω : DyadicSample J | ∀ α : Fin (r - 1),
        ((roundedHeight J ω (i ⟨α.1 + 1, by omega⟩) -
          roundedHeight J ω (i ⟨α.1, by omega⟩) : ℤ) : ℝ) = c α} ≤
      ∏ α : Fin (r - 1),
        10 * min 1 ((J : ℝ) / ((i ⟨α.1 + 1, by omega⟩ - i ⟨α.1, by omega⟩ : ℕ) : ℝ)) := by
  classical
  by_cases hr : r ≤ 1
  · rw [Finset.prod_eq_one fun α _ ↦ absurd α.2 (by omega)]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · push Not at hr
    have hJ : 1 ≤ J := by
      have h01 : i ⟨0, by omega⟩ < i ⟨1, by omega⟩ := hi_mono (Fin.mk_lt_mk.mpr zero_lt_one)
      have h1N : i ⟨1, by omega⟩ < 2 ^ J := by simpa using hi_bound ⟨1, by omega⟩
      by_contra hJ0; rw [show J = 0 by omega] at h1N; omega
    let u : Fin (r - 1) → ℕ := fun α ↦ i ⟨α.1, by omega⟩
    let v : Fin (r - 1) → ℕ := fun α ↦ i ⟨α.1 + 1, by omega⟩
    set E : Set (DyadicSample J) :=
      {ω | ∀ α : Fin (r - 1), ((roundedHeight J ω (v α) - roundedHeight J ω (u α) : ℤ) : ℝ) = c α}
    have huv : ∀ α, u α < v α := fun α ↦ hi_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self α.1))
    have hv_le : ∀ α, v α ≤ coarseBlockCount J := fun α ↦ (hi_bound ⟨α.1 + 1, by omega⟩).le
    let piv : Fin (r - 1) → DyadicIndex J := fun α ↦
      Classical.choose (exists_dyadicIndex_subset_Ico (huv α) (hv_le α))
    have hpiv_sub : ∀ α, dyadicInterval (piv α) ⊆ Finset.Ico (u α) (v α) := fun α ↦
      (Classical.choose_spec (exists_dyadicIndex_subset_Ico (huv α) (hv_le α))).1
    have hpiv_card : ∀ α, ((v α - u α : ℕ) : ℝ) / 4 ≤ ((dyadicInterval (piv α)).card : ℝ) :=
      fun α ↦ (Classical.choose_spec (exists_dyadicIndex_subset_Ico (huv α) (hv_le α))).2
    have hgap_disj : ∀ {α β : Fin (r - 1)}, α ≠ β →
        Disjoint (Finset.Ico (u α) (v α)) (Finset.Ico (u β) (v β)) := by
      intro α β hne; rw [Finset.disjoint_left]; intro x hxα hxβ; rw [Finset.mem_Ico] at hxα hxβ
      rcases lt_trichotomy α.1 β.1 with hlt | heq | hgt
      · have hle : v α ≤ u β := hi_mono.monotone (Fin.mk_le_mk.mpr hlt); omega
      · exact hne (Fin.ext heq)
      · have hle : v β ≤ u α := hi_mono.monotone (Fin.mk_le_mk.mpr hgt); omega
    have hpiv_inj : Function.Injective piv := by
      intro α β heq; by_contra hne; rcases dyadicInterval_nonempty (piv α) with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (hgap_disj hne) (hpiv_sub α hx) (hpiv_sub β (heq ▸ hx))
    let S : Finset (DyadicIndex J) := Finset.univ.image piv
    let P : DyadicIndex J → Prop := (· ∈ S)
    let splitEquiv := Equiv.piEquivPiSubtypeProd P (DyadicSupport J)
    let e_piv : Fin (r - 1) ≃ {k : DyadicIndex J // P k} :=
      { toFun := fun α ↦ ⟨piv α, Finset.mem_image_of_mem piv (Finset.mem_univ α)⟩
        invFun := fun k ↦ Classical.choose (Finset.mem_image.mp k.2)
        left_inv := fun α ↦ hpiv_inj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem piv (Finset.mem_univ α)))).2
        right_inv := fun k ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp k.2)).2 }
    let rest : (∀ k : {k : DyadicIndex J // ¬ P k}, DyadicSupport J k.1) → Fin (r - 1) → ℝ :=
      fun y α ↦ ∑ idx ∈ Finset.univ \ S, (if h : ¬ P idx then ((y ⟨idx, h⟩).1 : ℝ) else 0) *
        (((dyadicInterval idx ∩ Finset.Ico (u α) (v α)).card : ℝ) /
          ((dyadicInterval idx).card : ℝ))
    have hraw_decomp : ∀ (x : ∀ k : {k // P k}, DyadicSupport J k.1)
        (y : ∀ k : {k // ¬ P k}, DyadicSupport J k.1) (α : Fin (r - 1)),
        rawHeight J (splitEquiv.symm (x, y)) (v α) - rawHeight J (splitEquiv.symm (x, y)) (u α) =
          ((x (e_piv α)).1 : ℝ) + rest y α := by
      intro x y α; let ω := splitEquiv.symm (x, y)
      rw [rawHeight_sub_eq J ω (huv α).le, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
      congr 1
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hpiv_inj h), Fintype.sum_eq_single α]
        · have hinter := Finset.inter_eq_left.mpr (hpiv_sub α)
          have hcard_ne : ((dyadicInterval (piv α)).card : ℝ) ≠ 0 := by
            rw [card_dyadicInterval]; positivity
          have hω_piv : ω (piv α) = x (e_piv α) := by
            have hpP : P (piv α) := Finset.mem_image_of_mem piv (Finset.mem_univ α)
            simp [ω, splitEquiv, hpP, e_piv]
          rw [hinter, div_self hcard_ne, mul_one, dyadicVar_apply, hω_piv]
        · intro β hβα; have hdisj := Disjoint.mono_left (hpiv_sub β) (hgap_disj hβα)
          rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty, Nat.cast_zero,
            zero_div, mul_zero]
      · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        have hnotP : ¬ P idx := (Finset.mem_sdiff.mp hidx).2; simp [ω, splitEquiv, hnotP]
    let fiber : (∀ k : {k // ¬ P k}, DyadicSupport J k.1) → ∀ k : {k // P k},
        Finset (DyadicSupport J k.1) := fun y k ↦ Finset.univ.filter fun z : DyadicSupport J k.1 ↦
      |(z.1 : ℝ) - (c (e_piv.symm k) - rest y (e_piv.symm k))| ≤ 2
    let SE : Finset (DyadicSample J) := Finset.univ.filter (· ∈ E)
    let coverFinset : Finset ((∀ k : {k // P k}, DyadicSupport J k.1) ×
        (∀ k : {k // ¬ P k}, DyadicSupport J k.1)) :=
      Finset.univ.biUnion fun y ↦ Fintype.piFinset (fiber y) ×ˢ ({y} : Finset _)
    have hSE_card_le : SE.card ≤ coverFinset.card := by
      refine Finset.card_le_card_of_injOn splitEquiv ?_ splitEquiv.injective.injOn; intro ω hω
      simp only [Finset.mem_coe, SE, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [Finset.mem_coe, Finset.mem_biUnion]; refine ⟨(splitEquiv ω).2, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset]
      refine ⟨fun k ↦ ?_, rfl⟩; let α := e_piv.symm k
      have hround_eq : ((roundedHeight J ω (v α) - roundedHeight J ω (u α) : ℤ) : ℝ) = c α := hω α
      have herr_v := abs_roundedHeight_sub_rawHeight_le_one J ω (v α)
      have herr_u := abs_roundedHeight_sub_rawHeight_le_one J ω (u α)
      have hraw := hraw_decomp (splitEquiv ω).1 (splitEquiv ω).2 α
      rw [splitEquiv.symm_apply_apply ω, e_piv.apply_symm_apply k] at hraw
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      change |(((splitEquiv ω).1 k).1 : ℝ) - (c α - rest (splitEquiv ω).2 α)| ≤ 2
      rw [Int.cast_sub] at hround_eq; rw [abs_le] at herr_v herr_u ⊢
      exact ⟨by linarith, by linarith⟩
    have hcover_le : coverFinset.card ≤
        Fintype.card (∀ k : {k // ¬ P k}, DyadicSupport J k.1) *
          ∏ k : {k // P k}, min 5 (Fintype.card (DyadicSupport J k.1)) := by
      rw [← Finset.card_univ]
      refine Finset.card_biUnion_le_card_mul Finset.univ _ _ fun y _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, mul_one, Fintype.card_piFinset]
      exact Finset.prod_le_prod fun k _ ↦ card_filter_abs_sub_le_two_le J k.1 _
    have hsample_card : Fintype.card (DyadicSample J) =
        Fintype.card (∀ k : {k // ¬ P k}, DyadicSupport J k.1) *
          ∏ k : {k // P k}, Fintype.card (DyadicSupport J k.1) := by
      rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_pi, mul_comm]
    have hnonpiv_pos :
        (0 : ℝ) < (Fintype.card (∀ k : {k // ¬ P k}, DyadicSupport J k.1) : ℝ) := by
      have : Nonempty (∀ k : {k // ¬ P k}, DyadicSupport J k.1) :=
        ⟨fun k ↦ ⟨0, zero_mem_dyadicSupportFinset J k.1⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    have hsample_pos : (0 : ℝ) < (Fintype.card (DyadicSample J) : ℝ) :=
      Nat.cast_pos.mpr (card_dyadicSample_pos J)
    rw [show E = (↑SE : Set (DyadicSample J)) by ext ω; simp [SE], dyadicMeasure_real_coe_finset]
    calc (SE.card : ℝ) / (Fintype.card (DyadicSample J) : ℝ)
        ≤ ((Fintype.card (∀ k : {k // ¬ P k}, DyadicSupport J k.1) *
              ∏ k : {k // P k}, min 5 (Fintype.card (DyadicSupport J k.1)) : ℕ) : ℝ) /
            (Fintype.card (DyadicSample J) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast le_trans hSE_card_le hcover_le)
              hsample_pos.le
      _ = ∏ k : {k // P k}, (((min 5 (Fintype.card (DyadicSupport J k.1)) : ℕ) : ℝ) /
            (Fintype.card (DyadicSupport J k.1) : ℝ)) := by
            rw [hsample_card]; push_cast
            rw [mul_div_mul_left _ _ hnonpiv_pos.ne', Finset.prod_div_distrib]
      _ = ∏ α : Fin (r - 1), (((min 5 (Fintype.card (DyadicSupport J (piv α))) : ℕ) : ℝ) /
            (Fintype.card (DyadicSupport J (piv α)) : ℝ)) :=
            (Fintype.prod_equiv e_piv _ _ fun _ ↦ rfl).symm
      _ ≤ ∏ α : Fin (r - 1), 10 * min 1 ((J : ℝ) / ((v α - u α : ℕ) : ℝ)) := by
            gcongr with α; rw [card_dyadicSupport]
            exact slab_prob_factor_le hJ (Nat.sub_pos_of_lt (huv α))
              (by simpa [card_dyadicInterval] using hpiv_card α)

/-- Existential-constant form of the weighted gap rank estimate. -/
theorem exists_const_prob_roundedHeight_gap_eq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (J r : ℕ) (i : Fin r → ℕ), StrictMono i →
      (∀ α : Fin r, i α < coarseBlockCount J) → ∀ c : Fin (r - 1) → ℝ,
      (dyadicMeasure J).real
        {ω : DyadicSample J | ∀ α : Fin (r - 1),
          ((roundedHeight J ω (i ⟨α.1 + 1, by omega⟩) -
            roundedHeight J ω (i ⟨α.1, by omega⟩) : ℤ) : ℝ) = c α} ≤
        ∏ α : Fin (r - 1),
          C * min 1 ((J : ℝ) / ((i ⟨α.1 + 1, by omega⟩ - i ⟨α.1, by omega⟩ : ℕ) : ℝ)) :=
  ⟨10, by norm_num, prob_roundedHeight_gap_eq_le⟩

end Papers.arxiv_2607_02832
