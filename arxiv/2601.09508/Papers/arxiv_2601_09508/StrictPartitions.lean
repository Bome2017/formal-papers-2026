module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Papers.arxiv_2601_09508.BoundedSampler
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ZetaValues

/-!
# Strict Partitions, Young Diagrams, and Boltzmann Expected-Size Asymptotics (Example 8, Part 1)

This module formalizes the combinatorial setup, Boltzmann expectations, and expected-size
asymptotics of Section 4, Example 8 (, `main.tex`, lines 252–271) of
Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`).

We formalize:
1. **Young diagram upper envelope and canonical `YoungDiagram` bridge**: `youngDiagramUpper γ x =
   ∑ n ∈ γ, if x ≤ n then 1 else 0`, its single- and two-parameter rescalings
   `vershikRescaledYoungDiagram` and `rescaledYoungDiagram`, and its exact correspondence with
   Mathlib's `YoungDiagram` (`powersetSize_rowLens_toFinset_eq_card` and
   `youngDiagramUpper_rowLens_toFinset_eq_colLen`).
2. **Instantiation of Algorithm 1 and Boltzmann expectations on `(ℕ, id)`**: level sets
   `𝒜_n = {n}` and counting sequence `a_n = 1`, exact Boltzmann sampling via `boundedAlgoSampler`,
   `(boundedAlgoLambdaBar 1 z : ℝ) = strictPartitionLambdaBar z`, and exact integral formulas for
   both `youngDiagramUpper` (`integral_youngDiagramUpper_powersetBoltzmannModel_nat_id`) and
   `boltzmannExpectedSize` (`boltzmannExpectedSize_strictPartition_eq_tsum`).
3. **True Boltzmann expected-size asymptotic**: `𝔼_z(N) ~ π^2 / (12 * (1 - z)^2)` as `z → 1⁻`
   (`tendsto_mul_sq_boltzmannExpectedSize_strictPartition_exp` and
   `boltzmannExpectedSize_strictPartition_isEquivalent`), derived via `hasSum_zeta_two`.

## Main declarations

* `Papers.arxiv_2601_09508.youngDiagramUpper`,
  `Papers.arxiv_2601_09508.powersetSize_rowLens_toFinset_eq_card`,
  `Papers.arxiv_2601_09508.youngDiagramUpper_rowLens_toFinset_eq_colLen`,
  `Papers.arxiv_2601_09508.vershikRescaledYoungDiagram`,
  `Papers.arxiv_2601_09508.rescaledYoungDiagram`.
* `Papers.arxiv_2601_09508.combCountingSeq_nat_id`,
  `Papers.arxiv_2601_09508.prob_thinnedOutputFinset_nat_id`,
  `Papers.arxiv_2601_09508.strictPartitionLambdaBar`,
  `Papers.arxiv_2601_09508.boundedAlgoLambdaBar_one_eq_strictPartitionLambdaBar`,
  `Papers.arxiv_2601_09508.strictPartitionExpectedYoungDiagram`,
  `Papers.arxiv_2601_09508.integral_youngDiagramUpper_powersetBoltzmannModel_nat_id`,
  `Papers.arxiv_2601_09508.boltzmannExpectedSize_strictPartition_eq_tsum`,
  `Papers.arxiv_2601_09508.tendsto_mul_sq_boltzmannExpectedSize_strictPartition_exp`,
  `Papers.arxiv_2601_09508.boltzmannExpectedSize_strictPartition_isEquivalent`.

## Source correspondence

* Section 4, Example 8 (, `main.tex`, lines 252–270) ↔
  `youngDiagramUpper`, `youngDiagramUpper_rowLens_toFinset_eq_colLen`, `combCountingSeq_nat_id`,
  `prob_thinnedOutputFinset_nat_id`, `integral_youngDiagramUpper_powersetBoltzmannModel_nat_id`,
  `boltzmannExpectedSize_strictPartition_eq_tsum`,
  `boltzmannExpectedSize_strictPartition_isEquivalent`.
* Section 4, Example 9 (, `main.tex`, lines 354–356) ↔ `rescaledYoungDiagram`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Young diagram upper envelope, rescalings, and canonical `YoungDiagram` bridge -/

/-- The upper bound `Y(x) = ∑_{n ≥ x} ν'_n` of the Young diagram of a strict partition represented
as a finite subset `γ : Finset ℕ`. -/
def youngDiagramUpper (γ : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ γ, if x ≤ (n : ℝ) then 1 else 0

theorem youngDiagramUpper_def (γ : Finset ℕ) (x : ℝ) :
    youngDiagramUpper γ x = ∑ n ∈ γ, if x ≤ (n : ℝ) then 1 else 0 := (rfl)

@[simp, grind =]
theorem youngDiagramUpper_empty (x : ℝ) : youngDiagramUpper ∅ x = 0 := by
  simp [youngDiagramUpper_def]

/-- `youngDiagramUpper γ x` equals the cardinality of `{n ∈ γ | x ≤ n}` as a real number. -/
theorem youngDiagramUpper_eq_card_filter (γ : Finset ℕ) (x : ℝ) :
    youngDiagramUpper γ x = ((γ.filter (fun n : ℕ ↦ x ≤ (n : ℝ))).card : ℝ) := by
  rw [youngDiagramUpper_def, Finset.sum_boole]

/-- `youngDiagramUpper γ x` is nonnegative. -/
theorem youngDiagramUpper_nonneg (γ : Finset ℕ) (x : ℝ) : 0 ≤ youngDiagramUpper γ x := by
  rw [youngDiagramUpper_eq_card_filter]; positivity

/-- For `x ≤ 0`, `youngDiagramUpper γ x` equals the number of parts `γ.card`. -/
theorem youngDiagramUpper_of_nonpos (γ : Finset ℕ) {x : ℝ} (hx : x ≤ 0) :
    youngDiagramUpper γ x = (γ.card : ℝ) := by
  rw [youngDiagramUpper_eq_card_filter, Finset.filter_true_of_mem]
  exact fun n _ ↦ hx.trans (Nat.cast_nonneg n)

@[simp, grind =]
theorem youngDiagramUpper_zero (γ : Finset ℕ) : youngDiagramUpper γ 0 = (γ.card : ℝ) :=
  youngDiagramUpper_of_nonpos γ le_rfl

/-- `youngDiagramUpper γ x` is bounded above by the total number of parts `γ.card`. -/
theorem youngDiagramUpper_le_card (γ : Finset ℕ) (x : ℝ) :
    youngDiagramUpper γ x ≤ (γ.card : ℝ) := by
  rw [youngDiagramUpper_eq_card_filter]
  exact_mod_cast Finset.card_filter_le γ (fun n : ℕ ↦ x ≤ (n : ℝ))

/-- `youngDiagramUpper γ` is antitone on `ℝ`. -/
theorem youngDiagramUpper_antitone (γ : Finset ℕ) : Antitone (youngDiagramUpper γ) := by
  intro x y hxy
  rw [youngDiagramUpper_def, youngDiagramUpper_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (hxy.trans h1))
  · exact zero_le_one
  · exact le_rfl

/-- For any `YoungDiagram` `μ` with distinct row lengths (`μ.rowLens.Nodup`), the additive powerset
size of `μ.rowLens.toFinset` equals the cell count `μ.card`. -/
theorem powersetSize_rowLens_toFinset_eq_card (μ : YoungDiagram) (hstrict : μ.rowLens.Nodup) :
    powersetSize id μ.rowLens.toFinset = μ.card := by
  rw [powersetSize_def, List.sum_toFinset id hstrict, List.map_id, μ.sum_rowLens_eq_card]

/-- For any `YoungDiagram` `μ` with distinct row lengths (`μ.rowLens.Nodup`) and column index
`j : ℕ`, `youngDiagramUpper μ.rowLens.toFinset (j + 1)` equals the `j`-th column height
`μ.colLen j`. -/
theorem youngDiagramUpper_rowLens_toFinset_eq_colLen (μ : YoungDiagram)
    (hstrict : μ.rowLens.Nodup) (j : ℕ) :
    youngDiagramUpper μ.rowLens.toFinset ((j : ℝ) + 1) = (μ.colLen j : ℝ) := by
  rw [youngDiagramUpper_eq_card_filter]
  congr 1
  symm
  rw [← Finset.card_range (μ.colLen j)]
  refine Finset.card_bij (fun i _ ↦ μ.rowLen i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    have hlen : i < μ.rowLens.length := by
      rw [μ.length_rowLens]
      exact lt_of_lt_of_le hi (μ.colLen_anti 0 j (Nat.zero_le j))
    have hmem : μ.rowLen i ∈ μ.rowLens.toFinset :=
      List.mem_toFinset.mpr (μ.get_rowLens (h := hlen) ▸ List.getElem_mem hlen)
    have hlt : j < μ.rowLen i := μ.mem_iff_lt_rowLen.mp (μ.mem_iff_lt_colLen.mpr hi)
    exact Finset.mem_filter.mpr ⟨hmem, by exact_mod_cast Nat.succ_le_of_lt hlt⟩
  · intro i₁ hi₁ i₂ hi₂ hEq
    rw [Finset.mem_range] at hi₁ hi₂
    have hlen₁ : i₁ < μ.rowLens.length := by
      rw [μ.length_rowLens]
      exact lt_of_lt_of_le hi₁ (μ.colLen_anti 0 j (Nat.zero_le j))
    have hlen₂ : i₂ < μ.rowLens.length := by
      rw [μ.length_rowLens]
      exact lt_of_lt_of_le hi₂ (μ.colLen_anti 0 j (Nat.zero_le j))
    have hget : μ.rowLens[i₁] = μ.rowLens[i₂] := by rw [μ.get_rowLens, μ.get_rowLens, hEq]
    exact (List.Nodup.getElem_inj_iff hstrict).mp hget
  · intro n hn
    rw [Finset.mem_filter, List.mem_toFinset] at hn
    rcases List.mem_iff_getElem.mp hn.1 with ⟨i, hi_len, rfl⟩
    have hrow : μ.rowLen i = μ.rowLens[i] := (μ.get_rowLens (h := hi_len)).symm
    have hlt : j < μ.rowLen i := by
      rw [hrow]
      exact Nat.lt_of_succ_le (by exact_mod_cast hn.2)
    have hi_col : i < μ.colLen j := μ.mem_iff_lt_colLen.mp (μ.mem_iff_lt_rowLen.mpr hlt)
    exact ⟨i, Finset.mem_range.mpr hi_col, hrow⟩

/-- Single-parameter Vershik-rescaled Young diagram `(1 / √eN) * Y(√eN * x)`. -/
def vershikRescaledYoungDiagram (eN : ℝ) (γ : Finset ℕ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt eN) * youngDiagramUpper γ (Real.sqrt eN * x)

theorem vershikRescaledYoungDiagram_def (eN : ℝ) (γ : Finset ℕ) (x : ℝ) :
    vershikRescaledYoungDiagram eN γ x =
      (1 / Real.sqrt eN) * youngDiagramUpper γ (Real.sqrt eN * x) := (rfl)

/-- `vershikRescaledYoungDiagram` is nonnegative. -/
theorem vershikRescaledYoungDiagram_nonneg (eN : ℝ) (γ : Finset ℕ) (x : ℝ) :
    0 ≤ vershikRescaledYoungDiagram eN γ x :=
  mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg eN)) (youngDiagramUpper_nonneg γ _)

@[simp, grind =]
theorem vershikRescaledYoungDiagram_zero (eN : ℝ) (γ : Finset ℕ) :
    vershikRescaledYoungDiagram eN γ 0 = (γ.card : ℝ) / Real.sqrt eN := by
  simp [vershikRescaledYoungDiagram_def, div_eq_inv_mul]

/-- `vershikRescaledYoungDiagram eN γ` is antitone on `ℝ`. -/
theorem vershikRescaledYoungDiagram_antitone (eN : ℝ) (γ : Finset ℕ) :
    Antitone (vershikRescaledYoungDiagram eN γ) := by
  intro x y hxy
  rw [vershikRescaledYoungDiagram_def, vershikRescaledYoungDiagram_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Real.sqrt_nonneg eN))
  exact youngDiagramUpper_antitone γ (mul_le_mul_of_nonneg_left hxy (Real.sqrt_nonneg eN))

/-- Two-parameter rescaled Young diagram `Ỹ(x) = (1 / eM) * Y(2 * eN * x / eM)`. -/
def rescaledYoungDiagram (eM eN : ℝ) (γ : Finset ℕ) (x : ℝ) : ℝ :=
  (1 / eM) * youngDiagramUpper γ (2 * eN * x / eM)

theorem rescaledYoungDiagram_def (eM eN : ℝ) (γ : Finset ℕ) (x : ℝ) :
    rescaledYoungDiagram eM eN γ x =
      (1 / eM) * youngDiagramUpper γ (2 * eN * x / eM) := (rfl)

/-- For `0 ≤ eM`, `rescaledYoungDiagram eM eN γ x` is nonnegative. -/
theorem rescaledYoungDiagram_nonneg {eM : ℝ} (heM : 0 ≤ eM) (eN : ℝ) (γ : Finset ℕ) (x : ℝ) :
    0 ≤ rescaledYoungDiagram eM eN γ x :=
  mul_nonneg (div_nonneg zero_le_one heM) (youngDiagramUpper_nonneg γ _)

@[simp, grind =]
theorem rescaledYoungDiagram_zero (eM eN : ℝ) (γ : Finset ℕ) :
    rescaledYoungDiagram eM eN γ 0 = (γ.card : ℝ) / eM := by
  simp [rescaledYoungDiagram_def, div_eq_inv_mul]

/-- For `0 ≤ eM` and `0 ≤ eN`, `rescaledYoungDiagram eM eN γ` is antitone on `ℝ`. -/
theorem rescaledYoungDiagram_antitone {eM eN : ℝ} (heM : 0 ≤ eM) (heN : 0 ≤ eN)
    (γ : Finset ℕ) : Antitone (rescaledYoungDiagram eM eN γ) := by
  intro x y hxy
  rw [rescaledYoungDiagram_def, rescaledYoungDiagram_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one heM)
  refine youngDiagramUpper_antitone γ (div_le_div_of_nonneg_right ?_ heM)
  exact mul_le_mul_of_nonneg_left hxy (mul_nonneg zero_le_two heN)

/-! ### Asymptotic helpers for `1 - exp(-g x)` as `g x → 0` -/

private lemma hasDerivAt_one_sub_exp_neg_zero :
    HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) 1 0 := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) 0 := by
    convert (hasDerivAt_id (0 : ℝ)).neg with x; rfl
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-0) * (-1)) 0 := h1.exp
  have h3 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-u)) (0 - Real.exp (-0) * (-1)) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
  simpa using h3

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) (𝓝[≠] 0) (𝓝 1) := by
  simpa [smul_eq_mul, inv_mul_eq_div] using hasDerivAt_one_sub_exp_neg_zero.tendsto_slope_zero

/-- If `g → 0` and eventually `g x ≠ 0` along `l`, then `(1 - exp (-g x)) ~[l] g x`. -/
theorem isEquivalent_one_sub_exp_neg {α : Type*} {l : Filter α} {g : α → ℝ}
    (hg0 : Tendsto g l (𝓝 0)) (hgnz : ∀ᶠ x in l, g x ≠ 0) :
    (fun x ↦ 1 - Real.exp (-g x)) ~[l] g :=
  isEquivalent_of_tendsto_one
    (tendsto_one_sub_exp_neg_div.comp (tendsto_nhdsWithin_iff.mpr ⟨hg0, hgnz⟩))

/-! ### Instantiation of `boundedAlgoSampler` and Boltzmann expectations on `(ℕ, id)` -/

@[simp]
theorem combLevelSet_nat_id (n : ℕ) : combLevelSet (id : ℕ → ℕ) n = {n} := by
  ext m; simp [combLevelSet_def]

/-- Every level set `{n}` of `(ℕ, id)` is finite. -/
theorem finite_combLevelSet_nat_id (n : ℕ) : (combLevelSet (id : ℕ → ℕ) n).Finite := by
  rw [combLevelSet_nat_id]; exact Set.finite_singleton n

/-- The counting sequence of `(ℕ, id)` is identically `a_n = 1`. -/
theorem combCountingSeq_nat_id (n : ℕ) : combCountingSeq (id : ℕ → ℕ) n = 1 := by
  rw [combCountingSeq_def, combLevelSet_nat_id, Set.ncard_singleton]

/-- Concrete instantiation of `boundedAlgoSampler` (`aBar = 1`) on `(ℕ, id)` for `0 < z < 1`. -/
theorem prob_thinnedOutputFinset_nat_id {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (γ : Finset ℕ) :
    (boundedAlgoSampler (id : ℕ → ℕ) 1 finite_combLevelSet_nat_id
      (fun n ↦ by simp) hz0.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option ℕ)) ↦ (ω.2 k).val) ω = γ} =
      powersetBoltzmannPMF (id : ℕ → ℕ) z γ :=
  prob_thinnedOutputFinset_boundedAlgoSampler _ 1 _ _ hz0 hz1 γ

/-- The expected number of `for`-loop iterations `λ̄ = 1 / (1 - z)` for strict partitions
(`ā = 1`). -/
def strictPartitionLambdaBar (z : ℝ) : ℝ := 1 / (1 - z)

theorem strictPartitionLambdaBar_def (z : ℝ) : strictPartitionLambdaBar z = 1 / (1 - z) := (rfl)

/-- For `z < 1`, `(boundedAlgoLambdaBar 1 z : ℝ)` coincides with `strictPartitionLambdaBar z`. -/
theorem boundedAlgoLambdaBar_one_eq_strictPartitionLambdaBar {z : ℝ} (hz1 : z < 1) :
    (boundedAlgoLambdaBar 1 z : ℝ) = strictPartitionLambdaBar z := by
  rw [boundedAlgoLambdaBar_coe 1 hz1, strictPartitionLambdaBar_def, NNReal.coe_one]

/-- The expected Young diagram `𝔼_z[Y(x)] = ∑_{n ≥ x} z^n / (1 + z^n)` of a Boltzmann subset of
`ℕ` at parameter `z`. -/
def strictPartitionExpectedYoungDiagram (z x : ℝ) : ℝ :=
  ∑' n : ℕ, if x ≤ (n : ℝ) then z ^ n / (1 + z ^ n) else 0

theorem strictPartitionExpectedYoungDiagram_def (z x : ℝ) :
    strictPartitionExpectedYoungDiagram z x =
      ∑' n : ℕ, if x ≤ (n : ℝ) then z ^ n / (1 + z ^ n) else 0 := (rfl)

/-- Under `powersetBoltzmannModel (id : ℕ → ℕ)` for `0 < z < 1`, the expectation of
`youngDiagramUpper (occupancyFinset ...) x` equals `strictPartitionExpectedYoungDiagram z x`. -/
theorem integral_youngDiagramUpper_powersetBoltzmannModel_nat_id {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (x : ℝ) :
    ∫ ω, youngDiagramUpper
        (occupancyFinset Prod.fst (fun k (ω : OccupancySpace ℕ) ↦ (ω.2 k).val) ω) x
        ∂(powersetBoltzmannModel (id : ℕ → ℕ) hz0
          (summable_log_powerset_of_counting_le_const (id : ℕ → ℕ) finite_combLevelSet_nat_id
            (aBar := 1) (fun n ↦ by simp) hz0.le hz1)) =
      strictPartitionExpectedYoungDiagram z x := by
  let hsum := summable_log_powerset_of_counting_le_const (id : ℕ → ℕ) finite_combLevelSet_nat_id
    (aBar := 1) (fun n ↦ by simp) hz0.le hz1
  let P : Measure (OccupancySpace ℕ) := powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  let M : OccupancySpace ℕ → ℕ := Prod.fst
  let X : ℕ → OccupancySpace ℕ → ℕ := fun k ω ↦ (ω.2 k).val
  have hMod : IsOccupancyModel M X (powersetBoltzmannFreq (id : ℕ → ℕ) z) P :=
    isOccupancyModel_powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  have hLaw : HasLaw M (poissonMeasure (powersetLogGenFun (id : ℕ → ℕ) z).toNNReal) P :=
    hasLaw_fst_powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  let g : ℕ → OccupancySpace ℕ → ℝ :=
    fun n ω ↦ if x ≤ (n : ℝ) then occupancyInd M X n ω else 0
  have hpt (ω : OccupancySpace ℕ) :
      youngDiagramUpper (occupancyFinset M X ω) x = ∑' n : ℕ, g n ω := by
    rw [youngDiagramUpper_def, tsum_eq_sum (s := occupancyFinset M X ω)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hind1 : occupancyInd M X n ω = 1 :=
        (occupancyInd_eq_one_iff M X n ω).mpr ((mem_occupancyFinset_iff M X n ω).mp hn)
      simp [g, hind1]
    · intro n hn
      have hind0 : occupancyInd M X n ω = 0 :=
        (occupancyInd_eq_zero_iff M X n ω).mpr
          (Classical.not_not.mp (mt (mem_occupancyFinset_iff M X n ω).mpr hn))
      simp [g, hind0]
  have hg_nonneg (n : ℕ) (ω : OccupancySpace ℕ) : 0 ≤ g n ω := by
    dsimp [g]
    split_ifs
    · exact occupancyInd_nonneg M X n ω
    · exact le_rfl
  have hg_int (n : ℕ) : Integrable (g n) P := by
    dsimp [g]
    split_ifs
    · exact hMod.integrable_occupancyInd n
    · exact integrable_zero _ _ _
  have hg_eval (n : ℕ) :
      ∫ ω, g n ω ∂P = if x ≤ (n : ℝ) then z ^ n / (1 + z ^ n) else 0 := by
    dsimp [g]
    split_ifs with hx
    · rw [hMod.integral_occupancyInd n, ← hMod.prob_occupancyInd_eq_one n,
        hMod.prob_occupancyInd_eq_one_powersetBoltzmann (id : ℕ → ℕ) hz0 hsum hLaw n]
      rfl
    · simp
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, g n ω ∂P) := by
    refine (summable_geometric_of_lt_one hz0.le hz1).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [hg_eval n]; split_ifs <;> positivity
    · rw [hg_eval n]
      split_ifs
      · exact div_le_self (pow_nonneg hz0.le n) (by linarith [pow_nonneg hz0.le n])
      · exact pow_nonneg hz0.le n
  have hlint : (∑' n : ℕ, ∫⁻ ω, ‖g n ω‖ₑ ∂P) ≠ ⊤ := by
    have hl (n : ℕ) : ∫⁻ ω, ‖g n ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, g n ω ∂P) := by
      have hcongr : (∫⁻ ω, ‖g n ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hg_nonneg n ω)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (Filter.Eventually.of_forall (hg_nonneg n))]
    simp_rw [hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ integral_nonneg (hg_nonneg n)) hsum_int]
    exact ENNReal.ofReal_ne_top
  change ∫ ω, youngDiagramUpper (occupancyFinset M X ω) x ∂P =
    strictPartitionExpectedYoungDiagram z x
  simp_rw [hpt]
  rw [integral_tsum (fun n ↦ (hg_int n).aestronglyMeasurable) hlint,
    strictPartitionExpectedYoungDiagram_def]
  exact tsum_congr hg_eval

/-! ### Exact Boltzmann expected size and `π^2 / (12 * (1 - z)^2)` asymptotic -/

/-- For `0 < z < 1`, the Boltzmann expected size `boltzmannExpectedSize (powersetSize id) z` of
strict partitions equals `∑' n : ℕ, n * (z ^ n / (1 + z ^ n))`. -/
theorem boltzmannExpectedSize_strictPartition_eq_tsum {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z =
      ∑' n : ℕ, (n : ℝ) * (z ^ n / (1 + z ^ n)) := by
  let hsum := summable_log_powerset_of_counting_le_const (id : ℕ → ℕ) finite_combLevelSet_nat_id
    (aBar := 1) (fun n ↦ by simp) hz0.le hz1
  let P : Measure (OccupancySpace ℕ) := powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  let M : OccupancySpace ℕ → ℕ := Prod.fst
  let X : ℕ → OccupancySpace ℕ → ℕ := fun k ω ↦ (ω.2 k).val
  have hMod : IsOccupancyModel M X (powersetBoltzmannFreq (id : ℕ → ℕ) z) P :=
    isOccupancyModel_powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  have hLaw : HasLaw M (poissonMeasure (powersetLogGenFun (id : ℕ → ℕ) z).toNNReal) P :=
    hasLaw_fst_powersetBoltzmannModel (id : ℕ → ℕ) hz0 hsum
  let g : ℕ → OccupancySpace ℕ → ℝ := fun n ω ↦ (n : ℝ) * occupancyInd M X n ω
  have hpt (ω : OccupancySpace ℕ) :
      (powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ) = ∑' n : ℕ, g n ω := by
    rw [powersetSize_def, Nat.cast_sum, tsum_eq_sum (s := occupancyFinset M X ω)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hind1 : occupancyInd M X n ω = 1 :=
        (occupancyInd_eq_one_iff M X n ω).mpr ((mem_occupancyFinset_iff M X n ω).mp hn)
      simp [g, hind1]
    · intro n hn
      have hind0 : occupancyInd M X n ω = 0 :=
        (occupancyInd_eq_zero_iff M X n ω).mpr
          (Classical.not_not.mp (mt (mem_occupancyFinset_iff M X n ω).mpr hn))
      simp [g, hind0]
  have hg_nonneg (n : ℕ) (ω : OccupancySpace ℕ) : 0 ≤ g n ω :=
    mul_nonneg (Nat.cast_nonneg n) (occupancyInd_nonneg M X n ω)
  have hg_int (n : ℕ) : Integrable (g n) P := (hMod.integrable_occupancyInd n).const_mul (n : ℝ)
  have hg_eval (n : ℕ) : ∫ ω, g n ω ∂P = (n : ℝ) * (z ^ n / (1 + z ^ n)) := by
    dsimp [g]
    rw [integral_const_mul, hMod.integral_occupancyInd n, ← hMod.prob_occupancyInd_eq_one n,
      hMod.prob_occupancyInd_eq_one_powersetBoltzmann (id : ℕ → ℕ) hz0 hsum hLaw n]
    rfl
  have hnorm_z : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, g n ω ∂P) := by
    refine (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_z).summable.of_nonneg_of_le
      (fun n ↦ by rw [hg_eval n]; positivity) fun n ↦ ?_
    rw [hg_eval n]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (pow_nonneg hz0.le n) (by linarith [pow_nonneg hz0.le n])) (Nat.cast_nonneg n)
  have hlint : (∑' n : ℕ, ∫⁻ ω, ‖g n ω‖ₑ ∂P) ≠ ⊤ := by
    have hl (n : ℕ) : ∫⁻ ω, ‖g n ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, g n ω ∂P) := by
      have hcongr : (∫⁻ ω, ‖g n ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (g n ω) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hg_nonneg n ω)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hg_int n)
        (Filter.Eventually.of_forall (hg_nonneg n))]
    simp_rw [hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hg_nonneg n)) hsum_int]
    exact ENNReal.ofReal_ne_top
  let P_out : Measure (Finset ℕ) := Measure.map (occupancyFinset M X) P
  let φ : Finset ℕ → ℝ := fun γ ↦ (powersetSize (id : ℕ → ℕ) γ : ℝ)
  have hmeas_φ : Measurable φ := fun s _ ↦
    Set.Countable.measurableSet (Set.to_countable (φ ⁻¹' s))
  have hint_tot :
      Integrable (fun ω ↦ (powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ)) P := by
    have hmeas_tot : Measurable (fun ω ↦ (powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ)) :=
      hmeas_φ.comp hMod.measurable_occupancyFinset
    refine ⟨hmeas_tot.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hle : (∫⁻ ω, ‖(powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ)‖ₑ ∂P) ≤
        ∑' n : ℕ, ∫⁻ ω, ‖g n ω‖ₑ ∂P := by
      rw [← lintegral_tsum fun n ↦ (hg_int n).aestronglyMeasurable.eNorm]
      refine lintegral_mono fun ω ↦ ?_
      have h1 : ‖(powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ)‖ₑ =
          ENNReal.ofReal (∑' n : ℕ, g n ω) := by
        rw [← hpt ω, Real.eNorm_eq_ofReal (Nat.cast_nonneg _)]
      have hsum_ω : Summable (fun n : ℕ ↦ g n ω) := by
        refine summable_of_ne_finset_zero (s := occupancyFinset M X ω) fun n hn ↦ ?_
        have hind0 : occupancyInd M X n ω = 0 :=
          (occupancyInd_eq_zero_iff M X n ω).mpr
            (Classical.not_not.mp (mt (mem_occupancyFinset_iff M X n ω).mpr hn))
        simp [g, hind0]
      rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nonneg n ω) hsum_ω]
      exact le_of_eq (tsum_congr fun n ↦ (Real.eNorm_eq_ofReal (hg_nonneg n ω)).symm)
    exact lt_of_le_of_lt hle hlint.lt_top
  have hint_out : Integrable φ P_out :=
    (integrable_map_measure hmeas_φ.aestronglyMeasurable
      hMod.measurable_occupancyFinset.aemeasurable).mpr hint_tot
  have hmap_int : ∫ ω, φ (occupancyFinset M X ω) ∂P = ∫ γ, φ γ ∂P_out :=
    (integral_map hMod.measurable_occupancyFinset.aemeasurable hmeas_φ.aestronglyMeasurable).symm
  have hcnt_int : ∫ γ, φ γ ∂P_out = boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z := by
    rw [integral_countable hint_out, boltzmannExpectedSize_def]
    refine tsum_congr fun γ ↦ ?_
    have hmass : P_out.real {γ} = boltzmannWeight (powersetSize (id : ℕ → ℕ)) z γ := by
      rw [boltzmannWeight_powersetSize_eq_powersetBoltzmannPMF (id : ℕ → ℕ) hz0.le hsum γ]
      exact map_occupancyFinset_powersetBoltzmannModel_real_singleton (id : ℕ → ℕ) hz0 hsum γ
    rw [smul_eq_mul, hmass, mul_comm]
  rw [← hcnt_int, ← hmap_int]
  change ∫ ω, (powersetSize (id : ℕ → ℕ) (occupancyFinset M X ω) : ℝ) ∂P = _
  simp_rw [hpt]
  rw [integral_tsum (fun n ↦ (hg_int n).aestronglyMeasurable) hlint]
  exact tsum_congr hg_eval

private lemma tsum_succ_mul_pow_div_one_sub_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (1 - z ^ (n + 1)))) =
      ∑' k : ℕ, z ^ (k + 1) / (1 - z ^ (k + 1)) ^ 2 := by
  let f : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + 1 : ℕ) : ℝ) * z ^ ((p.1 + 1) * (p.2 + 1))
  have hf_nonneg : 0 ≤ f := fun ⟨n, k⟩ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0.le _)
  have hrow (n : ℕ) : HasSum (fun k : ℕ ↦ f (n, k))
      (((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (1 - z ^ (n + 1)))) := by
    have hzn1 : z ^ (n + 1) < 1 := pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero n)
    have hgeom := ((hasSum_geometric_of_lt_one (pow_nonneg hz0.le _) hzn1).mul_left
      (z ^ (n + 1))).mul_left ((n + 1 : ℕ) : ℝ)
    rw [← div_eq_mul_inv] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    dsimp [f]
    rw [pow_mul, pow_succ']
  have hcol (k : ℕ) : HasSum (fun n : ℕ ↦ f (n, k))
      (z ^ (k + 1) / (1 - z ^ (k + 1)) ^ 2) := by
    have hzk1 : ‖z ^ (k + 1)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (pow_pos hz0 _)]
      exact pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero k)
    have hch := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hzk1).mul_left (z ^ (k + 1))
    rw [mul_one_div] at hch
    refine hch.congr_fun fun n ↦ ?_
    dsimp [f]
    rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_comm (n + 1) (k + 1), pow_mul,
      pow_succ']
    ring
  have hsum_col : Summable (fun k : ℕ ↦ z ^ (k + 1) / (1 - z ^ (k + 1)) ^ 2) := by
    refine ((summable_geometric_of_lt_one hz0.le hz1).mul_left
      (z / (1 - z) ^ 2)).of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
    have hpow_le : z ^ (k + 1) ≤ z := by
      simpa using pow_le_pow_of_le_one hz0.le hz1.le (Nat.succ_le_succ (Nat.zero_le k))
    have h1z : 1 - z ≤ 1 - z ^ (k + 1) := by linarith
    have hden : (1 - z) ^ 2 ≤ (1 - z ^ (k + 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1z 2
    calc
      z ^ (k + 1) / (1 - z ^ (k + 1)) ^ 2
          ≤ z ^ (k + 1) / (1 - z) ^ 2 :=
        div_le_div_of_nonneg_left (pow_nonneg hz0.le _) (sq_pos_of_pos (by linarith)) hden
      _ = z / (1 - z) ^ 2 * z ^ k := by rw [pow_succ']; ring
  have hswap : Summable (Function.uncurry fun k n ↦ f (n, k)) :=
    (summable_prod_of_nonneg fun ⟨k, n⟩ ↦ hf_nonneg (n, k)).mpr
      ⟨fun k ↦ (hcol k).summable, hsum_col.congr fun k ↦ ((hcol k).tsum_eq).symm⟩
  rw [← (tsum_congr fun n ↦ (hrow n).tsum_eq), ← (tsum_congr fun k ↦ (hcol k).tsum_eq)]
  exact hswap.tsum_comm

private lemma two_mul_le_exp_sub_exp_neg {w : ℝ} (hw : 0 ≤ w) :
    2 * w ≤ Real.exp w - Real.exp (-w) := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hderiv : ∀ u : ℝ, HasDerivAt φ (Real.exp u + Real.exp (-u) - 2) u := fun u ↦ by
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := by
      convert (hasDerivAt_id u).neg with x; rfl
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp x - Real.exp (-x))
        (Real.exp u - Real.exp (-u) * (-1)) u := (Real.hasDerivAt_exp u).sub hneg.exp
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    convert h1.sub h2 using 1
    ring
  have hmono : Monotone φ := by
    refine monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt) fun u ↦ ?_
    rw [(hderiv u).deriv]
    have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
    have hexp : (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 =
        Real.exp u + Real.exp (-u) - 2 := by
      calc
        (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2
            = Real.exp (u / 2) * Real.exp (u / 2) +
                Real.exp (-(u / 2)) * Real.exp (-(u / 2)) -
                2 * (Real.exp (u / 2) * Real.exp (-(u / 2))) := by ring
        _ = Real.exp u + Real.exp (-u) - 2 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          have h1 : u / 2 + u / 2 = u := add_halves u
          have h2 : -(u / 2) + -(u / 2) = -u := by ring
          have h3 : u / 2 + -(u / 2) = 0 := add_neg_cancel (u / 2)
          rw [h1, h2, h3, Real.exp_zero, mul_one]
    linarith
  have h0 : φ 0 ≤ φ w := hmono hw
  dsimp [φ] at h0
  simp only [Real.exp_zero, neg_zero, mul_zero, sub_self] at h0
  linarith

private lemma tendsto_tsum_boltzmann_aux :
    Tendsto (fun t : ℝ ↦
        t ^ 2 * ∑' k : ℕ, (Real.exp (-t)) ^ (k + 1) / (1 - (Real.exp (-t)) ^ (k + 1)) ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  let f : ℝ → ℕ → ℝ := fun t k ↦
    t ^ 2 * ((Real.exp (-t)) ^ (k + 1) / (1 - (Real.exp (-t)) ^ (k + 1)) ^ 2)
  have hzeta : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have hz := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using hz
  have hlim : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, f t k) (𝓝[>] 0)
      (𝓝 (∑' k : ℕ, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    refine tendsto_tsum_of_dominated_convergence hzeta.summable (fun k ↦ ?_) ?_
    · set m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hmt : Tendsto (fun t : ℝ ↦ m * t) (𝓝[>] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun t : ℝ ↦ m * t) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          exact (mul_pos hm_pos ht).ne'
      have hquot :
          Tendsto (fun t : ℝ ↦ (m * t / (1 - Real.exp (-(m * t)))) ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hinv := (tendsto_one_sub_exp_neg_div.comp hmt).inv₀ one_ne_zero
        simpa [inv_div] using hinv.pow 2
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(m * t)) / m ^ 2) (𝓝[>] 0) (𝓝 (1 / m ^ 2)) := by
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(m * t)) / m ^ 2) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hprod := hexp.mul hquot
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp [f]
      have hpow : (Real.exp (-t)) ^ (k + 1) = Real.exp (-(m * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [m]; ring
      have hden : 1 - Real.exp (-(m * t)) ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hm_pos ht))).ne'
      have hm_ne : m ≠ 0 := hm_pos.ne'
      rw [hpow]
      field_simp
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
      set m : ℝ := ((k + 1 : ℕ) : ℝ)
      have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.succ_pos k)
      have hpow : (Real.exp (-t)) ^ (k + 1) = Real.exp (-(m * t)) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp [m]; ring
      have hf_pos : 0 ≤ f t k := by dsimp [f]; rw [hpow]; positivity
      rw [Real.norm_of_nonneg hf_pos]
      dsimp [f]
      rw [hpow]
      have hw : 0 ≤ m * t / 2 := by positivity
      have hsh := two_mul_le_exp_sub_exp_neg hw
      have hmt_le : m * t ≤ Real.exp (m * t / 2) - Real.exp (-(m * t / 2)) := by linarith
      have hsq_le : (m * t) ^ 2 * Real.exp (-(m * t)) ≤ (1 - Real.exp (-(m * t))) ^ 2 := by
        have h1 : (m * t) ^ 2 ≤ (Real.exp (m * t / 2) - Real.exp (-(m * t / 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmt_le 2
        have hmul_le := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(m * t))).le
        refine hmul_le.trans_eq ?_
        have hprod : (Real.exp (m * t / 2) - Real.exp (-(m * t / 2))) *
            Real.exp (-(m * t / 2)) = 1 - Real.exp (-(m * t)) := by
          rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
          have ha : m * t / 2 + -(m * t / 2) = 0 := add_neg_cancel _
          have hb : -(m * t / 2) + -(m * t / 2) = -(m * t) := by ring
          rw [ha, hb, Real.exp_zero]
        have hexp_sq : Real.exp (-(m * t / 2)) ^ 2 = Real.exp (-(m * t)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc
          (Real.exp (m * t / 2) - Real.exp (-(m * t / 2))) ^ 2 * Real.exp (-(m * t))
              = ((Real.exp (m * t / 2) - Real.exp (-(m * t / 2))) *
                  Real.exp (-(m * t / 2))) ^ 2 := by rw [mul_pow, hexp_sq]
          _ = (1 - Real.exp (-(m * t))) ^ 2 := by rw [hprod]
      have hden_pos : 0 < (1 - Real.exp (-(m * t))) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hm_pos ht))))
      rw [mul_div_assoc', div_le_div_iff₀ hden_pos (sq_pos_of_pos hm_pos)]
      linarith [show (m * t) ^ 2 * Real.exp (-(m * t)) = t ^ 2 * Real.exp (-(m * t)) * m ^ 2 by
        ring]
  rw [hzeta.tsum_eq] at hlim
  refine hlim.congr' (Eventually.of_forall fun t ↦ ?_)
  dsimp [f]
  rw [tsum_mul_left]

/-- As `t → 0⁺`, `t ^ 2 * boltzmannExpectedSize (powersetSize id) (exp (-t)) → π ^ 2 / 12`. -/
theorem tendsto_mul_sq_boltzmannExpectedSize_strictPartition_exp :
    Tendsto (fun t : ℝ ↦
        t ^ 2 * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) (Real.exp (-t)))
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 12)) := by
  have h1 := tendsto_tsum_boltzmann_aux
  have h2 : Tendsto (fun t : ℝ ↦
      2 * t ^ 2 * ∑' k : ℕ, (Real.exp (-(2 * t))) ^ (k + 1) /
        (1 - (Real.exp (-(2 * t))) ^ (k + 1)) ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (Real.pi ^ 2 / 6))) := by
    have hmul2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℝ ↦ (2 : ℝ) * t) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_pos two_pos ht
    have hcomp := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (h1.comp hmul2)
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp [Function.comp_def]
    ring
  have hdiff := h1.sub h2
  have hval : Real.pi ^ 2 / 6 - (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
  rw [hval] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hz0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hz1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hz2_0 : 0 < Real.exp (-(2 * t)) := Real.exp_pos _
  have hz2_1 : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [boltzmannExpectedSize_strictPartition_eq_tsum hz0 hz1,
    ← tsum_succ_mul_pow_div_one_sub_eq hz0 hz1,
    ← tsum_succ_mul_pow_div_one_sub_eq hz2_0 hz2_1]
  set z := Real.exp (-t)
  have hz_sq : Real.exp (-(2 * t)) = z ^ 2 := by
    dsimp [z]; rw [← Real.exp_nat_mul]; ring_nf
  rw [hz_sq]
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  have hsum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (1 - z ^ (n + 1)))) := by
    refine ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).summable.mul_left
      (z / (1 - z))).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
    · have hlt : z ^ (n + 1) < 1 := pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero n)
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg hz0.le _) (by linarith))
    · rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      have hpow_le : z ^ (n + 1) ≤ z := by
        simpa using pow_le_pow_of_le_one hz0.le hz1.le (Nat.succ_le_succ (Nat.zero_le n))
      have hden : 1 - z ≤ 1 - z ^ (n + 1) := by linarith
      calc
        ((n : ℝ) + 1) * (z ^ (n + 1) / (1 - z ^ (n + 1)))
            ≤ ((n : ℝ) + 1) * (z ^ (n + 1) / (1 - z)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (pow_nonneg hz0.le _) (by linarith) hden
        _ = z / (1 - z) * (((n : ℝ) + 1) * z ^ n) := by rw [pow_succ']; ring
  have hnorm2 : ‖z ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hz0)]
    exact pow_lt_one₀ hz0.le hz1 (by norm_num)
  have hsum2 : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * ((z ^ 2) ^ (n + 1) / (1 - (z ^ 2) ^ (n + 1)))) := by
    have hz2_lt : z ^ 2 < 1 := pow_lt_one₀ hz0.le hz1 (by norm_num)
    refine ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm2).summable.mul_left
      (z ^ 2 / (1 - z ^ 2))).of_nonneg_of_le (fun n ↦ ?_) fun n ↦ ?_
    · have hlt : (z ^ 2) ^ (n + 1) < 1 := pow_lt_one₀ (sq_nonneg z) hz2_lt (Nat.succ_ne_zero n)
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg (sq_nonneg z) _) (by linarith))
    · rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
      have hpow_le : (z ^ 2) ^ (n + 1) ≤ z ^ 2 := by
        simpa using pow_le_pow_of_le_one (sq_nonneg z) hz2_lt.le (Nat.succ_le_succ (Nat.zero_le n))
      have hden : 1 - z ^ 2 ≤ 1 - (z ^ 2) ^ (n + 1) := by linarith
      calc
        ((n : ℝ) + 1) * ((z ^ 2) ^ (n + 1) / (1 - (z ^ 2) ^ (n + 1)))
            ≤ ((n : ℝ) + 1) * ((z ^ 2) ^ (n + 1) / (1 - z ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg z) _) (by linarith) hden
        _ = z ^ 2 / (1 - z ^ 2) * (((n : ℝ) + 1) * (z ^ 2) ^ n) := by rw [pow_succ']; ring
  have hsum_plus : Summable (fun n : ℕ ↦ (n : ℝ) * (z ^ n / (1 + z ^ n))) := by
    refine (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.of_nonneg_of_le
      (fun n ↦ by positivity) fun n ↦
        mul_le_mul_of_nonneg_left
          (div_le_self (pow_nonneg hz0.le n) (by linarith [pow_nonneg hz0.le n]))
          (Nat.cast_nonneg n)
  rw [← Summable.sum_add_tsum_nat_add 1 hsum_plus, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have halg : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (1 + z ^ (n + 1)))) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (z ^ (n + 1) / (1 - z ^ (n + 1)))) -
        2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((z ^ 2) ^ (n + 1) / (1 - (z ^ 2) ^ (n + 1))) := by
    rw [← tsum_mul_left, ← hsum1.tsum_sub (hsum2.mul_left 2)]
    refine tsum_congr fun n ↦ ?_
    set x := z ^ (n + 1)
    have hx_lt : x < 1 := pow_lt_one₀ hz0.le hz1 (Nat.succ_ne_zero n)
    have hx_pos : 0 < x := pow_pos hz0 (n + 1)
    have hsq_x : (z ^ 2) ^ (n + 1) = x ^ 2 := by dsimp [x]; ring
    rw [hsq_x]
    have h1x : 1 - x ≠ 0 := by linarith
    have h1px : 1 + x ≠ 0 := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [halg]
  ring

/-- As `z → 1⁻`, `(1 - z) ^ 2 * boltzmannExpectedSize (powersetSize id) z → π ^ 2 / 12`. -/
theorem tendsto_one_sub_sq_mul_boltzmannExpectedSize_strictPartition :
    Tendsto (fun z : ℝ ↦ (1 - z) ^ 2 * boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z)
      (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 12)) := by
  have hlog : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun z : ℝ ↦ -Real.log z) 1 := (Real.continuousAt_log one_ne_zero).neg
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
      exact neg_pos.mpr (Real.log_neg hz.1 hz.2)
  have hlog_ne : Tendsto (fun z : ℝ ↦ -Real.log z) (𝓝[<] 1) (𝓝[≠] 0) :=
    hlog.mono_right (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  have hquot : Tendsto (fun z : ℝ ↦ ((1 - Real.exp (-(-Real.log z))) / (-Real.log z)) ^ 2)
      (𝓝[<] 1) (𝓝 1) := by
    simpa using (tendsto_one_sub_exp_neg_div.comp hlog_ne).pow 2
  have hexp_lim := tendsto_mul_sq_boltzmannExpectedSize_strictPartition_exp.comp hlog
  have hmul := hquot.mul hexp_lim
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  dsimp [Function.comp_def]
  have hln_ne : Real.log z ≠ 0 := (Real.log_neg hz.1 hz.2).ne
  rw [neg_neg, Real.exp_log hz.1]
  field_simp

/-- As `z → 1⁻`, the Boltzmann expected size of strict partitions satisfies
`boltzmannExpectedSize (powersetSize id) z ~ π ^ 2 / (12 * (1 - z) ^ 2)`. -/
theorem boltzmannExpectedSize_strictPartition_isEquivalent :
    (fun z : ℝ ↦ boltzmannExpectedSize (powersetSize (id : ℕ → ℕ)) z) ~[𝓝[<] 1]
      fun z ↦ Real.pi ^ 2 / (12 * (1 - z) ^ 2) := by
  refine isEquivalent_of_tendsto_one ?_
  have h :=
    tendsto_one_sub_sq_mul_boltzmannExpectedSize_strictPartition.div_const (Real.pi ^ 2 / 12)
  have hpi : Real.pi ^ 2 / 12 ≠ 0 := div_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (by norm_num)
  rw [div_self hpi] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with z hz
  dsimp
  have h1z : 1 - z ≠ 0 := by linarith [hz.2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Papers.arxiv_2601_09508
