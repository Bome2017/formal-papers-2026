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

public import Papers.arxiv_2601_09508.StrictPartitions

/-!
# Strict Partitions into Squares and Two-Parameter Thinned Boltzmann Sampler (Example 9, Part 1)

This module formalizes the combinatorial setup, two-parameter thinned Boltzmann sampler, and
discrete expected length/size/Young-diagram expectations of Section 4, Example 9
(, `main.tex`, lines 327–375, Figure 3 `part_square1.png`/`part_square2.png`)
of Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`). The
`Gamma(1 / 2, 1)` survival bridges, calibration integrals, loop-iteration asymptotics, and rescaled
Young diagram convergence theorems appear in
`Papers/arxiv_2601_09508/SquarePartitionLimit.lean` and
`Papers/arxiv_2601_09508/SquareCalibration.lean`.

We formalize:
1. **Perfect-square counting sequence, normalized part frequencies, and two-parameter thinned
   Boltzmann sampler**: the perfect-square indicator `squareIndicator`, its agreement with
   `combCountingSeq` on `{m : ℕ // IsSquare m}`, the two-parameter generating functions
   `squareLogGenFun` and `squareGenFun`, the normalized part frequency `squareFreq` (`HasSum` equal
   to `1`), the acceptance probability `squareAcceptProb`, the upper rate
   `squareLambdaBar z1 z2 = z2 / (1 - z1)`, the exact Boltzmann output distribution
   `prob_thinnedOutputFinset_squareThinnedSampler`, and `hasSum_squareBoltzmannPMF_eq_one`.
2. **Expected Young diagram and discrete Boltzmann expected length and size**:
   `squareExpectedYoungDiagram`, `squareExpectedYoungDiagram_antitone`,
   `squareRescaledExpectedYoungDiagram`, `integral_rescaledYoungDiagram_squareThinnedSampler`,
   `squareBoltzmannExpectedLength`, `squareBoltzmannExpectedLength_eq_tsum`,
   `integral_card_thinnedOutputFinset_squareThinnedSampler`,
   `squareBoltzmannExpectedLength_eq_squareExpectedYoungDiagram_zero`,
   `squareBoltzmannExpectedSize`, `squareBoltzmannExpectedSize_eq_tsum`, and
   `integral_powersetSize_thinnedOutputFinset_squareThinnedSampler`.

## Main declarations

* `Papers.arxiv_2601_09508.squareIndicator`,
  `Papers.arxiv_2601_09508.combCountingSeq_squareAtom_eq_squareIndicator`,
  `Papers.arxiv_2601_09508.squareLogGenFun`,
  `Papers.arxiv_2601_09508.squareGenFun`,
  `Papers.arxiv_2601_09508.squareBoltzmannPMF`,
  `Papers.arxiv_2601_09508.hasSum_squareBoltzmannPMF_eq_one`,
  `Papers.arxiv_2601_09508.squareFreq`,
  `Papers.arxiv_2601_09508.hasSum_squareFreq`,
  `Papers.arxiv_2601_09508.squareAcceptProb`,
  `Papers.arxiv_2601_09508.squareLambdaBar`,
  `Papers.arxiv_2601_09508.squareThinnedSampler`,
  `Papers.arxiv_2601_09508.prob_thinnedOutputFinset_squareThinnedSampler`.
* `Papers.arxiv_2601_09508.squareExpectedYoungDiagram`,
  `Papers.arxiv_2601_09508.squareExpectedYoungDiagram_antitone`,
  `Papers.arxiv_2601_09508.squareRescaledExpectedYoungDiagram`,
  `Papers.arxiv_2601_09508.integral_rescaledYoungDiagram_squareThinnedSampler`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedLength`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedLength_eq_tsum`,
  `Papers.arxiv_2601_09508.integral_card_thinnedOutputFinset_squareThinnedSampler`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedLength_eq_squareExpectedYoungDiagram_zero`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedSize`,
  `Papers.arxiv_2601_09508.squareBoltzmannExpectedSize_eq_tsum`,
  `Papers.arxiv_2601_09508.integral_powersetSize_thinnedOutputFinset_squareThinnedSampler`.

## Source correspondence

* Section 4, Example 9 (, `main.tex`, lines 327–356) ↔
  `squareIndicator`, `combCountingSeq_squareAtom_eq_squareIndicator`, `squareFreq`,
  `hasSum_squareFreq`, `squareAcceptProb`, `squareLambdaBar`, `squareThinnedSampler`,
  `prob_thinnedOutputFinset_squareThinnedSampler`, `hasSum_squareBoltzmannPMF_eq_one`,
  `integral_rescaledYoungDiagram_squareThinnedSampler`, `squareBoltzmannExpectedLength`,
  `squareBoltzmannExpectedLength_eq_tsum`, `squareBoltzmannExpectedSize`,
  `squareBoltzmannExpectedSize_eq_tsum`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Perfect-square counting sequence and two-parameter thinned Boltzmann sampler -/

private def natEquivSquareAtom : ℕ ≃ {m : ℕ // IsSquare m} :=
  Equiv.ofBijective (fun k : ℕ ↦ ⟨k ^ 2, IsSquare.sq k⟩)
    ⟨fun _ _ h ↦ Nat.pow_left_injective (by norm_num) (Subtype.ext_iff.mp h),
      fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext (by dsimp; rw [sq, ← hr])⟩⟩

@[simp]
private lemma natEquivSquareAtom_val (k : ℕ) : (natEquivSquareAtom k).1 = k ^ 2 := (rfl)

/-- The indicator `𝟏_S(n)` of the set `S` of perfect squares. -/
def squareIndicator (n : ℕ) : ℝ :=
  if IsSquare n then 1 else 0

theorem squareIndicator_def (n : ℕ) : squareIndicator n = if IsSquare n then 1 else 0 := (rfl)

/-- `squareIndicator n ≥ 0`. -/
theorem squareIndicator_nonneg (n : ℕ) : 0 ≤ squareIndicator n := by
  rw [squareIndicator_def]; split_ifs <;> positivity

/-- `squareIndicator n ≤ 1`. -/
theorem squareIndicator_le_one (n : ℕ) : squareIndicator n ≤ 1 := by
  rw [squareIndicator_def]; split_ifs <;> norm_num

@[simp, grind =]
theorem squareIndicator_mul_self (k : ℕ) : squareIndicator (k * k) = 1 := by
  simp [squareIndicator_def, IsSquare.mul_self k]

@[simp, grind =]
theorem squareIndicator_sq (k : ℕ) : squareIndicator (k ^ 2) = 1 := by
  rw [sq, squareIndicator_mul_self]

/-- Every level set of `{m : ℕ // IsSquare m}` graded by `Subtype.val` is finite. -/
theorem finite_combLevelSet_squareAtom (n : ℕ) :
    (combLevelSet (Subtype.val : {m : ℕ // IsSquare m} → ℕ) n).Finite := by
  rw [combLevelSet_def]
  exact Set.Subsingleton.finite fun a ha b hb ↦ Subtype.ext (ha.trans hb.symm)

/-- The counting sequence of `{m : ℕ // IsSquare m}` graded by `Subtype.val` equals
`squareIndicator n` at every `n : ℕ`. -/
theorem combCountingSeq_squareAtom_eq_squareIndicator (n : ℕ) :
    (combCountingSeq (Subtype.val : {m : ℕ // IsSquare m} → ℕ) n : ℝ) = squareIndicator n := by
  by_cases hn : IsSquare n
  · have hEq : combLevelSet (Subtype.val : {m : ℕ // IsSquare m} → ℕ) n = {⟨n, hn⟩} := by
      ext ⟨m, hm⟩; simp [combLevelSet_def, Subtype.ext_iff]
    simp [hEq, squareIndicator_def, hn]
  · have hEq : combLevelSet (Subtype.val : {m : ℕ // IsSquare m} → ℕ) n = ∅ := by
      ext ⟨m, hm⟩
      simp only [combLevelSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact hn hm
    simp [hEq, squareIndicator_def, hn]

/-- Two-parameter logarithmic generating function
`ln C(z_1, z_2) = ∑' s : {m : ℕ // IsSquare m}, ln (1 + z_2 * z_1 ^ s.1)`. -/
def squareLogGenFun (z1 z2 : ℝ) : ℝ :=
  ∑' s : {m : ℕ // IsSquare m}, Real.log (1 + z2 * z1 ^ s.1)

theorem squareLogGenFun_def (z1 z2 : ℝ) :
    squareLogGenFun z1 z2 = ∑' s : {m : ℕ // IsSquare m}, Real.log (1 + z2 * z1 ^ s.1) := (rfl)

/-- For `0 ≤ z_1 < 1` and `0 ≤ z_2`, the logarithmic series defining `squareLogGenFun z1 z2` is
summable. -/
theorem summable_log_square {z1 z2 : ℝ} (hz1_0 : 0 ≤ z1) (hz1_1 : z1 < 1) (hz2 : 0 ≤ z2) :
    Summable (fun s : {m : ℕ // IsSquare m} ↦ Real.log (1 + z2 * z1 ^ s.1)) := by
  rw [← natEquivSquareAtom.summable_iff]
  refine ((summable_geometric_of_lt_one hz1_0 hz1_1).mul_left z2).of_nonneg_of_le
    (fun k ↦ by
      have hprod : 0 ≤ z2 * z1 ^ (k ^ 2) := mul_nonneg hz2 (pow_nonneg hz1_0 (k ^ 2))
      simpa using Real.log_nonneg (by linarith))
    fun k ↦ ?_
  dsimp [Function.comp_def]
  rw [natEquivSquareAtom_val]
  have hlog_le : Real.log (1 + z2 * z1 ^ (k ^ 2)) ≤ z2 * z1 ^ (k ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith [mul_nonneg hz2 (pow_nonneg hz1_0 (k ^ 2))] :
      0 < 1 + z2 * z1 ^ (k ^ 2))]
  refine hlog_le.trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hz1_0 hz1_1.le (Nat.le_self_pow two_ne_zero k)) hz2

/-- For `0 ≤ z_1 < 1` and `0 < z_2`, `0 < squareLogGenFun z1 z2`. -/
theorem squareLogGenFun_pos {z1 z2 : ℝ} (hz1_0 : 0 ≤ z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    0 < squareLogGenFun z1 z2 := by
  have hsum := summable_log_square hz1_0 hz1_1 hz2.le
  let s₀ : {m : ℕ // IsSquare m} := ⟨0, ⟨0, rfl⟩⟩
  have hs₀ : 0 < Real.log (1 + z2 * z1 ^ s₀.1) := Real.log_pos (by simp [s₀]; linarith)
  rw [squareLogGenFun_def]
  refine lt_of_lt_of_le hs₀ (hsum.le_tsum s₀ fun s _ ↦ ?_)
  have hprod : 0 ≤ z2 * z1 ^ s.1 := mul_nonneg hz2.le (pow_nonneg hz1_0 s.1)
  exact Real.log_nonneg (by linarith)

/-- Two-parameter generating function `C(z_1, z_2) = exp (squareLogGenFun z_1 z_2)`. -/
def squareGenFun (z1 z2 : ℝ) : ℝ :=
  Real.exp (squareLogGenFun z1 z2)

theorem squareGenFun_def (z1 z2 : ℝ) :
    squareGenFun z1 z2 = Real.exp (squareLogGenFun z1 z2) := (rfl)

/-- Two-parameter Boltzmann probability mass `z_2 ^ γ.card * z_1 ^ N(γ) / C(z_1, z_2)` on strict
partitions into squares `Finset {m : ℕ // IsSquare m}`. -/
def squareBoltzmannPMF (z1 z2 : ℝ) (γ : Finset {m : ℕ // IsSquare m}) : ℝ :=
  z2 ^ γ.card * z1 ^ powersetSize Subtype.val γ / squareGenFun z1 z2

theorem squareBoltzmannPMF_def (z1 z2 : ℝ) (γ : Finset {m : ℕ // IsSquare m}) :
    squareBoltzmannPMF z1 z2 γ =
      z2 ^ γ.card * z1 ^ powersetSize Subtype.val γ / squareGenFun z1 z2 := (rfl)

/-- Two-parameter occupancy frequency `f_n = log (1 + z_2 * z_1^n) * 𝟏_S(n) / ln C(z_1, z_2)`. -/
def squareFreq (z1 z2 : ℝ) (n : ℕ) : ℝ :=
  Real.log (1 + z2 * z1 ^ n) * squareIndicator n / squareLogGenFun z1 z2

theorem squareFreq_def (z1 z2 : ℝ) (n : ℕ) :
    squareFreq z1 z2 n =
      Real.log (1 + z2 * z1 ^ n) * squareIndicator n / squareLogGenFun z1 z2 := (rfl)

/-- For `0 ≤ z_1 < 1` and `0 < z_2`, `squareFreq z1 z2 n ≥ 0`. -/
theorem squareFreq_nonneg {z1 z2 : ℝ} (hz1_0 : 0 ≤ z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) (n : ℕ) :
    0 ≤ squareFreq z1 z2 n := by
  rw [squareFreq_def]
  have hprod : 0 ≤ z2 * z1 ^ n := mul_nonneg hz2.le (pow_nonneg hz1_0 n)
  exact div_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (squareIndicator_nonneg n))
    (squareLogGenFun_pos hz1_0 hz1_1 hz2).le

/-- For `0 ≤ z_1 < 1` and `0 < z_2`, the part frequencies `squareFreq z1 z2` sum to `1` over `ℕ`. -/
theorem hasSum_squareFreq {z1 z2 : ℝ} (hz1_0 : 0 ≤ z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    HasSum (squareFreq z1 z2) 1 := by
  have hsum := summable_log_square hz1_0 hz1_1 hz2.le
  have hpos := (squareLogGenFun_pos hz1_0 hz1_1 hz2).ne'
  have hsub : HasSum (fun s : {m : ℕ // IsSquare m} ↦ squareFreq z1 z2 s.1) 1 := by
    have hdiv := hsum.hasSum.div_const (squareLogGenFun z1 z2)
    rw [← squareLogGenFun_def, div_self hpos] at hdiv
    refine hdiv.congr_fun fun s ↦ ?_
    simp [squareFreq_def, squareIndicator_def, s.2]
  refine (Subtype.val_injective.hasSum_iff ?_).mp hsub
  intro n hn
  have hnot : ¬ IsSquare n := fun hs ↦ hn ⟨⟨n, hs⟩, rfl⟩
  simp [squareFreq_def, squareIndicator_def, hnot]

/-- Two-parameter acceptance probability `𝟏_S(n) * log (1 + z_2 * z_1^n) / (z_2 * z_1^n)` for
strict partitions into squares. -/
def squareAcceptProb (z1 z2 : ℝ) (n : ℕ) : ℝ :=
  squareIndicator n * (Real.log (1 + z2 * z1 ^ n) / (z2 * z1 ^ n))

theorem squareAcceptProb_def (z1 z2 : ℝ) (n : ℕ) :
    squareAcceptProb z1 z2 n =
      squareIndicator n * (Real.log (1 + z2 * z1 ^ n) / (z2 * z1 ^ n)) := (rfl)

/-- For `0 ≤ z_1` and `0 ≤ z_2`, `squareAcceptProb z1 z2 n ≥ 0`. -/
theorem squareAcceptProb_nonneg {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (n : ℕ) :
    0 ≤ squareAcceptProb z1 z2 n :=
  mul_nonneg (squareIndicator_nonneg n)
    (log_one_add_div_self_mem_Icc (mul_nonneg hz2 (pow_nonneg hz1 n))).1

/-- For `0 ≤ z_1` and `0 ≤ z_2`, `squareAcceptProb z1 z2 n ≤ 1`. -/
theorem squareAcceptProb_le_one {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) (n : ℕ) :
    squareAcceptProb z1 z2 n ≤ 1 := by
  have hlog := log_one_add_div_self_mem_Icc (mul_nonneg hz2 (pow_nonneg hz1 n))
  have hind0 := squareIndicator_nonneg n
  have hind1 := squareIndicator_le_one n
  rw [squareAcceptProb_def]
  nlinarith [hlog.1, hlog.2]

/-- Expected number of `for`-loop iterations `λ̄ = z_2 / (1 - z_1)` for strict partitions into
squares. -/
def squareLambdaBar (z1 z2 : ℝ) : ℝ := z2 / (1 - z1)

theorem squareLambdaBar_def (z1 z2 : ℝ) : squareLambdaBar z1 z2 = z2 / (1 - z1) := (rfl)

/-- Canonical probability measure on `OccupancySpace (Option {m : ℕ // IsSquare m})` realizing the
two-parameter thinned Boltzmann sampler for strict partitions into squares. -/
def squareThinnedSampler {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    Measure (OccupancySpace (Option {m : ℕ // IsSquare m})) :=
  thinnedSamplerMeasure Subtype.val (geometricMeasure (geomParam z1))
    (squareLambdaBar z1 z2).toNNReal (squareAcceptProb z1 z2) finite_combLevelSet_squareAtom
    (squareAcceptProb_nonneg hz1 hz2) (squareAcceptProb_le_one hz1 hz2)

theorem squareThinnedSampler_def {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    squareThinnedSampler hz1 hz2 =
      thinnedSamplerMeasure Subtype.val (geometricMeasure (geomParam z1))
        (squareLambdaBar z1 z2).toNNReal (squareAcceptProb z1 z2) finite_combLevelSet_squareAtom
        (squareAcceptProb_nonneg hz1 hz2) (squareAcceptProb_le_one hz1 hz2) := (rfl)

/-- `squareThinnedSampler` is a probability measure. -/
instance isProbabilityMeasure_squareThinnedSampler {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    IsProbabilityMeasure (squareThinnedSampler hz1 hz2) := by
  rw [squareThinnedSampler_def]; infer_instance

private lemma squareThinned_rate_mul_iterPMF_some {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) (s : {m : ℕ // IsSquare m}) :
    ((squareLambdaBar z1 z2).toNNReal : ℝ) *
        thinnedIterPMF Subtype.val (geometricMeasure (geomParam z1))
          (squareAcceptProb z1 z2) (some s) =
      Real.log (1 + z2 * z1 ^ s.1) := by
  have hlam : ((squareLambdaBar z1 z2).toNNReal : ℝ) = z2 / (1 - z1) := by
    rw [squareLambdaBar_def]
    exact Real.coe_toNNReal _ (div_nonneg hz2.le (by linarith))
  have hcnt : (combCountingSeq (Subtype.val : {m : ℕ // IsSquare m} → ℕ) s.1 : ℝ) = 1 := by
    rw [combCountingSeq_squareAtom_eq_squareIndicator, squareIndicator_def]
    simp [s.2]
  have hind : squareIndicator s.1 = 1 := by simp [squareIndicator_def, s.2]
  have h1z : 1 - z1 ≠ 0 := by linarith
  have hz2_ne : z2 ≠ 0 := hz2.ne'
  have hz1_pow : z1 ^ s.1 ≠ 0 := (pow_pos hz1_0 s.1).ne'
  rw [thinnedIterPMF_some, hlam, geometricMeasure_geomParam_real_singleton hz1_0.le hz1_1,
    squareAcceptProb_def, hcnt, hind]
  field_simp

/-- For `0 < z_1 < 1` and `0 < z_2`, the two-parameter thinned sampler `squareThinnedSampler`
outputs each strict partition into squares `γ : Finset {m : ℕ // IsSquare m}` with exact
two-parameter Boltzmann probability `squareBoltzmannPMF z1 z2 γ`. -/
theorem prob_thinnedOutputFinset_squareThinnedSampler {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) (γ : Finset {m : ℕ // IsSquare m}) :
    (squareThinnedSampler hz1_0.le hz2.le).real
        {ω | thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω = γ} =
      squareBoltzmannPMF z1 z2 γ := by
  classical
  let g := thinnedIterPMF (Subtype.val : {m : ℕ // IsSquare m} → ℕ)
    (geometricMeasure (geomParam z1)) (squareAcceptProb z1 z2)
  let lamBar : ℝ≥0 := (squareLambdaBar z1 z2).toNNReal
  have hMod : IsOccupancyModel Prod.fst
      (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) g
      (squareThinnedSampler hz1_0.le hz2.le) := by
    rw [squareThinnedSampler_def]
    exact isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _
  have hLaw : HasLaw Prod.fst (poissonMeasure lamBar) (squareThinnedSampler hz1_0.le hz2.le) := by
    rw [squareThinnedSampler_def]
    exact hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _
  have hrate := squareThinned_rate_mul_iterPMF_some hz1_0 hz1_1 hz2
  have h1 : Summable (fun s : {m : ℕ // IsSquare m} ↦ g (some s)) :=
    hMod.hasSum_freq.summable.comp_injective (Option.some_injective _)
  have hopt : HasSum g (g none + ∑' s : {m : ℕ // IsSquare m}, g (some s)) := by
    let g₂ : Option {m : ℕ // IsSquare m} → ℝ := fun x ↦ Option.casesOn x 0 (fun s ↦ g (some s))
    have hg₂ : HasSum g₂ (∑' s : {m : ℕ // IsSquare m}, g (some s)) := by
      refine ((Option.some_injective _).hasSum_iff ?_).mp h1.hasSum
      intro x hx; cases x with | none => rfl | some s => exact (hx ⟨s, rfl⟩).elim
    convert (hasSum_ite_eq (none : Option {m : ℕ // IsSquare m}) (g none)).add hg₂ using 1
    funext x; cases x <;> simp [g₂]
  have hval : (∑' s : {m : ℕ // IsSquare m}, g (some s)) = 1 - g none := by
    linarith [hMod.hasSum_freq.unique hopt]
  have hlog_eq : squareLogGenFun z1 z2 = (lamBar : ℝ) * (1 - g none) := by
    have hmul := (hval ▸ h1.hasSum).mul_left (lamBar : ℝ)
    rw [show (fun s : {m : ℕ // IsSquare m} ↦ (lamBar : ℝ) * g (some s)) =
      fun s ↦ Real.log (1 + z2 * z1 ^ s.1) from funext hrate] at hmul
    rw [squareLogGenFun_def]
    exact hmul.tsum_eq
  rw [hMod.prob_thinnedOutputFinset_eq γ]
  have hterm (T : Finset {m : ℕ // IsSquare m}) :
      TauCeti.Probability.pgf Prod.fst (squareThinnedSampler hz1_0.le hz2.le)
          (g none + ∑ s ∈ T, g (some s)) =
        (∏ s ∈ T, (1 + z2 * z1 ^ s.1)) / squareGenFun z1 z2 := by
    rw [TauCeti.Probability.HasLaw.pgf_eq hLaw, TauCeti.Probability.pgf_poissonMeasure]
    have hsum_T : (lamBar : ℝ) * (∑ s ∈ T, g (some s)) =
        ∑ s ∈ T, Real.log (1 + z2 * z1 ^ s.1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ hrate s
    have harg : (lamBar : ℝ) * (g none + (∑ s ∈ T, g (some s)) - 1) =
        (∑ s ∈ T, Real.log (1 + z2 * z1 ^ s.1)) - squareLogGenFun z1 z2 := by linarith
    rw [harg, Real.exp_sub, Real.exp_sum, ← squareGenFun_def]
    congr 1
    exact Finset.prod_congr rfl fun s _ ↦
      Real.exp_log (by linarith [mul_pos hz2 (pow_pos hz1_0 s.1)])
  simp_rw [hterm]
  have hsum_alg :
      (∑ T ∈ γ.powerset, (-1 : ℝ) ^ (γ.card - T.card) *
          ((∏ s ∈ T, (1 + z2 * z1 ^ s.1)) / squareGenFun z1 z2)) =
        (∑ T ∈ γ.powerset, (∏ s ∈ T, (1 + z2 * z1 ^ s.1)) * ∏ _s ∈ γ \ T, (-1 : ℝ)) /
          squareGenFun z1 z2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powerset] at hT
    rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hT]
    ring
  rw [hsum_alg,
    ← Finset.prod_add (fun s : {m : ℕ // IsSquare m} ↦ 1 + z2 * z1 ^ s.1) (fun _ ↦ (-1 : ℝ)) γ]
  have hnum : (∏ s ∈ γ, ((1 + z2 * z1 ^ s.1) + (-1 : ℝ))) =
      z2 ^ γ.card * z1 ^ powersetSize Subtype.val γ := by
    simp_rw [add_neg_cancel_comm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, powersetSize_def, Finset.prod_pow_eq_pow_sum]
  rw [hnum, squareBoltzmannPMF_def]

/-- Expected Young diagram `∑_{k : ℕ} 1_{u ≤ k^2} * z_2 * z_1^{k^2} / (1 + z_2 * z_1^{k^2})` of a
two-parameter Boltzmann strict partition into squares. -/
def squareExpectedYoungDiagram (z1 z2 u : ℝ) : ℝ :=
  ∑' k : ℕ, if u ≤ ((k ^ 2 : ℕ) : ℝ) then z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)) else 0

theorem squareExpectedYoungDiagram_def (z1 z2 u : ℝ) :
    squareExpectedYoungDiagram z1 z2 u =
      ∑' k : ℕ, if u ≤ ((k ^ 2 : ℕ) : ℝ) then
        z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)) else 0 := (rfl)

/-- For `0 ≤ z_1 < 1` and `0 ≤ z_2`, `squareExpectedYoungDiagram z1 z2` is antitone on `ℝ`. -/
theorem squareExpectedYoungDiagram_antitone {z1 z2 : ℝ} (hz1_0 : 0 ≤ z1) (hz1_1 : z1 < 1)
    (hz2 : 0 ≤ z2) : Antitone (squareExpectedYoungDiagram z1 z2) := by
  intro u v huv
  have hsum (w : ℝ) : Summable (fun k : ℕ ↦
      if w ≤ ((k ^ 2 : ℕ) : ℝ) then z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)) else 0) := by
    refine ((summable_geometric_of_lt_one hz1_0 hz1_1).mul_left z2).of_nonneg_of_le
      (fun k ↦ by
        have hp : 0 ≤ z2 * z1 ^ (k ^ 2) := mul_nonneg hz2 (pow_nonneg hz1_0 (k ^ 2))
        split_ifs <;> positivity) fun k ↦ ?_
    have hp : 0 ≤ z2 * z1 ^ (k ^ 2) := mul_nonneg hz2 (pow_nonneg hz1_0 (k ^ 2))
    split_ifs
    · exact (div_le_self hp (by linarith)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hz1_0 hz1_1.le (Nat.le_self_pow two_ne_zero k)) hz2)
    · exact mul_nonneg hz2 (pow_nonneg hz1_0 k)
  rw [squareExpectedYoungDiagram_def, squareExpectedYoungDiagram_def]
  refine (hsum v).tsum_le_tsum (fun k ↦ ?_) (hsum u)
  have hp : 0 ≤ z2 * z1 ^ (k ^ 2) := mul_nonneg hz2 (pow_nonneg hz1_0 (k ^ 2))
  split_ifs with hv hu
  · exact le_rfl
  · exact False.elim (hu (huv.trans hv))
  · exact div_nonneg hp (by linarith)
  · exact le_rfl

/-- Two-parameter rescaled expected Young diagram
`(1 / eM) * squareExpectedYoungDiagram z1 z2 (2 * eN * x / eM)`. -/
def squareRescaledExpectedYoungDiagram (eN eM z1 z2 x : ℝ) : ℝ :=
  (1 / eM) * squareExpectedYoungDiagram z1 z2 (2 * eN * x / eM)

theorem squareRescaledExpectedYoungDiagram_def (eN eM z1 z2 x : ℝ) :
    squareRescaledExpectedYoungDiagram eN eM z1 z2 x =
      (1 / eM) * squareExpectedYoungDiagram z1 z2 (2 * eN * x / eM) := (rfl)

private lemma measurable_thinnedOutputFinset_square {z1 z2 : ℝ} (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2) :
    Measurable (thinnedOutputFinset Prod.fst
      (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val)) := by
  let M : OccupancySpace (Option {m : ℕ // IsSquare m}) → ℕ := Prod.fst
  let Y : ℕ → OccupancySpace (Option {m : ℕ // IsSquare m}) → Option {m : ℕ // IsSquare m} :=
    fun k ω ↦ (ω.2 k).val
  have hMod : IsOccupancyModel M Y
      (thinnedIterPMF Subtype.val (geometricMeasure (geomParam z1)) (squareAcceptProb z1 z2))
      (squareThinnedSampler hz1 hz2) := by
    rw [squareThinnedSampler_def]
    exact isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _
  rw [measurable_finset_iff]
  intro s
  apply measurable_to_countable
  intro ω₀
  by_cases hs : s ∈ thinnedOutputFinset M Y ω₀
  · have hEq : (fun ω ↦ s ∈ thinnedOutputFinset M Y ω) ⁻¹' {s ∈ thinnedOutputFinset M Y ω₀} =
        {ω | occupancyMult M Y (some s) ω ≠ 0} := by
      ext ω; simp [hs, mem_thinnedOutputFinset_iff, mem_occupancyFinset_iff]
    rw [hEq]
    exact (hMod.measurable_occupancyMult (some s) (measurableSet_singleton 0)).compl
  · have hEq : (fun ω ↦ s ∈ thinnedOutputFinset M Y ω) ⁻¹' {s ∈ thinnedOutputFinset M Y ω₀} =
        {ω | occupancyMult M Y (some s) ω = 0} := by
      ext ω; simp [hs, mem_thinnedOutputFinset_iff, mem_occupancyFinset_iff]
    rw [hEq]
    exact hMod.measurable_occupancyMult (some s) (measurableSet_singleton 0)

private lemma integral_sum_occupancyInd_squareThinnedSampler {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) (w : ℕ → ℝ)
    (hw_nonneg : ∀ k : ℕ, 0 ≤ w k)
    (hw_sum : Summable (fun k : ℕ ↦ w k * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2))))) :
    (∫ ω, (∑ s ∈ thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω,
          w (natEquivSquareAtom.symm s))
        ∂(squareThinnedSampler hz1_0.le hz2.le) =
      ∑' k : ℕ, w k * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) ∧
    Integrable (fun ω ↦ ∑ s ∈ thinnedOutputFinset Prod.fst
        (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω,
        w (natEquivSquareAtom.symm s)) (squareThinnedSampler hz1_0.le hz2.le) := by
  let P := squareThinnedSampler hz1_0.le hz2.le
  let M : OccupancySpace (Option {m : ℕ // IsSquare m}) → ℕ := Prod.fst
  let Y : ℕ → OccupancySpace (Option {m : ℕ // IsSquare m}) → Option {m : ℕ // IsSquare m} :=
    fun k ω ↦ (ω.2 k).val
  let g := thinnedIterPMF (Subtype.val : {m : ℕ // IsSquare m} → ℕ)
    (geometricMeasure (geomParam z1)) (squareAcceptProb z1 z2)
  let lamBar : ℝ≥0 := (squareLambdaBar z1 z2).toNNReal
  have hMod : IsOccupancyModel M Y g P := by
    dsimp [P]; rw [squareThinnedSampler_def]
    exact isOccupancyModel_thinnedSamplerMeasure _ _ _ _ _ _ _
  have hLaw : HasLaw M (poissonMeasure lamBar) P := by
    dsimp [P]; rw [squareThinnedSampler_def]
    exact hasLaw_fst_thinnedSamplerMeasure _ _ _ _ _ _ _
  have hrate := squareThinned_rate_mul_iterPMF_some hz1_0 hz1_1 hz2
  let fk : ℕ → OccupancySpace (Option {m : ℕ // IsSquare m}) → ℝ := fun k ω ↦
    w k * occupancyInd M Y (some (natEquivSquareAtom k)) ω
  have hpt (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) :
      (∑ s ∈ thinnedOutputFinset M Y ω, w (natEquivSquareAtom.symm s)) = ∑' k : ℕ, fk k ω := by
    let K : Finset ℕ := (thinnedOutputFinset M Y ω).map natEquivSquareAtom.symm.toEmbedding
    rw [tsum_eq_sum (s := K)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hind1 : occupancyInd M Y (some s) ω = 1 :=
        (occupancyInd_eq_one_iff M Y (some s) ω).mpr
          ((mem_occupancyFinset_iff M Y (some s) ω).mp
            ((mem_thinnedOutputFinset_iff M Y s ω).mp hs))
      dsimp [fk]
      rw [natEquivSquareAtom.apply_symm_apply, hind1, mul_one]
    · intro k hk
      have hnot : natEquivSquareAtom k ∉ thinnedOutputFinset M Y ω := fun hmem ↦
        hk (Finset.mem_map.mpr ⟨natEquivSquareAtom k, hmem, natEquivSquareAtom.symm_apply_apply k⟩)
      have hind0 : occupancyInd M Y (some (natEquivSquareAtom k)) ω = 0 :=
        (occupancyInd_eq_zero_iff M Y _ ω).mpr
          (Classical.not_not.mp (mt (fun hne ↦ (mem_thinnedOutputFinset_iff M Y _ ω).mpr
            ((mem_occupancyFinset_iff M Y _ ω).mpr hne)) hnot))
      simp [fk, hind0]
  have hfk_nonneg (k : ℕ) (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) :
      0 ≤ fk k ω := mul_nonneg (hw_nonneg k) (occupancyInd_nonneg M Y _ ω)
  have hfk_int (k : ℕ) : Integrable (fk k) P :=
    (hMod.integrable_occupancyInd _).const_mul (w k)
  have hfk_eval (k : ℕ) :
      ∫ ω, fk k ω ∂P = w k * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2))) := by
    dsimp [fk]
    rw [integral_const_mul, hMod.integral_occupancyInd _, ← hMod.prob_occupancyInd_eq_one _,
      hMod.prob_occupancyInd_eq_one_of_hasLaw_poisson hLaw _, neg_mul,
      hrate (natEquivSquareAtom k), natEquivSquareAtom_val, Real.exp_neg,
      Real.exp_log (by linarith [mul_pos hz2 (pow_pos hz1_0 (k ^ 2))])]
    congr 1
    have hden : 1 + z2 * z1 ^ (k ^ 2) ≠ 0 := by linarith [mul_pos hz2 (pow_pos hz1_0 (k ^ 2))]
    field_simp
    ring
  have hsum_int : Summable (fun k : ℕ ↦ ∫ ω, fk k ω ∂P) := by
    simpa only [hfk_eval] using hw_sum
  have hlint : (∑' k : ℕ, ∫⁻ ω, ‖fk k ω‖ₑ ∂P) ≠ ⊤ := by
    have hl (k : ℕ) : ∫⁻ ω, ‖fk k ω‖ₑ ∂P = ENNReal.ofReal (∫ ω, fk k ω ∂P) := by
      have hcongr : (∫⁻ ω, ‖fk k ω‖ₑ ∂P) = ∫⁻ ω, ENNReal.ofReal (fk k ω) ∂P :=
        lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hfk_nonneg k ω)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hfk_int k)
        (Filter.Eventually.of_forall (hfk_nonneg k))]
    simp_rw [hl]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg (hfk_nonneg k)) hsum_int]
    exact ENNReal.ofReal_ne_top
  have hint_tot : Integrable
      (fun ω ↦ ∑ s ∈ thinnedOutputFinset M Y ω, w (natEquivSquareAtom.symm s)) P := by
    let φ : Finset {m : ℕ // IsSquare m} → ℝ :=
      fun γ ↦ ∑ s ∈ γ, w (natEquivSquareAtom.symm s)
    have _ : Countable {m : ℕ // IsSquare m} :=
      Function.Injective.countable Subtype.val_injective
    have hmeas_φ : Measurable φ := fun s _ ↦
      Set.Countable.measurableSet (Set.to_countable (φ ⁻¹' s))
    have hmeas_tot : Measurable (fun ω ↦ φ (thinnedOutputFinset M Y ω)) :=
      hmeas_φ.comp (measurable_thinnedOutputFinset_square hz1_0.le hz2.le)
    refine ⟨hmeas_tot.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have hle : (∫⁻ ω, ‖φ (thinnedOutputFinset M Y ω)‖ₑ ∂P) ≤
        ∑' k : ℕ, ∫⁻ ω, ‖fk k ω‖ₑ ∂P := by
      rw [← lintegral_tsum fun k ↦ (hfk_int k).aestronglyMeasurable.eNorm]
      refine lintegral_mono fun ω ↦ ?_
      have hsum_ω : Summable (fun k : ℕ ↦ fk k ω) := by
        refine summable_of_ne_finset_zero
          (s := (thinnedOutputFinset M Y ω).map natEquivSquareAtom.symm.toEmbedding) fun k hk ↦ ?_
        have hnot : natEquivSquareAtom k ∉ thinnedOutputFinset M Y ω := fun hmem ↦
          hk (Finset.mem_map.mpr
            ⟨natEquivSquareAtom k, hmem, natEquivSquareAtom.symm_apply_apply k⟩)
        have hind0 : occupancyInd M Y (some (natEquivSquareAtom k)) ω = 0 :=
          (occupancyInd_eq_zero_iff M Y _ ω).mpr
            (Classical.not_not.mp (mt (fun hne ↦ (mem_thinnedOutputFinset_iff M Y _ ω).mpr
              ((mem_occupancyFinset_iff M Y _ ω).mpr hne)) hnot))
        simp [fk, hind0]
      have hnn : 0 ≤ φ (thinnedOutputFinset M Y ω) :=
        Finset.sum_nonneg fun s _ ↦ hw_nonneg _
      rw [Real.eNorm_eq_ofReal hnn, show φ (thinnedOutputFinset M Y ω) = ∑' k, fk k ω from hpt ω,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hfk_nonneg k ω) hsum_ω]
      exact le_of_eq (tsum_congr fun k ↦ (Real.eNorm_eq_ofReal (hfk_nonneg k ω)).symm)
    exact lt_of_le_of_lt hle hlint.lt_top
  refine ⟨?_, hint_tot⟩
  change ∫ ω, (∑ s ∈ thinnedOutputFinset M Y ω, w (natEquivSquareAtom.symm s)) ∂P = _
  simp_rw [hpt]
  rw [integral_tsum (fun k ↦ (hfk_int k).aestronglyMeasurable) hlint]
  exact tsum_congr hfk_eval

/-- Under `squareThinnedSampler` for `0 < z_1 < 1` and `0 < z_2`, the expectation of the rescaled
Young diagram `rescaledYoungDiagram eM eN ((thinnedOutputFinset ... ω).image Subtype.val) x` equals
`squareRescaledExpectedYoungDiagram eN eM z1 z2 x`. -/
theorem integral_rescaledYoungDiagram_squareThinnedSampler {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) (eM eN x : ℝ) :
    ∫ ω, rescaledYoungDiagram eM eN
        ((thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω).image
          Subtype.val) x
        ∂(squareThinnedSampler hz1_0.le hz2.le) =
      squareRescaledExpectedYoungDiagram eN eM z1 z2 x := by
  set u := 2 * eN * x / eM
  let w : ℕ → ℝ := fun k ↦ if u ≤ ((k ^ 2 : ℕ) : ℝ) then 1 else 0
  have hw_sum : Summable (fun k : ℕ ↦ w k * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
    refine ((summable_geometric_of_lt_one hz1_0.le hz1_1).mul_left z2).of_nonneg_of_le
      (fun k ↦ by dsimp [w]; split_ifs <;> positivity) fun k ↦ ?_
    dsimp [w]
    split_ifs
    · rw [one_mul]
      exact (div_le_self (by positivity)
        (by linarith [mul_pos hz2 (pow_pos hz1_0 (k ^ 2))])).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hz1_0.le hz1_1.le (Nat.le_self_pow two_ne_zero k)) hz2.le)
    · rw [zero_mul]; positivity
  have hmain := (integral_sum_occupancyInd_squareThinnedSampler hz1_0 hz1_1 hz2 w
    (fun k ↦ by dsimp [w]; split_ifs <;> norm_num) hw_sum).1
  simp_rw [rescaledYoungDiagram_def]
  rw [integral_const_mul, squareRescaledExpectedYoungDiagram_def]
  congr 1
  have hlhs : ∀ ω : OccupancySpace (Option {m : ℕ // IsSquare m}),
      youngDiagramUpper
          ((thinnedOutputFinset Prod.fst
            (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω).image
            Subtype.val) u =
        ∑ s ∈ thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω,
          w (natEquivSquareAtom.symm s) := by
    intro ω
    rw [youngDiagramUpper_def, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hval : ((natEquivSquareAtom.symm s ^ 2 : ℕ) : ℝ) = (s.1 : ℝ) := by
      have hEq := congrArg Subtype.val (natEquivSquareAtom.apply_symm_apply s)
      exact_mod_cast hEq
    dsimp [w]
    rw [hval]
  rw [integral_congr_ae (Filter.Eventually.of_forall hlhs), hmain, squareExpectedYoungDiagram_def]
  refine tsum_congr fun k ↦ ?_
  dsimp [w]
  split_ifs <;> ring

/-- For `0 < z_1 < 1` and `0 < z_2`, the two-parameter Boltzmann weights `squareBoltzmannPMF z1 z2`
sum to `1` over `Finset {m : ℕ // IsSquare m}`. -/
theorem hasSum_squareBoltzmannPMF_eq_one {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    HasSum (squareBoltzmannPMF z1 z2) 1 := by
  have _ : Countable {m : ℕ // IsSquare m} := Function.Injective.countable Subtype.val_injective
  let Γ := thinnedOutputFinset Prod.fst
    (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val)
  let P_out : Measure (Finset {m : ℕ // IsSquare m}) :=
    Measure.map Γ (squareThinnedSampler hz1_0.le hz2.le)
  have hmeas : Measurable Γ := measurable_thinnedOutputFinset_square hz1_0.le hz2.le
  have _ : IsProbabilityMeasure P_out :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmass (γ : Finset {m : ℕ // IsSquare m}) : P_out.real {γ} = squareBoltzmannPMF z1 z2 γ := by
    rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton γ), ← measureReal_def]
    exact prob_thinnedOutputFinset_squareThinnedSampler hz1_0 hz1_1 hz2 γ
  have huniv : P_out Set.univ = ∑' γ : Finset {m : ℕ // IsSquare m}, P_out {γ} := by
    have hdisj : Pairwise (fun γ₁ γ₂ : Finset {m : ℕ // IsSquare m} ↦
        Disjoint ({γ₁} : Set (Finset {m : ℕ // IsSquare m})) {γ₂}) :=
      fun _ _ hab ↦ Set.disjoint_singleton.mpr hab
    simpa only [Set.iUnion_of_singleton] using
      measure_iUnion hdisj fun γ ↦ measurableSet_singleton γ
  have htsum_ne_top :
      (∑' γ : Finset {m : ℕ // IsSquare m}, ((P_out {γ}).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
    have hcoe_eq : (fun γ : Finset {m : ℕ // IsSquare m} ↦ ((P_out {γ}).toNNReal : ℝ≥0∞)) =
        fun γ ↦ P_out {γ} := funext fun γ ↦ ENNReal.coe_toNNReal (measure_ne_top P_out _)
    rw [hcoe_eq, ← huniv]
    exact measure_ne_top P_out Set.univ
  have hsumm_real : Summable (fun γ : Finset {m : ℕ // IsSquare m} ↦ P_out.real {γ}) :=
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_ne_top)
  have htsum_one : (∑' γ : Finset {m : ℕ // IsSquare m}, P_out.real {γ}) = 1 := by
    simp_rw [measureReal_def]
    rw [← ENNReal.tsum_toReal_eq fun γ ↦ measure_ne_top P_out _, ← huniv,
      ← measureReal_def, probReal_univ]
  have hhasSum : HasSum (fun γ : Finset {m : ℕ // IsSquare m} ↦ P_out.real {γ}) 1 := by
    rw [← htsum_one]; exact hsumm_real.hasSum
  rwa [show (fun γ ↦ P_out.real {γ}) = squareBoltzmannPMF z1 z2 from funext hmass] at hhasSum

/-- Discrete Boltzmann expected length `𝔼_{z_1, z_2}(M) = ∑' γ, γ.card * squareBoltzmannPMF z1 z2 γ`
of a strict partition into squares. -/
def squareBoltzmannExpectedLength (z1 z2 : ℝ) : ℝ :=
  ∑' γ : Finset {m : ℕ // IsSquare m}, (γ.card : ℝ) * squareBoltzmannPMF z1 z2 γ

theorem squareBoltzmannExpectedLength_def (z1 z2 : ℝ) :
    squareBoltzmannExpectedLength z1 z2 =
      ∑' γ : Finset {m : ℕ // IsSquare m}, (γ.card : ℝ) * squareBoltzmannPMF z1 z2 γ := (rfl)

/-- Discrete Boltzmann expected size
`𝔼_{z_1, z_2}(N) = ∑' γ, powersetSize Subtype.val γ * squareBoltzmannPMF z1 z2 γ` of a strict
partition into squares. -/
def squareBoltzmannExpectedSize (z1 z2 : ℝ) : ℝ :=
  ∑' γ : Finset {m : ℕ // IsSquare m},
    (powersetSize Subtype.val γ : ℝ) * squareBoltzmannPMF z1 z2 γ

theorem squareBoltzmannExpectedSize_def (z1 z2 : ℝ) :
    squareBoltzmannExpectedSize z1 z2 =
      ∑' γ : Finset {m : ℕ // IsSquare m},
        (powersetSize Subtype.val γ : ℝ) * squareBoltzmannPMF z1 z2 γ := (rfl)

private lemma integral_thinnedOutput_eq_tsum_squareBoltzmannPMF {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2)
    (φ : Finset {m : ℕ // IsSquare m} → ℝ)
    (hint : Integrable (fun ω ↦ φ (thinnedOutputFinset Prod.fst
      (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω))
      (squareThinnedSampler hz1_0.le hz2.le)) :
    ∫ ω, φ (thinnedOutputFinset Prod.fst
        (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω)
        ∂(squareThinnedSampler hz1_0.le hz2.le) =
      ∑' γ : Finset {m : ℕ // IsSquare m}, φ γ * squareBoltzmannPMF z1 z2 γ := by
  have _ : Countable {m : ℕ // IsSquare m} := Function.Injective.countable Subtype.val_injective
  let Γ := thinnedOutputFinset Prod.fst
    (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val)
  let P := squareThinnedSampler hz1_0.le hz2.le
  let P_out : Measure (Finset {m : ℕ // IsSquare m}) := Measure.map Γ P
  have hmeas_Γ : Measurable Γ := measurable_thinnedOutputFinset_square hz1_0.le hz2.le
  have hmeas_φ : Measurable φ := fun s _ ↦
    Set.Countable.measurableSet (Set.to_countable (φ ⁻¹' s))
  have hint_out : Integrable φ P_out :=
    (integrable_map_measure hmeas_φ.aestronglyMeasurable hmeas_Γ.aemeasurable).mpr hint
  rw [(integral_map hmeas_Γ.aemeasurable hmeas_φ.aestronglyMeasurable).symm,
    integral_countable hint_out]
  refine tsum_congr fun γ ↦ ?_
  have hmass : P_out.real {γ} = squareBoltzmannPMF z1 z2 γ := by
    rw [measureReal_def, Measure.map_apply hmeas_Γ (measurableSet_singleton γ), ← measureReal_def]
    exact prob_thinnedOutputFinset_squareThinnedSampler hz1_0 hz1_1 hz2 γ
  rw [smul_eq_mul, hmass, mul_comm]

private lemma summable_squareLengthTerm {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    Summable (fun k : ℕ ↦ (1 : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
  refine ((summable_geometric_of_lt_one hz1_0.le hz1_1).mul_left z2).of_nonneg_of_le
    (fun _ ↦ by positivity) fun k ↦ ?_
  rw [one_mul]
  exact (div_le_self (by positivity)
    (by linarith [mul_pos hz2 (pow_pos hz1_0 (k ^ 2))])).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz1_0.le hz1_1.le (Nat.le_self_pow two_ne_zero k)) hz2.le)

/-- For `0 < z_1 < 1` and `0 < z_2`, the expected number of parts under `squareThinnedSampler`
equals `squareBoltzmannExpectedLength z1 z2` and has exact series
`∑' k : ℕ, z_2 * z_1 ^ (k ^ 2) / (1 + z_2 * z_1 ^ (k ^ 2))`. -/
theorem squareBoltzmannExpectedLength_eq_tsum {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    squareBoltzmannExpectedLength z1 z2 =
      ∑' k : ℕ, z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)) := by
  have hpair := integral_sum_occupancyInd_squareThinnedSampler hz1_0 hz1_1 hz2 (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (summable_squareLengthTerm hz1_0 hz1_1 hz2)
  simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hpair
  rw [squareBoltzmannExpectedLength_def,
    ← integral_thinnedOutput_eq_tsum_squareBoltzmannPMF hz1_0 hz1_1 hz2
      (fun γ ↦ (γ.card : ℝ)) hpair.2,
    hpair.1]

/-- Under `squareThinnedSampler` for `0 < z_1 < 1` and `0 < z_2`, the expected output cardinality
equals `squareBoltzmannExpectedLength z1 z2`. -/
theorem integral_card_thinnedOutputFinset_squareThinnedSampler {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    ∫ ω, ((thinnedOutputFinset Prod.fst
          (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω).card : ℝ)
        ∂(squareThinnedSampler hz1_0.le hz2.le) =
      squareBoltzmannExpectedLength z1 z2 := by
  have hpair := integral_sum_occupancyInd_squareThinnedSampler hz1_0 hz1_1 hz2 (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (summable_squareLengthTerm hz1_0 hz1_1 hz2)
  simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hpair
  rw [hpair.1, squareBoltzmannExpectedLength_eq_tsum hz1_0 hz1_1 hz2]

/-- For `0 < z_1 < 1` and `0 < z_2`, `squareBoltzmannExpectedLength z1 z2` equals
`squareExpectedYoungDiagram z1 z2 0`. -/
theorem squareBoltzmannExpectedLength_eq_squareExpectedYoungDiagram_zero {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    squareBoltzmannExpectedLength z1 z2 = squareExpectedYoungDiagram z1 z2 0 := by
  rw [squareBoltzmannExpectedLength_eq_tsum hz1_0 hz1_1 hz2, squareExpectedYoungDiagram_def]
  exact tsum_congr fun k ↦ by simp

private lemma summable_squareSizeTerm {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    Summable (fun k : ℕ ↦ ((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))) := by
  have hnorm : ‖z1‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hz1_0]; exact hz1_1
  have hlin := ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.comp_injective
    (fun a b hab ↦ Nat.pow_left_injective two_ne_zero hab :
      Function.Injective fun k : ℕ ↦ k ^ 2)).mul_left z2
  refine hlin.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  dsimp [Function.comp_def]
  calc
    ((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2)))
        ≤ ((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) (by linarith [mul_pos hz2 (pow_pos hz1_0 (k ^ 2))]))
        (Nat.cast_nonneg _)
    _ = z2 * (((k ^ 2 : ℕ) : ℝ) * z1 ^ (k ^ 2)) := by ring

private lemma sum_natEquivSquareAtom_symm_sq_eq_powersetSize
    (γ : Finset {m : ℕ // IsSquare m}) :
    (∑ s ∈ γ, ((natEquivSquareAtom.symm s ^ 2 : ℕ) : ℝ)) =
      (powersetSize Subtype.val γ : ℝ) := by
  rw [powersetSize_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hEq := congrArg Subtype.val (natEquivSquareAtom.apply_symm_apply s)
  exact_mod_cast hEq

/-- For `0 < z_1 < 1` and `0 < z_2`, the discrete Boltzmann expected size of strict partitions into
squares equals `∑' k : ℕ, (k ^ 2 : ℝ) * (z_2 * z_1 ^ (k ^ 2) / (1 + z_2 * z_1 ^ (k ^ 2)))`. -/
theorem squareBoltzmannExpectedSize_eq_tsum {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    squareBoltzmannExpectedSize z1 z2 =
      ∑' k : ℕ, ((k ^ 2 : ℕ) : ℝ) * (z2 * z1 ^ (k ^ 2) / (1 + z2 * z1 ^ (k ^ 2))) := by
  have hpair := integral_sum_occupancyInd_squareThinnedSampler hz1_0 hz1_1 hz2
    (fun k ↦ ((k ^ 2 : ℕ) : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (summable_squareSizeTerm hz1_0 hz1_1 hz2)
  simp_rw [sum_natEquivSquareAtom_symm_sq_eq_powersetSize] at hpair
  rw [squareBoltzmannExpectedSize_def,
    ← integral_thinnedOutput_eq_tsum_squareBoltzmannPMF hz1_0 hz1_1 hz2
      (fun γ ↦ (powersetSize Subtype.val γ : ℝ)) hpair.2,
    hpair.1]

/-- Under `squareThinnedSampler` for `0 < z_1 < 1` and `0 < z_2`, the expected output size equals
`squareBoltzmannExpectedSize z1 z2`. -/
theorem integral_powersetSize_thinnedOutputFinset_squareThinnedSampler {z1 z2 : ℝ}
    (hz1_0 : 0 < z1) (hz1_1 : z1 < 1) (hz2 : 0 < z2) :
    ∫ ω, (powersetSize Subtype.val
          (thinnedOutputFinset Prod.fst
            (fun k (ω : OccupancySpace (Option {m : ℕ // IsSquare m})) ↦ (ω.2 k).val) ω) : ℝ)
        ∂(squareThinnedSampler hz1_0.le hz2.le) =
      squareBoltzmannExpectedSize z1 z2 := by
  have hpair := integral_sum_occupancyInd_squareThinnedSampler hz1_0 hz1_1 hz2
    (fun k ↦ ((k ^ 2 : ℕ) : ℝ)) (fun _ ↦ Nat.cast_nonneg _)
    (summable_squareSizeTerm hz1_0 hz1_1 hz2)
  simp_rw [sum_natEquivSquareAtom_symm_sq_eq_powersetSize] at hpair
  rw [hpair.1, squareBoltzmannExpectedSize_eq_tsum hz1_0 hz1_1 hz2]

end Papers.arxiv_2601_09508
