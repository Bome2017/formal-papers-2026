module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, Rajarshi Mukherjee, James
   M. Robins, Zixiao Wang, "Improved Variance Estimation in Homoskedastic Nonparametric
   Random-Design Regression via a Two-Scale Approach", arXiv:2609.08783v1,
   https://arxiv.org/abs/2609.08783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08783.ClosePairBenchmark
public import Papers.arxiv_2609_08783.ClosePairEstimators
public import Papers.arxiv_2609_08783.ClosePairGeometry
public import Papers.arxiv_2609_08783.DyadicPartition
public import Papers.arxiv_2609_08783.ErrorMoments
public import Papers.arxiv_2609_08783.HolderClasses
public import Papers.arxiv_2609_08783.ModelAndDesign
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Direct Close-Pair Benchmark: Lower Bounds and Sharp Saturation Rate

Formalizes the lower-bound and sharp-rate conclusions of Appendix B.2 (`prop:raw-close-pair`,
`eq:direct-pair-variance-lower`, `eq:direct-pair-affine-bias-bounds`,
`eq:direct-pair-affine-variance-upper`, `eq:direct-pair-generic-sharp-rate`, `m.tex:2550--2570,
2764--2872`) of Dobriban, Mukherjee, Robins, and Wang (`arXiv:2609.08783v1`). Minimax optimality
and optimal bandwidth scaling (`eq:direct-pair-minimax-family`, `eq:direct-pair-optimal-bandwidth`)
follow in `ClosePairMinimax.lean`.

## Main declarations

* `Papers.«arxiv-2609.08783».closePairBandwidthSet`: admissible bandwidth set
  `𝔅_n = {δ ∈ (0, δ₀] : n δ^d ≥ m₀}`.
* `Papers.«arxiv-2609.08783».directPair_variance_lower`: uniform-design three-point error law
  giving the variance-order lower bound `c / (n δ^d)` (`eq:direct-pair-variance-lower`).
* `Papers.«arxiv-2609.08783».directPair_affine_bias_variance_bounds`: conditional bias two-sided
  bounds and variance upper bound for the cutoff linear regression witness
  (`eq:direct-pair-affine-bias-bounds`, `eq:direct-pair-affine-variance-upper`).
* `Papers.«arxiv-2609.08783».prop_raw_close_pair_sharp`: two-sided sharp minimax rate
  `c ((n δ^d)⁻¹ + H_n^4 δ^4) ≤ sup_θ R(θ, δ) ≤ C ((n δ^d)⁻¹ + H_n^4 δ^4)`
  (`prop:raw-close-pair`, `eq:direct-pair-generic-sharp-rate`).

## Source correspondence

* `m.tex`, Appendix B.2 (`prop:raw-close-pair`, lines 2550--2570 and 2764--2872).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_08783

/-! ### 1. Admissible close-pair bandwidth set (`m.tex:2570--2571`) -/


/-- Admissible close-pair bandwidth set `𝔅_n = {δ ∈ (0, δ₀] : n δ^d ≥ m₀}` (`m.tex:2571`). -/
def closePairBandwidthSet (δ₀ m₀ : ℝ) (n d : ℕ) : Set ℝ :=
  {δ : ℝ | 0 < δ ∧ δ ≤ δ₀ ∧ m₀ ≤ (n : ℝ) * δ ^ d}

lemma mem_closePairBandwidthSet_iff (δ₀ m₀ : ℝ) (n d : ℕ) (δ : ℝ) :
    δ ∈ closePairBandwidthSet δ₀ m₀ n d ↔ 0 < δ ∧ δ ≤ δ₀ ∧ m₀ ≤ (n : ℝ) * δ ^ d := by rfl

/-! ### 2. Three-point error law `Q_{v₀}` and pair-difference law (`m.tex:2765--2785`) -/

private noncomputable def threePointErrorLaw (v₀ A : ℝ) : Measure ℝ :=
  ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac A +
    ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac (-A) +
    ENNReal.ofReal (1 - v₀ / A ^ 2) • Measure.dirac 0

private lemma isProbabilityMeasure_threePointErrorLaw {v₀ A : ℝ} (hv₀ : 0 ≤ v₀)
    (hA : 0 < A) (hvA : v₀ ≤ A ^ 2) :
    IsProbabilityMeasure (threePointErrorLaw v₀ A) := by
  refine ⟨?_⟩
  have h1 : 0 ≤ v₀ / (2 * A ^ 2) := div_nonneg hv₀ (by positivity)
  have h2 : 0 ≤ 1 - v₀ / A ^ 2 := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hA)).mpr hvA)
  simp only [threePointErrorLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add h1 h1, ← ENNReal.ofReal_add (add_nonneg h1 h1) h2]
  have hsum : v₀ / (2 * A ^ 2) + v₀ / (2 * A ^ 2) + (1 - v₀ / A ^ 2) = 1 := by
    field_simp [hA.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

private lemma integrable_threePointErrorLaw (v₀ A : ℝ) (g : ℝ → ℝ) :
    Integrable g (threePointErrorLaw v₀ A) := by
  have h1 : Integrable g (ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac A) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h2 : Integrable g (ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac (-A)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h3 : Integrable g (ENNReal.ofReal (1 - v₀ / A ^ 2) • Measure.dirac 0) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  exact (h1.add_measure h2).add_measure h3

private lemma integral_threePointErrorLaw {v₀ A : ℝ} (hv₀ : 0 ≤ v₀) (hA : 0 < A)
    (hvA : v₀ ≤ A ^ 2) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ u, g u ∂(threePointErrorLaw v₀ A) =
      (v₀ / (2 * A ^ 2)) * g A + (v₀ / (2 * A ^ 2)) * g (-A) + (1 - v₀ / A ^ 2) * g 0 := by
  have h1 : Integrable g (ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac A) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h2 : Integrable g (ENNReal.ofReal (v₀ / (2 * A ^ 2)) • Measure.dirac (-A)) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have h3 : Integrable g (ENNReal.ofReal (1 - v₀ / A ^ 2) • Measure.dirac 0) :=
    Integrable.smul_measure (integrable_dirac (by simp)) (by simp)
  have hn1 : 0 ≤ v₀ / (2 * A ^ 2) := div_nonneg hv₀ (by positivity)
  have hn2 : 0 ≤ 1 - v₀ / A ^ 2 := sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hA)).mpr hvA)
  rw [threePointErrorLaw, integral_add_measure (h1.add_measure h2) h3,
    integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac' g A hg.stronglyMeasurable,
    integral_dirac' g (-A) hg.stronglyMeasurable, integral_dirac' g 0 hg.stronglyMeasurable,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal hn1, ENNReal.toReal_ofReal hn2]

private lemma integral_threePointErrorLaw_poly {v₀ A : ℝ} (hv₀ : 0 ≤ v₀) (hA : 0 < A)
    (hvA : v₀ ≤ A ^ 2) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    ∫ u, (a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) ∂(threePointErrorLaw v₀ A) =
      a₀ + a₂ * v₀ + a₄ * (A ^ 2 * v₀) := by
  have hm : Measurable (fun u : ℝ => a₀ + a₁ * u + a₂ * u ^ 2 + a₃ * u ^ 3 + a₄ * u ^ 4) := by
    fun_prop
  rw [integral_threePointErrorLaw hv₀ hA hvA hm]
  field_simp [hA.ne']
  ring

private lemma ae_mem_Icc_threePointErrorLaw {v₀ A : ℝ} (hA : 0 ≤ A) :
    ∀ᵐ u ∂(threePointErrorLaw v₀ A), u ∈ Set.Icc (-A) A := by
  rw [ae_iff]
  have hmem1 : A ∈ Set.Icc (-A) A := ⟨by linarith, le_rfl⟩
  have hmem2 : -A ∈ Set.Icc (-A) A := ⟨le_rfl, by linarith⟩
  have hmem3 : (0 : ℝ) ∈ Set.Icc (-A) A := ⟨by linarith, hA⟩
  have hnot : ∀ x ∈ Set.Icc (-A) A, (Measure.dirac x) {a | a ∉ Set.Icc (-A) A} = 0 :=
    fun x hx => by
      change (Measure.dirac x) (Set.Icc (-A) A)ᶜ = 0
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
      simpa using hx
  simp only [threePointErrorLaw, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hnot A hmem1, hnot (-A) hmem2, hnot 0 hmem3, mul_zero, add_zero]

private lemma errorMomentsAt_threePointErrorLaw {c : ModelConstants} {v₀ A : ℝ}
    (hv₀_pos : 0 < v₀) (hv₀_lt : v₀ < c.vMax) (hA_pos : 0 < A)
    (hA2_lo : c.vMax < A ^ 2) (hA2_hi : A ^ 2 < c.M4 / c.vMax) :
    ErrorMomentsAt c.M4 v₀ (ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin c.d))
      (threePointErrorLaw v₀ A)) 0 := by
  have hvA : v₀ ≤ A ^ 2 := (hv₀_lt.trans hA2_lo).le
  have hQ0 : ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin c.d))
      (threePointErrorLaw v₀ A) 0 = threePointErrorLaw v₀ A :=
    ProbabilityTheory.Kernel.const_apply _ _
  rw [ErrorMomentsAt_def, hQ0]
  refine ⟨?_, ?_, integrable_threePointErrorLaw _ _ _, ?_⟩
  · rw [integral_threePointErrorLaw (g := fun u : ℝ => u) hv₀_pos.le hA_pos hvA measurable_id]
    ring
  · rw [integral_threePointErrorLaw (g := fun u : ℝ => u ^ 2) hv₀_pos.le hA_pos hvA
      (measurable_id.pow_const 2)]
    field_simp [hA_pos.ne']; ring
  · rw [integral_threePointErrorLaw (g := fun u : ℝ => u ^ 4) hv₀_pos.le hA_pos hvA
      (measurable_id.pow_const 4)]
    have h4 : (v₀ / (2 * A ^ 2)) * A ^ 4 + (v₀ / (2 * A ^ 2)) * (-A) ^ 4 +
        (1 - v₀ / A ^ 2) * (0 : ℝ) ^ 4 = A ^ 2 * v₀ := by
      field_simp [hA_pos.ne']; ring
    rw [h4]
    have hvMax_pos : 0 < c.vMax := lt_of_lt_of_le c.zero_lt_vMin c.vMin_le_vMax
    calc A ^ 2 * v₀ ≤ A ^ 2 * c.vMax := mul_le_mul_of_nonneg_left hv₀_lt.le (sq_nonneg A)
      _ ≤ (c.M4 / c.vMax) * c.vMax := mul_le_mul_of_nonneg_right hA2_hi.le hvMax_pos.le
      _ = c.M4 := div_mul_cancel₀ _ hvMax_pos.ne'

private lemma exists_threePointParams (c : ModelConstants) (hv : c.vMin < c.vMax) :
    ∃ v₀ A : ℝ, v₀ ∈ Set.Ioo c.vMin c.vMax ∧ 0 < A ∧ c.vMax < A ^ 2 ∧ A ^ 2 < c.M4 / c.vMax := by
  have hvMax_pos : 0 < c.vMax := lt_trans c.zero_lt_vMin hv
  have hlt : c.vMax < c.M4 / c.vMax := (lt_div_iff₀ hvMax_pos).mpr (by
    nlinarith [c.vMax_sq_lt_M4])
  refine ⟨(c.vMin + c.vMax) / 2, Real.sqrt ((c.vMax + c.M4 / c.vMax) / 2),
    ⟨by linarith, by linarith⟩, Real.sqrt_pos.mpr (by linarith), ?_, ?_⟩
  · rw [Real.sq_sqrt (by linarith)]; linarith
  · rw [Real.sq_sqrt (by linarith)]; linarith

private noncomputable def pairDiffSq (p : ℝ × ℝ) : ℝ := (p.1 - p.2) ^ 2 / 2

private lemma measurable_pairDiffSq : Measurable pairDiffSq :=
  ((measurable_fst.sub measurable_snd).pow_const 2).div_const 2

private lemma pairDiffSq_moments {v₀ A : ℝ} (hv₀_pos : 0 < v₀) (hA_pos : 0 < A)
    (hvA : v₀ ≤ A ^ 2) :
    let Q := threePointErrorLaw v₀ A
    let Wlaw := (Q.prod Q).map pairDiffSq
    IsProbabilityMeasure Wlaw ∧
      (∀ᵐ w ∂Wlaw, w ∈ Set.Icc (-(2 * A ^ 2)) (2 * A ^ 2)) ∧
      ∫ w, w ∂Wlaw = v₀ ∧
      0 < Var[id; Wlaw] := by
  intro Q Wlaw
  have : IsProbabilityMeasure Q := isProbabilityMeasure_threePointErrorLaw hv₀_pos.le hA_pos hvA
  have : IsProbabilityMeasure (Q.prod Q) := inferInstance
  have hW_prob : IsProbabilityMeasure Wlaw :=
    (Measure.isProbabilityMeasure_map_iff measurable_pairDiffSq.aemeasurable).mpr inferInstance
  have hae_Q := ae_mem_Icc_threePointErrorLaw (v₀ := v₀) hA_pos.le
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(Q.prod Q),
      p.1 ∈ Set.Icc (-A) A ∧ p.2 ∈ Set.Icc (-A) A :=
    ((Measure.quasiMeasurePreserving_fst (μ := Q) (ν := Q)).ae hae_Q).and
      ((Measure.quasiMeasurePreserving_snd (μ := Q) (ν := Q)).ae hae_Q)
  have hW_supp : ∀ᵐ w ∂Wlaw, w ∈ Set.Icc (-(2 * A ^ 2)) (2 * A ^ 2) := by
    dsimp [Wlaw]
    rw [ae_map_iff (p := fun w : ℝ => w ∈ Set.Icc (-(2 * A ^ 2)) (2 * A ^ 2))
      measurable_pairDiffSq.aemeasurable measurableSet_Icc]
    refine hae_prod.mono fun p ⟨hp1, hp2⟩ => ?_
    have hsub : |p.1 - p.2| ≤ 2 * A := (abs_sub _ _).trans (by
      linarith [abs_le.mpr hp1, abs_le.mpr hp2])
    have hsq : (p.1 - p.2) ^ 2 ≤ (2 * A) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    exact ⟨by dsimp [pairDiffSq]; linarith [sq_nonneg (p.1 - p.2), sq_nonneg A],
      by dsimp [pairDiffSq]; linarith [show (2 * A) ^ 2 = 4 * A ^ 2 by ring]⟩
  have hint_prod_cont : ∀ (f : ℝ × ℝ → ℝ), Continuous f → Integrable f (Q.prod Q) := fun f hf => by
    have hcomp : IsCompact (Set.Icc (-A) A ×ˢ Set.Icc (-A) A) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := (hcomp.image hf.norm).bddAbove
    refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
    exact hae_prod.mono fun p hp => hC ⟨p, ⟨hp.1, hp.2⟩, rfl⟩
  have hmean : ∫ w, w ∂Wlaw = v₀ := by
    dsimp [Wlaw]
    rw [integral_map (f := fun w : ℝ => w) measurable_pairDiffSq.aemeasurable
      measurable_id.aestronglyMeasurable]
    have hint : Integrable pairDiffSq (Q.prod Q) :=
      hint_prod_cont pairDiffSq (by
        change Continuous fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 / 2; fun_prop)
    rw [integral_prod _ hint]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, pairDiffSq (x, y) ∂Q = x ^ 2 / 2 + v₀ / 2 := fun x => by
      have heq : (fun y : ℝ => pairDiffSq (x, y)) =
          fun y => x ^ 2 / 2 + (-x) * y + (1 / 2 : ℝ) * y ^ 2 + 0 * y ^ 3 + 0 * y ^ 4 := by
        ext y; dsimp [pairDiffSq]; ring
      rw [heq, integral_threePointErrorLaw_poly hv₀_pos.le hA_pos hvA]
      ring
    simp_rw [hinner]
    have heq2 : (fun x : ℝ => x ^ 2 / 2 + v₀ / 2) =
        fun x => v₀ / 2 + 0 * x + (1 / 2 : ℝ) * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 := by
      ext x; ring
    rw [heq2, integral_threePointErrorLaw_poly hv₀_pos.le hA_pos hvA]
    ring
  have hmem_W : MemLp id 2 Wlaw :=
    MemLp.of_bound measurable_id.aestronglyMeasurable (2 * A ^ 2)
      (hW_supp.mono fun w hw => by simpa [Real.norm_eq_abs] using abs_le.mpr hw)
  have hvar_eq : Var[id; Wlaw] = (A ^ 2 * v₀ + v₀ ^ 2) / 2 := by
    rw [variance_eq_integral hmem_W.aemeasurable]
    change ∫ w : ℝ, (w - ∫ y, y ∂Wlaw) ^ 2 ∂Wlaw = _
    rw [hmean]
    dsimp [Wlaw]
    rw [integral_map (f := fun w : ℝ => (w - v₀) ^ 2) measurable_pairDiffSq.aemeasurable
      ((measurable_id.sub_const v₀).pow_const 2).aestronglyMeasurable]
    have hint2 : Integrable (fun p : ℝ × ℝ => (pairDiffSq p - v₀) ^ 2) (Q.prod Q) :=
      hint_prod_cont _ (by dsimp [pairDiffSq]; fun_prop)
    rw [integral_prod _ hint2]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, (pairDiffSq (x, y) - v₀) ^ 2 ∂Q =
        x ^ 4 / 4 + (v₀ / 2) * x ^ 2 + A ^ 2 * v₀ / 4 := fun x => by
      have heq : (fun y : ℝ => (pairDiffSq (x, y) - v₀) ^ 2) =
          fun y => (x ^ 4 / 4 - v₀ * x ^ 2 + v₀ ^ 2) + (-(x ^ 3) + 2 * v₀ * x) * y +
            (3 / 2 * x ^ 2 - v₀) * y ^ 2 + (-x) * y ^ 3 + (1 / 4 : ℝ) * y ^ 4 := by
        ext y; dsimp [pairDiffSq]; ring
      rw [heq, integral_threePointErrorLaw_poly hv₀_pos.le hA_pos hvA]
      ring
    simp_rw [hinner]
    have heq2 : (fun x : ℝ => x ^ 4 / 4 + (v₀ / 2) * x ^ 2 + A ^ 2 * v₀ / 4) =
        fun x => (A ^ 2 * v₀ / 4) + 0 * x + (v₀ / 2) * x ^ 2 + 0 * x ^ 3 + (1 / 4 : ℝ) * x ^ 4 :=
      funext fun x => by ring
    rw [heq2, integral_threePointErrorLaw_poly hv₀_pos.le hA_pos hvA]
    ring
  refine ⟨hW_prob, hW_supp, hmean, ?_⟩
  rw [hvar_eq]
  positivity

/-! ### 3. Disjoint pair-error pushforward and variance lower bound
(`eq:direct-pair-variance-lower`) -/

private lemma pi_map_pairDiffSq_eq {n m : ℕ} (pairIdx : Fin m → Fin n × Fin n)
    (hne : ∀ k : Fin m, (pairIdx k).1 ≠ (pairIdx k).2)
    (hdisj : Pairwise fun k₁ k₂ =>
      Disjoint ({(pairIdx k₁).1, (pairIdx k₁).2} : Finset (Fin n))
        {(pairIdx k₂).1, (pairIdx k₂).2})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : Fin n => μ).map (fun ε : Fin n → ℝ =>
        fun k : Fin m => pairDiffSq (ε (pairIdx k).1, ε (pairIdx k).2)) =
      Measure.pi fun _ : Fin m => ((μ.prod μ).map pairDiffSq) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => μ
  let Wlaw : Measure ℝ := (μ.prod μ).map pairDiffSq
  have : IsProbabilityMeasure P := inferInstance
  have : IsProbabilityMeasure Wlaw :=
    (Measure.isProbabilityMeasure_map_iff measurable_pairDiffSq.aemeasurable).mpr inferInstance
  let g : Fin m → (Fin n → ℝ) → ℝ := fun k ε => pairDiffSq (ε (pairIdx k).1, ε (pairIdx k).2)
  have hg_meas : ∀ k : Fin m, Measurable (g k) := fun k =>
    measurable_pairDiffSq.comp ((measurable_pi_apply (pairIdx k).1).prodMk
      (measurable_pi_apply (pairIdx k).2))
  have hind_pi : iIndepFun (fun (i : Fin n) (ε : Fin n → ℝ) => ε i) P :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hmarg : ∀ k : Fin m, ∀ {s : Set ℝ}, MeasurableSet s → P ((g k) ⁻¹' s) = Wlaw s := by
    intro k s hs
    have hpair_meas : Measurable (fun ε : Fin n → ℝ => (ε (pairIdx k).1, ε (pairIdx k).2)) :=
      (measurable_pi_apply (pairIdx k).1).prodMk (measurable_pi_apply (pairIdx k).2)
    have hpair_eq : P.map (fun ε : Fin n → ℝ => (ε (pairIdx k).1, ε (pairIdx k).2)) = μ.prod μ := by
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply hpair_meas (hA.prod hB)]
      have hpre : (fun ε : Fin n → ℝ => (ε (pairIdx k).1, ε (pairIdx k).2)) ⁻¹' (A ×ˢ B) =
          ((fun ε => ε (pairIdx k).1) ⁻¹' A) ∩ ((fun ε => ε (pairIdx k).2) ⁻¹' B) := rfl
      have hind_k : (fun ε : Fin n → ℝ => ε (pairIdx k).1) ⟂ᵢ[P]
          (fun ε : Fin n → ℝ => ε (pairIdx k).2) := hind_pi.indepFun (hne k)
      rw [hpre, indepFun_iff_measure_inter_preimage_eq_mul.mp hind_k A B hA hB]
      have hmp₁ := (measurePreserving_eval (fun _ : Fin n => μ) (pairIdx k).1).map_eq
      have hmp₂ := (measurePreserving_eval (fun _ : Fin n => μ) (pairIdx k).2).map_eq
      rw [← Measure.map_apply (measurable_pi_apply (pairIdx k).1) hA,
        ← Measure.map_apply (measurable_pi_apply (pairIdx k).2) hB, hmp₁, hmp₂]
    rw [show Wlaw = (μ.prod μ).map pairDiffSq from rfl,
      Measure.map_apply measurable_pairDiffSq hs, ← hpair_eq,
      Measure.map_apply hpair_meas (measurable_pairDiffSq hs)]
    rfl
  let S : Fin m → Finset (Fin n) := fun k => {(pairIdx k).1, (pairIdx k).2}
  have hfin_prod : ∀ T : Finset (Fin m), ∀ (s : Fin m → Set ℝ), (∀ k, MeasurableSet (s k)) →
      P (⋂ k ∈ T, (g k) ⁻¹' (s k)) = ∏ k ∈ T, Wlaw (s k) := by
    intro T
    refine Finset.induction_on T (fun s _ => by simp) fun k T hk ih s hs => ?_
    have hdisj_T : Disjoint (S k) (T.biUnion S) :=
      (Finset.disjoint_biUnion_right (S k) T S).mpr fun j hj =>
        hdisj (ne_of_mem_of_not_mem hj hk).symm
    have hind_set := hind_pi.indepFun_finset (S k) (T.biUnion S) hdisj_T
      (fun _ => measurable_pi_apply _)
    have hmem_k1 : (pairIdx k).1 ∈ S k := Finset.mem_insert_self _ _
    have hmem_k2 : (pairIdx k).2 ∈ S k := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let U_k : Set (S k → ℝ) := {v | pairDiffSq (v ⟨(pairIdx k).1, hmem_k1⟩,
      v ⟨(pairIdx k).2, hmem_k2⟩) ∈ s k}
    have hUk_meas : MeasurableSet U_k :=
      (hs k).preimage (measurable_pairDiffSq.comp
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hmem_T1 : ∀ j ∈ T, (pairIdx j).1 ∈ T.biUnion S := fun j hj =>
      Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩
    have hmem_T2 : ∀ j ∈ T, (pairIdx j).2 ∈ T.biUnion S := fun j hj =>
      Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    let U_T : Set (T.biUnion S → ℝ) := ⋂ j ∈ T, {v |
      ∃ (h1 : (pairIdx j).1 ∈ T.biUnion S) (h2 : (pairIdx j).2 ∈ T.biUnion S),
        pairDiffSq (v ⟨(pairIdx j).1, h1⟩, v ⟨(pairIdx j).2, h2⟩) ∈ s j}
    have hUT_meas : MeasurableSet U_T :=
      MeasurableSet.biInter T.countable_toSet fun j hj => by
        have heq : {v : T.biUnion S → ℝ | ∃ (h1 : (pairIdx j).1 ∈ T.biUnion S)
            (h2 : (pairIdx j).2 ∈ T.biUnion S),
            pairDiffSq (v ⟨(pairIdx j).1, h1⟩, v ⟨(pairIdx j).2, h2⟩) ∈ s j} =
            {v : T.biUnion S → ℝ | pairDiffSq (v ⟨(pairIdx j).1, hmem_T1 j hj⟩,
              v ⟨(pairIdx j).2, hmem_T2 j hj⟩) ∈ s j} := by
          ext v; simp [hmem_T1 j hj, hmem_T2 j hj]
        rw [heq]
        exact (hs j).preimage (measurable_pairDiffSq.comp
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    have hpre_k : (fun ε : Fin n → ℝ => fun t : S k => ε t.1) ⁻¹' U_k = (g k) ⁻¹' (s k) := rfl
    have hpre_T : (fun ε : Fin n → ℝ => fun t : T.biUnion S => ε t.1) ⁻¹' U_T =
        ⋂ j ∈ T, (g j) ⁻¹' (s j) := by
      ext ε
      simp only [U_T, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, g]
      exact ⟨fun h j hj => by obtain ⟨_, _, h2⟩ := h j hj; exact h2,
        fun h j hj => ⟨hmem_T1 j hj, hmem_T2 j hj, h j hj⟩⟩
    rw [Finset.set_biInter_insert, ← hpre_k, ← hpre_T,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind_set U_k U_T hUk_meas hUT_meas,
      hpre_k, hpre_T, hmarg k (hs k), ih s hs, Finset.prod_insert hk]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_pi_iff.mpr hg_meas) (.univ_pi hs)]
  have hpre_univ : (fun ε : Fin n → ℝ => fun k : Fin m => g k ε) ⁻¹' Set.univ.pi s =
      ⋂ k ∈ (Finset.univ : Finset (Fin m)), (g k) ⁻¹' (s k) := by
    ext ε; simp
  rw [hpre_univ, hfin_prod Finset.univ s hs]

/-- Variance-order minimax lower bound under the uniform design and three-point error law
(`eq:direct-pair-variance-lower`, `m.tex:2764--2797`). -/
theorem directPair_variance_lower (c : ModelConstants) (hd : 0 < c.d)
    (hv : c.vMin < c.vMax) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ c_var > 0, ∃ δ₀ > 0, ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → m₀ ≤ (n : ℝ) * δ ^ c.d →
        ∃ θ₀ : RegressionParam c.d, InTheta c θ₀ ∧
          c_var * ((n : ℝ) * δ ^ c.d)⁻¹ ≤
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ₀.f (ω.1 i) + ω.2 i) - θ₀.sigmaSq) ^ 2
                ∂(jointSampleLaw θ₀ n) := by
  obtain ⟨v₀, A, hv₀_mem, hA_pos, hA2_lo, hA2_hi⟩ := exists_threePointParams c hv
  have hv₀_pos : 0 < v₀ := lt_trans c.zero_lt_vMin hv₀_mem.1
  have hvA : v₀ ≤ A ^ 2 := (hv₀_mem.2.trans hA2_lo).le
  let Q₀ : Measure ℝ := threePointErrorLaw v₀ A
  have hQ₀_prob : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_threePointErrorLaw hv₀_pos.le hA_pos hvA
  let Wlaw : Measure ℝ := (Q₀.prod Q₀).map pairDiffSq
  obtain ⟨hW_prob, hW_supp, hW_mean, hW_var⟩ := pairDiffSq_moments hv₀_pos hA_pos hvA
  have : IsProbabilityMeasure Wlaw := hW_prob
  obtain ⟨c_clip, hc_clip, M₀, hclip_lb⟩ :=
    clipped_average_variance_lower (μ := Wlaw) (B := 2 * A ^ 2) (vMin := c.vMin) (vMax := c.vMax)
      hW_supp (by rw [hW_mean]; exact hv₀_mem) hW_var
  obtain ⟨c₁, hc₁, C₁, hc₁_lt, c₂, hc₂, δ₀, hδ₀, hgeom⟩ := directPair_geometry hd hlam
  let Qk : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin c.d)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin c.d)) Q₀
  let θ₀ : RegressionParam c.d :=
    { p := pUnif c.d
      f := fun _ => (0 : ℝ)
      sigmaSq := v₀
      Q := Qk
      isMarkovKernel_Q := inferInstance
      measurable_p := by rw [pUnif_eq]; exact measurable_const
      measurable_f := measurable_const }
  have hθ₀_in : InTheta c θ₀ := by
    have hU_ne : c.U.Nonempty := (nonempty_unitCube c.d).mono c.unitCube_subset_U
    rw [InTheta_def]
    refine ⟨?_, ?_, hv₀_mem.1.le, hv₀_mem.2.le, ?_⟩
    · refine ⟨fun _ => (1 : ℝ),
        const_mem_holderBall 1 hU_ne (by rw [abs_one]; exact c.one_le_L),
        fun x _ => pUnif_def c.d x, ?_, ?_⟩
      · exact Filter.Eventually.of_forall fun x => by
          dsimp [θ₀]; rw [pUnif_def]; exact ⟨c.pMin_lt_one.le, c.one_lt_pMax.le⟩
      · dsimp [θ₀]; simp_rw [pUnif_def]
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_unitCube c.d,
          ENNReal.toReal_one]
    · refine ⟨fun _ => (0 : ℝ),
        const_mem_holderBall 0 hU_ne (by rw [abs_zero]; exact c.zero_lt_L.le),
        fun _ _ => rfl⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      have hQx : Qk x = Qk 0 := by
        rw [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.const_apply]
      have h0 := errorMomentsAt_threePointErrorLaw (c := c) hv₀_pos hv₀_mem.2 hA_pos hA2_lo
        hA2_hi
      rw [ErrorMomentsAt_def] at h0 ⊢
      rwa [hQx]
  let m₀ : ℝ := max 1 ((M₀ : ℝ) / c₁)
  let c_var : ℝ := c₂ * (c_clip / C₁)
  have hC₁_pos : 0 < C₁ := lt_trans hc₁ hc₁_lt
  refine ⟨c_var, by positivity, δ₀, hδ₀, m₀, le_max_left _ _,
    fun n hn δ hδ0 hδ_le hμ_ge => ?_⟩
  have hμ1 : 1 ≤ (n : ℝ) * δ ^ c.d := le_trans (le_max_left _ _) hμ_ge
  obtain ⟨E, hE_meas, hE_prob, hE_ev⟩ := hgeom n δ hδ0 hδ_le hμ1
  refine ⟨θ₀, hθ₀_in, ?_⟩
  have : IsProbabilityMeasure (designMeasure θ₀.p) := isProbabilityMeasure_designUnif c.d
  have : IsProbabilityMeasure (designPiMeasure θ₀.p n) := by
    rw [designPiMeasure_def]; infer_instance
  have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ₀.Q n) :=
    isMarkovKernel_errorPiKernel θ₀.Q θ₀.isMarkovKernel_Q n
  have : IsProbabilityMeasure (jointSampleLaw θ₀ n) :=
    isProbabilityMeasure_jointSampleLaw_of_inTheta hθ₀_in n
  let r := dyadicScaleExp lam0 n
  let F : SampleSpace c.d n → ℝ := fun ω =>
    directPairClippedEst c hd r δ (ω.1, fun i => θ₀.f (ω.1 i) + ω.2 i)
  have hF_int : Integrable (fun ω => (F ω - θ₀.sigmaSq) ^ 2) (jointSampleLaw θ₀ n) :=
    integrable_directPairClippedEst_sq_sub c hd r δ hθ₀_in
  rw [integral_jointSampleLaw_eq θ₀ hF_int]
  let condRisk : (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ := fun x =>
    condExpGivenX θ₀ (fun ω => (F ω - θ₀.sigmaSq) ^ 2) x
  have hcondRisk_int : Integrable condRisk (designPiMeasure θ₀.p n) := by
    have hce_eq : condRisk = fun x =>
        ∫ ε, (F (x, ε) - θ₀.sigmaSq) ^ 2 ∂(errorPiKernel θ₀.Q n x) :=
      funext fun x => condExpGivenX_def θ₀ (fun ω => (F ω - θ₀.sigmaSq) ^ 2) x
    have hF_int' : Integrable (fun ω => (F ω - θ₀.sigmaSq) ^ 2)
        ((designPiMeasure θ₀.p n) ⊗ₘ (errorPiKernel θ₀.Q n)) := by
      rwa [← jointSampleLaw_def]
    rw [hce_eq]; exact hF_int'.integral_compProd
  have hcond_nn : ∀ X, 0 ≤ condRisk X := fun X => by
    dsimp [condRisk]; rw [condExpGivenX_def]; exact integral_nonneg fun _ => sq_nonneg _
  have hcond_E : ∀ X ∈ E, (c_clip / C₁) * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ condRisk X := fun X hX => by
    obtain ⟨hM_lo, hM_hi, _⟩ := hE_ev X hX
    let A_X := directClosePairs hd r X δ
    let m : ℕ := A_X.card
    have hm_ge_M0 : M₀ ≤ m := by
      have hm_r : (M₀ : ℝ) ≤ (m : ℝ) := by
        calc (M₀ : ℝ) = c₁ * ((M₀ : ℝ) / c₁) := by field_simp [hc₁.ne']
          _ ≤ c₁ * m₀ := mul_le_mul_of_nonneg_left (le_max_right _ _) hc₁.le
          _ ≤ c₁ * ((n : ℝ) * δ ^ c.d) := mul_le_mul_of_nonneg_left hμ_ge hc₁.le
          _ ≤ (m : ℝ) := hM_lo
      exact_mod_cast hm_r
    have hm_pos : 0 < m := by
      have hm_r : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos hc₁ (by linarith)) hM_lo
      exact_mod_cast hm_r
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    let eFun : Fin m ≃ {e // e ∈ A_X} := A_X.equivFin.symm
    let pairIdx : Fin m → Fin n × Fin n := fun k => ((eFun k).1.2.1, (eFun k).1.2.2)
    have hne : ∀ k : Fin m, (pairIdx k).1 ≠ (pairIdx k).2 := fun k =>
      (lt_of_mem_directClosePairs (eFun k).2).ne
    have hdisj : Pairwise fun k₁ k₂ =>
        Disjoint ({(pairIdx k₁).1, (pairIdx k₁).2} : Finset (Fin n))
          {(pairIdx k₂).1, (pairIdx k₂).2} := fun k₁ k₂ hne_k => by
      have he_ne : (eFun k₁).1 ≠ (eFun k₂).1 := fun he =>
        hne_k (eFun.injective (Subtype.ext he))
      exact pairwise_disjoint_directClosePairs hd r X δ
        (Finset.mem_coe.mpr (eFun k₁).2) (Finset.mem_coe.mpr (eFun k₂).2) he_ne
    have hmap := pi_map_pairDiffSq_eq pairIdx hne hdisj Q₀
    let Φ : (Fin n → ℝ) → (Fin m → ℝ) :=
      fun ε k => pairDiffSq (ε (pairIdx k).1, ε (pairIdx k).2)
    have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun k =>
      measurable_pairDiffSq.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    have hclip_eq : ∀ ε : Fin n → ℝ,
        F (X, ε) = clipInterval c.vMin c.vMax ((m : ℝ)⁻¹ * ∑ k : Fin m, Φ ε k) := fun ε => by
      dsimp [F]
      rw [directPairClippedEst_def, directPairUnclippedEst_def]
      simp only [show 0 < (directClosePairs hd r X δ).card from hm_pos, ↓reduceIte,
        show ∀ i, θ₀.f (X i) + ε i = ε i from fun i => zero_add (ε i)]
      congr 2
      have hsum_eq : ∑ e ∈ A_X, (ε e.2.1 - ε e.2.2) ^ 2 / 2 =
          ∑ k : Fin m, Φ ε k := by
        rw [← Finset.sum_coe_sort A_X]
        exact (Equiv.sum_comp eFun fun e => pairDiffSq (ε e.1.2.1, ε e.1.2.2)).symm
      exact hsum_eq
    have hcond_eq : condRisk X =
        ∫ w : Fin m → ℝ, (clipInterval c.vMin c.vMax ((m : ℝ)⁻¹ * ∑ k : Fin m, w k) - v₀) ^ 2
          ∂(Measure.pi fun _ : Fin m => Wlaw) := by
      dsimp [condRisk]
      rw [condExpGivenX_def, errorPiKernel_apply θ₀.Q θ₀.isMarkovKernel_Q n X]
      have hQ_eq : (fun i : Fin n => θ₀.Q (X i)) = fun _ => Q₀ := funext fun i =>
        ProbabilityTheory.Kernel.const_apply Q₀ (X i)
      rw [hQ_eq]
      simp_rw [hclip_eq]
      dsimp [θ₀]
      rw [← hmap]
      exact (integral_map hΦ_meas.aemeasurable
        ((((continuous_clipInterval c.vMin c.vMax).measurable.comp
          (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ =>
            measurable_pi_apply k))).sub_const v₀).pow_const 2).aestronglyMeasurable).symm
    have hlow := hclip_lb m hm_ge_M0
    rw [hW_mean] at hlow
    have hMinv_ge : C₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ (m : ℝ)⁻¹ := by
      calc C₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ = (C₁ * ((n : ℝ) * δ ^ c.d))⁻¹ := (mul_inv _ _).symm
        _ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos_r hM_hi
    calc (c_clip / C₁) * ((n : ℝ) * δ ^ c.d)⁻¹
        = c_clip * (C₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹) := by ring
      _ ≤ c_clip * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hMinv_ge hc_clip.le
      _ = c_clip / (m : ℝ) := by ring
      _ ≤ ∫ w : Fin m → ℝ, (clipInterval c.vMin c.vMax ((m : ℝ)⁻¹ * ∑ k : Fin m, w k) - v₀) ^ 2
            ∂(Measure.pi fun _ : Fin m => Wlaw) := hlow
      _ = condRisk X := hcond_eq.symm
  let c_lo_val : ℝ := (c_clip / C₁) * ((n : ℝ) * δ ^ c.d)⁻¹
  have hc_lo_nn : 0 ≤ c_lo_val := by positivity
  have hint_ind : c_var * ((n : ℝ) * δ ^ c.d)⁻¹ ≤
      ∫ X, E.indicator (fun _ => c_lo_val) X ∂(designPiMeasure θ₀.p n) := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
      mul_comm ((designPiMeasure θ₀.p n).real E) c_lo_val]
    calc c_var * ((n : ℝ) * δ ^ c.d)⁻¹
        = c_lo_val * c₂ := by dsimp [c_var, c_lo_val]; ring
      _ ≤ c_lo_val * (designPiMeasure θ₀.p n).real E := by
          dsimp [θ₀]; exact mul_le_mul_of_nonneg_left hE_prob hc_lo_nn
  refine hint_ind.trans (integral_mono ((integrable_const c_lo_val).indicator hE_meas)
    hcondRisk_int fun X => ?_)
  by_cases hX : X ∈ E
  · rw [Set.indicator_of_mem hX]; exact hcond_E X hX
  · rw [Set.indicator_of_notMem hX]; exact hcond_nn X

/-! ### 4. Affine witness conditional bias & variance bounds (`eq:direct-pair-affine-bias-bounds`,
`eq:direct-pair-affine-variance-upper`, `m.tex:2799--2823`) -/

private lemma directPair_coord_diff_le {d : ℕ} (hd : 0 < d) (lam0 : ℝ) (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ) {X : Fin n → EuclideanSpace ℝ (Fin d)}
    {e : CellIndex d (dyadicScaleExp lam0 n) × Fin n × Fin n}
    (he : e ∈ directClosePairs hd (dyadicScaleExp lam0 n) X δ) (j : Fin d) :
    |X e.2.1 j - X e.2.2 j| ≤ 2 * cellScale d lam0 n * δ := by
  obtain ⟨_, _, _, _, _, hclose⟩ :=
    (mem_directClosePairs_iff hd (dyadicScaleExp lam0 n) X δ e).mp he
  have hcoord_eq : X e.2.1 j - X e.2.2 j =
      cellSide d (dyadicScaleExp lam0 n) j *
        (normCoord e.1 (X e.2.1) j - normCoord e.1 (X e.2.2) j) := by
    rw [normCoord_apply, normCoord_apply]
    have hs : cellSide d (dyadicScaleExp lam0 n) j ≠ 0 := (cellSide_pos d _ j).ne'
    field_simp [hs]; ring
  have hside : cellSide d (dyadicScaleExp lam0 n) j ≤ 2 * cellScale d lam0 n := by
    rw [cellScale_eq_two_pow]; exact (cellSide_aspect_bounds hd _ j).2
  have hlinf : |normCoord e.1 (X e.2.1) j - normCoord e.1 (X e.2.2) j| ≤ δ :=
    ((linfNorm_le_iff hδ0).mp hclose) j
  rw [hcoord_eq, abs_mul, abs_of_pos (cellSide_pos d _ j)]
  have hH_nn : 0 ≤ cellScale d lam0 n := (cellScale_pos d lam0 n).le
  calc cellSide d (dyadicScaleExp lam0 n) j *
        |normCoord e.1 (X e.2.1) j - normCoord e.1 (X e.2.2) j|
      ≤ (2 * cellScale d lam0 n) * δ :=
        mul_le_mul hside hlinf (abs_nonneg _) (by positivity)
    _ = 2 * cellScale d lam0 n * δ := by ring

/-- Conditional bias two-sided bounds and conditional variance upper bound for the cutoff linear
regression witness (`eq:direct-pair-affine-bias-bounds`, `eq:direct-pair-affine-variance-upper`,
`m.tex:2799--2823`). -/
theorem directPair_affine_bias_variance_bounds (c : ModelConstants) (hd : 0 < c.d)
    (hv : c.vMin < c.vMax) {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ θ₁ : RegressionParam c.d, InTheta c θ₁ ∧
      (∀ x : EuclideanSpace ℝ (Fin c.d), ErrorMomentsAt c.M4 θ₁.sigmaSq θ₁.Q x) ∧
      θ₁.sigmaSq ∈ Set.Ioo c.vMin c.vMax ∧
      ∃ c_bias > 0, ∃ C_bias > 0, ∃ C_v > 0, ∃ c₂ > 0, ∃ δ₀ > 0, δ₀ ≤ 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → 1 ≤ (n : ℝ) * δ ^ c.d →
        ∃ E : Set (Fin n → EuclideanSpace ℝ (Fin c.d)),
          MeasurableSet E ∧ c₂ ≤ (designPiMeasure θ₁.p n).real E ∧
          ∀ X ∈ E,
            let r := dyadicScaleExp lam0 n
            let H := cellScale c.d lam0 n
            let U : SampleSpace c.d n → ℝ := fun ω =>
              directPairUnclippedEst c hd r δ (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)
            c_bias * H ^ 2 * δ ^ 2 ≤ condExpGivenX θ₁ U X - θ₁.sigmaSq ∧
            condExpGivenX θ₁ U X - θ₁.sigmaSq ≤ C_bias * H ^ 2 * δ ^ 2 ∧
            condVarGivenX θ₁ U X ≤ C_v * ((n : ℝ) * δ ^ c.d)⁻¹ := by
  obtain ⟨v₀, A, hv₀_mem, hA_pos, hA2_lo, hA2_hi⟩ := exists_threePointParams c hv
  have hv₀_pos : 0 < v₀ := lt_trans c.zero_lt_vMin hv₀_mem.1
  have hvA : v₀ ≤ A ^ 2 := (hv₀_mem.2.trans hA2_lo).le
  obtain ⟨a₀, g, ha₀_pos, hg_ball, hg_eq⟩ := exists_smooth_cutoff_linear_mem_holderBall hd
    (lt_trans zero_lt_one c.one_lt_βb) c.zero_lt_L c.isOpen_U c.unitCube_subset_U
  obtain ⟨c₁, hc₁, C₁, hc₁_lt, c₂, hc₂, δ₀_g, hδ₀_g, hgeom⟩ := directPair_geometry hd hlam
  let Q₀ : Measure ℝ := threePointErrorLaw v₀ A
  have hQ₀_prob : IsProbabilityMeasure Q₀ :=
    isProbabilityMeasure_threePointErrorLaw hv₀_pos.le hA_pos hvA
  let Qk : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin c.d)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin c.d)) Q₀
  let f₁ : EuclideanSpace ℝ (Fin c.d) → ℝ :=
    (unitCube c.d).indicator (fun x => a₀ * x ⟨0, hd⟩)
  have hf₁_meas : Measurable f₁ :=
    (measurable_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin c.d => ℝ) ⟨0, hd⟩).measurable).indicator
      (measurableSet_unitCube c.d)
  let θ₁ : RegressionParam c.d :=
    { p := pUnif c.d
      f := f₁
      sigmaSq := v₀
      Q := Qk
      isMarkovKernel_Q := inferInstance
      measurable_p := by rw [pUnif_eq]; exact measurable_const
      measurable_f := hf₁_meas }
  have herr_pt : ∀ x : EuclideanSpace ℝ (Fin c.d), ErrorMomentsAt c.M4 θ₁.sigmaSq θ₁.Q x :=
    fun x => by
      have hQx : Qk x = Qk 0 := by
        rw [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.const_apply]
      have h0 := errorMomentsAt_threePointErrorLaw (c := c) hv₀_pos hv₀_mem.2 hA_pos hA2_lo
        hA2_hi
      rw [ErrorMomentsAt_def] at h0 ⊢
      rwa [show θ₁.Q x = Qk 0 from hQx]
  have hθ₁_in : InTheta c θ₁ := by
    have hU_ne : c.U.Nonempty := (nonempty_unitCube c.d).mono c.unitCube_subset_U
    rw [InTheta_def]
    refine ⟨?_, ?_, hv₀_mem.1.le, hv₀_mem.2.le, Filter.Eventually.of_forall herr_pt⟩
    · refine ⟨fun _ => (1 : ℝ),
        const_mem_holderBall 1 hU_ne (by rw [abs_one]; exact c.one_le_L),
        fun x _ => pUnif_def c.d x, ?_, ?_⟩
      · exact Filter.Eventually.of_forall fun x => by
          dsimp [θ₁]; rw [pUnif_def]; exact ⟨c.pMin_lt_one.le, c.one_lt_pMax.le⟩
      · dsimp [θ₁]; simp_rw [pUnif_def]
        rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_unitCube c.d,
          ENNReal.toReal_one]
    · refine ⟨g, hg_ball, fun x hx => ?_⟩
      dsimp [θ₁, f₁]
      rw [Set.indicator_of_mem hx, hg_eq x hx]
  let c_bias : ℝ := a₀ ^ 2 * c₁ / 2
  let C_bias : ℝ := 2 * a₀ ^ 2
  let C_v : ℝ := (16 * c.vMax * a₀ ^ 2 + 4 * c.M4) / c₁
  let δ₀ : ℝ := min δ₀_g 1
  have hM4_pos : 0 < c.M4 := c.zero_lt_M4
  have hvMax_pos : 0 < c.vMax := lt_trans c.zero_lt_vMin hv
  refine ⟨θ₁, hθ₁_in, herr_pt, hv₀_mem, c_bias, by positivity, C_bias, by positivity, C_v,
    by positivity, c₂, hc₂, δ₀, lt_min hδ₀_g zero_lt_one, min_le_right _ _,
    fun n hn δ hδ0 hδ_le hμ => ?_⟩
  have hδ_g : δ ≤ δ₀_g := hδ_le.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ_le.trans (min_le_right _ _)
  obtain ⟨E₀, hE₀_meas, hE₀_prob, hE₀_ev⟩ := hgeom n δ hδ0 hδ_g hμ
  have : IsProbabilityMeasure (designMeasure θ₁.p) := isProbabilityMeasure_designUnif c.d
  have : IsProbabilityMeasure (designPiMeasure θ₁.p n) := by
    rw [designPiMeasure_def]; infer_instance
  let S_cube : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) :=
    ⋂ i : Fin n, (fun X : Fin n → EuclideanSpace ℝ (Fin c.d) => X i) ⁻¹' unitCube c.d
  have hS_cube_meas : MeasurableSet S_cube :=
    MeasurableSet.iInter fun i => (measurableSet_unitCube c.d).preimage (measurable_pi_apply i)
  have hcube_ae : ∀ᵐ X ∂(designPiMeasure θ₁.p n), X ∈ S_cube := by
    have h1 : ∀ i : Fin n, ∀ᵐ X ∂(designPiMeasure θ₁.p n), X i ∈ unitCube c.d := fun i => by
      rw [designPiMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin n => designMeasure θ₁.p)
        i).quasiMeasurePreserving.ae (ae_mem_unitCube_designMeasure θ₁.p)
    simpa [S_cube] using ae_all_iff.mpr h1
  have hS_compl_zero : (designPiMeasure θ₁.p n).real S_cubeᶜ = 0 := by
    have hzero : (designPiMeasure θ₁.p n) S_cubeᶜ = 0 := ae_iff.mp hcube_ae
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  let E : Set (Fin n → EuclideanSpace ℝ (Fin c.d)) := E₀ ∩ S_cube
  have hE_meas : MeasurableSet E := hE₀_meas.inter hS_cube_meas
  have hE_prob : c₂ ≤ (designPiMeasure θ₁.p n).real E := by
    have hsub : E₀ ⊆ E ∪ S_cubeᶜ := fun X hX => by
      by_cases hXc : X ∈ S_cube
      · exact Or.inl ⟨hX, hXc⟩
      · exact Or.inr hXc
    have hmono := (measureReal_mono (μ := designPiMeasure θ₁.p n) hsub).trans
      (measureReal_union_le E S_cubeᶜ)
    rw [hS_compl_zero, add_zero] at hmono
    exact hE₀_prob.trans hmono
  refine ⟨E, hE_meas, hE_prob, fun X ⟨hXE₀, hXcube⟩ => ?_⟩
  have hx_cube : ∀ i : Fin n, X i ∈ unitCube c.d := fun i =>
    Set.mem_preimage.mp (Set.mem_iInter.mp hXcube i)
  obtain ⟨hM_lo, _, hdir⟩ := hE₀_ev X hXE₀
  let r := dyadicScaleExp lam0 n
  let H := cellScale c.d lam0 n
  let A_X := directClosePairs hd r X δ
  have hM_pos_r : (0 : ℝ) < A_X.card :=
    lt_of_lt_of_le (mul_pos hc₁ (by linarith)) hM_lo
  have hM_pos : 0 < A_X.card := by exact_mod_cast hM_pos_r
  have herr : ∀ i : Fin n, ErrorMomentsAt c.M4 θ₁.sigmaSq θ₁.Q (X i) := fun i => by
    have hQx : Qk (X i) = Qk 0 := by
      rw [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.const_apply]
    have h0 := errorMomentsAt_threePointErrorLaw (c := c) hv₀_pos hv₀_mem.2 hA_pos hA2_lo hA2_hi
    rw [ErrorMomentsAt_def] at h0 ⊢
    rwa [show θ₁.Q (X i) = Qk 0 from hQx]
  have hf_val : ∀ i : Fin n, θ₁.f (X i) = a₀ * X i ⟨0, hd⟩ := fun i => by
    dsimp [θ₁, f₁]
    exact Set.indicator_of_mem (hx_cube i) (fun x => a₀ * x ⟨0, hd⟩)
  have hce := directPair_condExp_eq c hd r δ θ₁ X hM_pos herr
  have hsum_f_eq : ∑ e ∈ A_X, (θ₁.f (X e.2.1) - θ₁.f (X e.2.2)) ^ 2 / 2 =
      (a₀ ^ 2 / 2) * ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hf_val e.2.1, hf_val e.2.2]
    ring
  have hbias_eq : condExpGivenX θ₁ (fun ω => directPairUnclippedEst c hd r δ
      (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)) X - θ₁.sigmaSq =
      (a₀ ^ 2 / 2) * ((A_X.card : ℝ)⁻¹ *
        ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2) := by
    rw [hce, hsum_f_eq]; ring
  have hbias_lo : c_bias * H ^ 2 * δ ^ 2 ≤
      condExpGivenX θ₁ (fun ω => directPairUnclippedEst c hd r δ
        (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)) X - θ₁.sigmaSq := by
    rw [hbias_eq]
    calc c_bias * H ^ 2 * δ ^ 2
        = (a₀ ^ 2 / 2) * (c₁ * H ^ 2 * δ ^ 2) := by dsimp [c_bias]; ring
      _ ≤ (a₀ ^ 2 / 2) * ((A_X.card : ℝ)⁻¹ *
            ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2) :=
          mul_le_mul_of_nonneg_left hdir (by positivity)
  have hcoord_sq : ∀ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 ≤ 4 * H ^ 2 * δ ^ 2 :=
    fun e he => by
      have h1 := directPair_coord_diff_le hd lam0 n hδ0.le he ⟨0, hd⟩
      rw [← sq_abs]
      calc |X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩| ^ 2
          ≤ (2 * H * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * H ^ 2 * δ ^ 2 := by ring
  have hbias_hi : condExpGivenX θ₁ (fun ω => directPairUnclippedEst c hd r δ
      (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)) X - θ₁.sigmaSq ≤ C_bias * H ^ 2 * δ ^ 2 := by
    rw [hbias_eq]
    have havg_le : (A_X.card : ℝ)⁻¹ * ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2 ≤
        4 * H ^ 2 * δ ^ 2 := by
      calc (A_X.card : ℝ)⁻¹ * ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2
          ≤ (A_X.card : ℝ)⁻¹ * ∑ _e ∈ A_X, (4 * H ^ 2 * δ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcoord_sq) (by positivity)
        _ = 4 * H ^ 2 * δ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hM_pos_r.ne', one_mul]
    calc (a₀ ^ 2 / 2) * ((A_X.card : ℝ)⁻¹ *
            ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2)
        ≤ (a₀ ^ 2 / 2) * (4 * H ^ 2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left havg_le (by positivity)
      _ = C_bias * H ^ 2 * δ ^ 2 := by dsimp [C_bias]; ring
  have hvar_hi : condVarGivenX θ₁ (fun ω => directPairUnclippedEst c hd r δ
      (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)) X ≤ C_v * ((n : ℝ) * δ ^ c.d)⁻¹ := by
    have : ∀ i : Fin n, IsProbabilityMeasure (θ₁.Q (X i)) := fun i =>
      θ₁.isMarkovKernel_Q.isProbabilityMeasure (X i)
    have herr' := fun i => (ErrorMomentsAt_def c.M4 θ₁.sigmaSq θ₁.Q (X i)).mp (herr i)
    let U_obs : SampleSpace c.d n → ℝ := fun ω =>
      directPairUnclippedEst c hd r δ (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)
    have hunclip_lp : MemLp (fun ε : Fin n → ℝ => U_obs (X, ε)) 2 (errorPiKernel θ₁.Q n X) :=
      directPair_unclipped_memLp_fiber c hd r δ θ₁ X herr
    have hpyth := condMSE_eq_condVar_add_condBias_sq θ₁ U_obs X θ₁.sigmaSq hunclip_lp
    let A_mat := directPairMatrix hd r X δ
    let fVec : Fin n → ℝ := fun i => θ₁.f (X i)
    have hA_symm : A_mat.IsSymm := directPairMatrix_isSymm hd r X δ
    have hA_tr : A_mat.trace = 1 := directPairMatrix_trace hd r X δ hM_pos
    have hA_tr2 : (A_mat * A_mat).trace = (A_X.card : ℝ)⁻¹ :=
      directPairMatrix_mul_self_trace hd r X δ hM_pos
    have hsig4 : θ₁.sigmaSq ^ 2 ≤ c.M4 :=
      (pow_le_pow_left₀ hv₀_pos.le hv₀_mem.2.le 2).trans c.vMax_sq_lt_M4.le
    have hmse := integral_pi_affine_quadForm_mse_le (μ := fun i => θ₁.Q (X i))
      (fun i => (herr' i).1) (fun i => (herr' i).2.1)
      (fun i => (herr' i).2.2.1) (fun i => (herr i).integral_sq_sub_sq_le (this i))
      c.zero_lt_M4.le hsig4 hA_symm hA_tr fVec
    have hquad_eq : ∫ ε : Fin n → ℝ, (U_obs (X, ε) - θ₁.sigmaSq) ^ 2
          ∂(errorPiKernel θ₁.Q n X) =
        ∫ ε : Fin n → ℝ, ((∑ i, ∑ j, A_mat i j * (fVec i + ε i) * (fVec j + ε j)) -
          θ₁.sigmaSq) ^ 2 ∂(Measure.pi fun i => θ₁.Q (X i)) := by
      rw [errorPiKernel_apply θ₁.Q θ₁.isMarkovKernel_Q n X]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ε => ?_)
      dsimp only [U_obs, A_mat, fVec]
      rw [directPairUnclippedEst_eq_quadForm c hd r δ X (fun i => θ₁.f (X i) + ε i) hM_pos]
    have hbias_quad_eq : ∑ i, ∑ j, A_mat i j * fVec i * fVec j =
        condExpGivenX θ₁ U_obs X - θ₁.sigmaSq := by
      have h0 := directPairUnclippedEst_eq_quadForm c hd r δ X fVec hM_pos
      rw [directPairUnclippedEst_def] at h0
      simp only [show 0 < (directClosePairs hd r X δ).card from hM_pos, ↓reduceIte] at h0
      rw [← h0, hce]
      ring
    have hvar_quad : condVarGivenX θ₁ U_obs X ≤
        8 * θ₁.sigmaSq * ∑ i, (∑ j, A_mat i j * fVec j) ^ 2 + 4 * c.M4 * (A_mat * A_mat).trace := by
      have h1 := hpyth.symm.le.trans (hquad_eq ▸ hmse)
      rw [hbias_quad_eq] at h1
      linarith
    have hH_le1 : H ≤ 1 := cellScale_le_one c.d lam0 n
    have hmulVec_le : ∑ i, (∑ j, A_mat i j * fVec j) ^ 2 ≤
        (A_X.card : ℝ)⁻¹ * (2 * a₀ ^ 2) := by
      rw [directPairMatrix_mulVec_sq hd r X δ fVec, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (A_X.card : ℝ)⁻¹ * ∑ e ∈ A_X, (fVec e.2.1 - fVec e.2.2) ^ 2 / 2
          = (A_X.card : ℝ)⁻¹ * ∑ e ∈ A_X,
              ((a₀ ^ 2 / 2) * (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2) := by
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp [fVec]; rw [hf_val e.2.1, hf_val e.2.2]; ring
        _ = (a₀ ^ 2 / 2) * ((A_X.card : ℝ)⁻¹ *
              ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (a₀ ^ 2 / 2) * (4 * H ^ 2 * δ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (A_X.card : ℝ)⁻¹ * ∑ e ∈ A_X, (X e.2.1 ⟨0, hd⟩ - X e.2.2 ⟨0, hd⟩) ^ 2
                ≤ (A_X.card : ℝ)⁻¹ * ∑ _e ∈ A_X, (4 * H ^ 2 * δ ^ 2) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcoord_sq) (by positivity)
              _ = 4 * H ^ 2 * δ ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
                    inv_mul_cancel₀ hM_pos_r.ne', one_mul]
        _ ≤ (a₀ ^ 2 / 2) * (4 * 1 ^ 2 * 1 ^ 2) := by
            gcongr; exact (cellScale_pos c.d lam0 n).le
        _ = 2 * a₀ ^ 2 := by ring
    have hlin_le : 8 * θ₁.sigmaSq * ∑ i, (∑ j, A_mat i j * fVec j) ^ 2 ≤
        16 * c.vMax * a₀ ^ 2 * (A_X.card : ℝ)⁻¹ := by
      have h1 : 8 * θ₁.sigmaSq ≤ 8 * c.vMax := mul_le_mul_of_nonneg_left hv₀_mem.2.le (by norm_num)
      have h2 := mul_le_mul h1 hmulVec_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by linarith [c.zero_lt_vMin, hv])
      linarith
    have hMinv_le : (A_X.card : ℝ)⁻¹ ≤ c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := by
      calc (A_X.card : ℝ)⁻¹ ≤ (c₁ * ((n : ℝ) * δ ^ c.d))⁻¹ :=
            inv_anti₀ (mul_pos hc₁ (by positivity)) hM_lo
        _ = c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹ := mul_inv _ _
    calc condVarGivenX θ₁ U_obs X
        ≤ 8 * θ₁.sigmaSq * ∑ i, (∑ j, A_mat i j * fVec j) ^ 2 + 4 * c.M4 * (A_mat * A_mat).trace :=
          hvar_quad
      _ ≤ (16 * c.vMax * a₀ ^ 2 + 4 * c.M4) * (A_X.card : ℝ)⁻¹ := by
          rw [hA_tr2]; linarith [hlin_le]
      _ ≤ (16 * c.vMax * a₀ ^ 2 + 4 * c.M4) * (c₁⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹) :=
          mul_le_mul_of_nonneg_left hMinv_le (by positivity)
      _ = C_v * ((n : ℝ) * δ ^ c.d)⁻¹ := by dsimp [C_v]; ring
  exact ⟨hbias_lo, hbias_hi, hvar_hi⟩

/-! ### 5. Sharp saturation rate and minimax rate (`prop:raw-close-pair`,
`eq:direct-pair-generic-sharp-rate`, `eq:direct-pair-minimax-family`,
`eq:direct-pair-optimal-bandwidth`, `m.tex:2550--2591, 2825--2882`) -/

/-- Generic sharp risk rate for `directPairClippedEst` (`prop:raw-close-pair`,
`eq:direct-pair-generic-sharp-rate`, `m.tex:2552--2568, 2825--2872`). -/
theorem prop_raw_close_pair_sharp (c : ModelConstants) (hd : 0 < c.d) (hv : c.vMin < c.vMax)
    {lam0 : ℝ} (hlam : 0 < lam0) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∃ m₀ : ℝ, 1 ≤ m₀ ∧ ∃ c_lo > 0, ∃ C_upp > 0, ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → ∀ δ ∈ closePairBandwidthSet δ₀ m₀ n c.d,
        c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) ≤
          sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ∧
        sSup ((fun θ : RegressionParam c.d =>
            ∫ ω : SampleSpace c.d n,
              (directPairClippedEst c hd (dyadicScaleExp lam0 n) δ
                (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
                ∂(jointSampleLaw θ n)) '' {θ | InTheta c θ}) ≤
          C_upp * (((n : ℝ) * δ ^ c.d)⁻¹ + (cellScale c.d lam0 n) ^ 4 * δ ^ 4) := by
  obtain ⟨C_upp, hC_upp, N_up, hupper⟩ := directPair_risk_upper c hd hlam
  obtain ⟨c_var, hc_var, δ₀_v, hδ₀_v, m₀_v, hm₀_v, hvar_lb⟩ :=
    directPair_variance_lower c hd hv hlam
  obtain ⟨θ₁, hθ₁_in, herr_all, hσ₁_mem, c_bias, hc_bias, C_bias, hC_bias, C_v, hC_v, c₂, hc₂,
    δ₀_b, hδ₀_b, _, haff⟩ := directPair_affine_bias_variance_bounds c hd hv hlam
  let Δ : ℝ := min (θ₁.sigmaSq - c.vMin) (c.vMax - θ₁.sigmaSq)
  have hΔ_pos : 0 < Δ := lt_min (sub_pos.mpr hσ₁_mem.1) (sub_pos.mpr hσ₁_mem.2)
  have hcb_pos : 0 < C_bias + c_bias / 2 := by linarith
  have hH_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / c.d)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / c.d)).comp tendsto_natCast_atTop_atTop
      |>.congr (fun n => by dsimp; rw [neg_div])
  have hH_ev : ∀ᶠ n : ℕ in atTop,
      (cellScale c.d lam0 n) ^ 2 ≤ Δ / (C_bias + c_bias / 2) := by
    have ht : Tendsto (fun n : ℕ => ((2 * lam0) ^ ((1 : ℝ) / c.d) *
        (n : ℝ) ^ (-(1 : ℝ) / c.d)) ^ 2) atTop (𝓝 0) := by
      simpa using (hH_tend.const_mul ((2 * lam0) ^ ((1 : ℝ) / c.d))).pow 2
    have hev_lam : ∀ᶠ n : ℕ in atTop, lam0 ≤ (n : ℝ) :=
      eventually_atTop.mpr ⟨Nat.ceil lam0, fun n hn =>
        (Nat.le_ceil lam0).trans (by exact_mod_cast hn)⟩
    filter_upwards [hev_lam, ht.eventually (Iic_mem_nhds (div_pos hΔ_pos hcb_pos))] with n hn hlt
    have hH_le : cellScale c.d lam0 n ≤ (2 * lam0) ^ ((1 : ℝ) / c.d) *
        (n : ℝ) ^ (-(1 : ℝ) / c.d) := (cellScale_asymp hd hlam hn).2
    exact (pow_le_pow_left₀ (cellScale_pos c.d lam0 n).le hH_le 2).trans hlt
  obtain ⟨N_H, hNH⟩ := eventually_atTop.mp hH_ev
  let δ₀ : ℝ := min δ₀_v (min δ₀_b 1)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₀_v (lt_min hδ₀_b zero_lt_one)
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let m₀ : ℝ := max m₀_v 1
  have hm₀_ge1 : 1 ≤ m₀ := le_max_right _ _
  let c_star : ℝ := c_bias ^ 2 / (8 * C_v)
  have hc_star : 0 < c_star := by positivity
  let c_bias_uncond : ℝ := c₂ * (c_bias ^ 2 / 8)
  have hc_bu_pos : 0 < c_bias_uncond := by positivity
  let c_lo : ℝ := min (min (c_var / 2) (c_var * c_star / 2))
    (min (c_bias_uncond / 2) (c_bias_uncond * c_star⁻¹ / 2))
  have hc_lo_pos : 0 < c_lo := by positivity
  let N₀ : ℕ := max (max N_up 1) N_H
  refine ⟨δ₀, hδ₀_pos, hδ₀_le1, m₀, hm₀_ge1, c_lo, hc_lo_pos, C_upp, hC_upp, N₀,
    fun n hn δ hδ_mem => ?_⟩
  rcases hδ_mem with ⟨hδ0, hδ_le, hμ_ge⟩
  have hδ_le1 : δ ≤ 1 := hδ_le.trans hδ₀_le1
  have hδ_v : δ ≤ δ₀_v := hδ_le.trans (min_le_left _ _)
  have hδ_b : δ ≤ δ₀_b := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_v : m₀_v ≤ (n : ℝ) * δ ^ c.d := (le_max_left _ _).trans hμ_ge
  have hm_1 : 1 ≤ (n : ℝ) * δ ^ c.d := hm₀_ge1.trans hμ_ge
  have hn_up : N_up ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_H : N_H ≤ n := le_trans (le_max_right _ _) hn
  let r := dyadicScaleExp lam0 n
  let H := cellScale c.d lam0 n
  let riskFun : RegressionParam c.d → ℝ := fun θ =>
    ∫ ω : SampleSpace c.d n,
      (directPairClippedEst c hd r δ (ω.1, fun i => θ.f (ω.1 i) + ω.2 i) - θ.sigmaSq) ^ 2
        ∂(jointSampleLaw θ n)
  have hbdd : BddAbove (riskFun '' {θ | InTheta c θ}) :=
    (sSup_inTheta_bounds c (fun {n} => directPairClippedEst c hd r δ) n
      (measurable_directPairClippedEst c hd r n δ)
      (fun ω => by rw [directPairClippedEst_def]; exact clipInterval_mem_Icc c.vMin_le_vMax _)).1
  refine ⟨?_, ?_⟩
  · by_cases hcase : c_star * H ^ 4 * δ ^ 4 ≤ ((n : ℝ) * δ ^ c.d)⁻¹
    · obtain ⟨θ₀, hθ₀_in, hvar_θ₀⟩ := hvar_lb n hn_1 δ hδ0 hδ_v hm_v
      have hsup_ge : riskFun θ₀ ≤ sSup (riskFun '' {θ | InTheta c θ}) :=
        le_csSup hbdd ⟨θ₀, hθ₀_in, rfl⟩
      have hvar_split : c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + H ^ 4 * δ ^ 4) ≤ riskFun θ₀ := by
        have h1 : c_lo * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ (c_var / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)
        have h2 : c_lo * (H ^ 4 * δ ^ 4) ≤ (c_var * c_star / 2) * (H ^ 4 * δ ^ 4) :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
        have h3 : (c_var * c_star / 2) * (H ^ 4 * δ ^ 4) ≤ (c_var / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ := by
          calc (c_var * c_star / 2) * (H ^ 4 * δ ^ 4)
              = (c_var / 2) * (c_star * H ^ 4 * δ ^ 4) := by ring
            _ ≤ (c_var / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ :=
                mul_le_mul_of_nonneg_left hcase (by positivity)
        calc c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + H ^ 4 * δ ^ 4)
            = c_lo * ((n : ℝ) * δ ^ c.d)⁻¹ + c_lo * (H ^ 4 * δ ^ 4) := by ring
          _ ≤ (c_var / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ + (c_var / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ :=
              add_le_add h1 (h2.trans h3)
          _ = c_var * ((n : ℝ) * δ ^ c.d)⁻¹ := by ring
          _ ≤ riskFun θ₀ := hvar_θ₀
      exact hvar_split.trans hsup_ge
    · push Not at hcase
      have hsup_ge : riskFun θ₁ ≤ sSup (riskFun '' {θ | InTheta c θ}) :=
        le_csSup hbdd ⟨θ₁, hθ₁_in, rfl⟩
      obtain ⟨E, hE_meas, hE_prob, hE_ev⟩ := haff n hn_1 δ hδ0 hδ_b hm_1
      have : IsProbabilityMeasure (designMeasure θ₁.p) :=
        isProbabilityMeasure_designMeasure_of_inTheta hθ₁_in
      have : IsProbabilityMeasure (designPiMeasure θ₁.p n) := by
        rw [designPiMeasure_def]; infer_instance
      have : ProbabilityTheory.IsMarkovKernel (errorPiKernel θ₁.Q n) :=
        isMarkovKernel_errorPiKernel θ₁.Q θ₁.isMarkovKernel_Q n
      have : IsProbabilityMeasure (jointSampleLaw θ₁ n) :=
        isProbabilityMeasure_jointSampleLaw_of_inTheta hθ₁_in n
      let F_c : SampleSpace c.d n → ℝ := fun ω =>
        directPairClippedEst c hd r δ (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)
      let U_obs : SampleSpace c.d n → ℝ := fun ω =>
        directPairUnclippedEst c hd r δ (ω.1, fun i => θ₁.f (ω.1 i) + ω.2 i)
      have hF_int : Integrable (fun ω => (F_c ω - θ₁.sigmaSq) ^ 2) (jointSampleLaw θ₁ n) :=
        integrable_directPairClippedEst_sq_sub c hd r δ hθ₁_in
      let condRisk : (Fin n → EuclideanSpace ℝ (Fin c.d)) → ℝ := fun x =>
        condExpGivenX θ₁ (fun ω => (F_c ω - θ₁.sigmaSq) ^ 2) x
      have hcondRisk_int : Integrable condRisk (designPiMeasure θ₁.p n) := by
        have hce_eq : condRisk = fun x =>
            ∫ ε, (F_c (x, ε) - θ₁.sigmaSq) ^ 2 ∂(errorPiKernel θ₁.Q n x) :=
          funext fun x => condExpGivenX_def θ₁ (fun ω => (F_c ω - θ₁.sigmaSq) ^ 2) x
        have hF_int' : Integrable (fun ω => (F_c ω - θ₁.sigmaSq) ^ 2)
            ((designPiMeasure θ₁.p n) ⊗ₘ (errorPiKernel θ₁.Q n)) := by
          rwa [← jointSampleLaw_def]
        rw [hce_eq]; exact hF_int'.integral_compProd
      have hcond_nn : ∀ X, 0 ≤ condRisk X := fun X => by
        dsimp [condRisk]; rw [condExpGivenX_def]; exact integral_nonneg fun _ => sq_nonneg _
      have hH2_le : H ^ 2 * δ ^ 2 ≤ Δ / (C_bias + c_bias / 2) := by
        calc H ^ 2 * δ ^ 2 ≤ H ^ 2 * 1 ^ 2 := by gcongr
          _ = H ^ 2 := by ring
          _ ≤ Δ / (C_bias + c_bias / 2) := hNH n hn_H
      have hcond_E : ∀ X ∈ E, (c_bias ^ 2 / 8) * H ^ 4 * δ ^ 4 ≤ condRisk X := fun X hX => by
        obtain ⟨hb_lo, hb_hi, hv_hi⟩ := hE_ev X hX
        let μ_ε : Measure (Fin n → ℝ) := errorPiKernel θ₁.Q n X
        have : IsProbabilityMeasure μ_ε :=
          (isMarkovKernel_errorPiKernel θ₁.Q θ₁.isMarkovKernel_Q n).isProbabilityMeasure X
        let m_X : ℝ := condExpGivenX θ₁ U_obs X
        let η : ℝ := (c_bias / 2) * H ^ 2 * δ ^ 2
        have hH_pos : 0 < H := cellScale_pos c.d lam0 n
        have hη_pos : 0 < η := by positivity
        let bad_set : Set (Fin n → ℝ) := {ε | η ^ 2 ≤ (U_obs (X, ε) - m_X) ^ 2}
        have hU_meas : Measurable (fun ε : Fin n → ℝ => U_obs (X, ε)) :=
          (measurable_directPairUnclippedEst c hd r n δ).comp
            (measurable_const.prodMk (measurable_pi_iff.mpr fun i => by
              change Measurable (fun ε : Fin n → ℝ => θ₁.f (X i) + ε i)
              exact measurable_const.add (measurable_pi_apply i)))
        have hbad_meas : MeasurableSet bad_set :=
          measurableSet_le measurable_const ((hU_meas.sub_const m_X).pow_const 2)
        have herr_X : ∀ i : Fin n, ErrorMomentsAt c.M4 θ₁.sigmaSq θ₁.Q (X i) :=
          fun i => herr_all (X i)
        have hunclip_lp : MemLp (fun ε : Fin n → ℝ => U_obs (X, ε)) 2 μ_ε :=
          directPair_unclipped_memLp_fiber c hd r δ θ₁ X herr_X
        have hint_var : Integrable (fun ε : Fin n → ℝ => (U_obs (X, ε) - m_X) ^ 2) μ_ε :=
          (hunclip_lp.sub (memLp_const m_X)).integrable_sq
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ_ε)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint_var (η ^ 2)
        have hmarkov' : η ^ 2 * μ_ε.real bad_set ≤ condVarGivenX θ₁ U_obs X := by
          rw [condVarGivenX_def]
          simpa only [Measure.real, smul_eq_mul] using hmarkov
        have hbad_le : μ_ε.real bad_set ≤ 1 / 2 := by
          have hcv : C_v * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ η ^ 2 / 2 := by
            have h1 : C_v * ((n : ℝ) * δ ^ c.d)⁻¹ ≤ C_v * (c_star * H ^ 4 * δ ^ 4) :=
              mul_le_mul_of_nonneg_left hcase.le hC_v.le
            have h2 : C_v * (c_star * H ^ 4 * δ ^ 4) = η ^ 2 / 2 := by
              dsimp [c_star, η]; field_simp [hC_v.ne']; ring
            linarith
          have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη_pos
          rw [← le_div_iff₀' hη2] at hmarkov'
          exact hmarkov'.trans (div_le_of_le_mul₀ hη2.le (by positivity) (by
            linarith [hmarkov', hv_hi, hcv]))
        have hgood_ge : (1 / 2 : ℝ) ≤ μ_ε.real bad_setᶜ := by
          have hsum : μ_ε.real bad_set + μ_ε.real bad_setᶜ = 1 := by
            rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
              (measure_ne_top _ _), measure_add_measure_compl hbad_meas, measure_univ,
              ENNReal.toReal_one]
          linarith
        have hFc_meas : Measurable (fun ε : Fin n → ℝ => (F_c (X, ε) - θ₁.sigmaSq) ^ 2) := by
          have hFc_eq : (fun ε : Fin n → ℝ => (F_c (X, ε) - θ₁.sigmaSq) ^ 2) =
              fun ε => (clipInterval c.vMin c.vMax (U_obs (X, ε)) - θ₁.sigmaSq) ^ 2 :=
            funext fun ε => by dsimp [F_c, U_obs]; rw [directPairClippedEst_def]
          rw [hFc_eq]
          exact (((continuous_clipInterval c.vMin c.vMax).measurable.comp hU_meas).sub_const
            θ₁.sigmaSq).pow_const 2
        have hFc_int : Integrable (fun ε : Fin n → ℝ => (F_c (X, ε) - θ₁.sigmaSq) ^ 2) μ_ε := by
          refine (integrable_const ((c.vMax - c.vMin) ^ 2)).mono' hFc_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun ε => ?_)
          dsimp [F_c]
          rw [directPairClippedEst_def, abs_of_nonneg (sq_nonneg _)]
          exact clip_sub_sq_le_diam (clipInterval_mem_Icc c.vMin_le_vMax _)
            ⟨hσ₁_mem.1.le, hσ₁_mem.2.le⟩
        have hgood_pt : ∀ ε : Fin n → ℝ, bad_setᶜ.indicator (fun _ => η ^ 2) ε ≤
            (F_c (X, ε) - θ₁.sigmaSq) ^ 2 := fun ε => by
          by_cases hε : ε ∈ bad_setᶜ
          · rw [Set.indicator_of_mem hε]
            change ¬ η ^ 2 ≤ (U_obs (X, ε) - m_X) ^ 2 at hε
            rw [not_le, ← sq_abs (U_obs (X, ε) - m_X)] at hε
            have habs : |U_obs (X, ε) - m_X| < η := by
              by_contra hnot
              rw [not_lt] at hnot
              linarith [pow_le_pow_left₀ hη_pos.le hnot 2]
            have hU_lo : θ₁.sigmaSq + η < U_obs (X, ε) := by
              have := (abs_lt.mp habs).1
              dsimp [η] at *; linarith
            have hU_hi : U_obs (X, ε) < θ₁.sigmaSq + (C_bias + c_bias / 2) * H ^ 2 * δ ^ 2 := by
              have := (abs_lt.mp habs).2
              dsimp [η] at *; linarith
            have hΔ_bd : (C_bias + c_bias / 2) * H ^ 2 * δ ^ 2 ≤ Δ := by
              calc (C_bias + c_bias / 2) * H ^ 2 * δ ^ 2
                  = (C_bias + c_bias / 2) * (H ^ 2 * δ ^ 2) := by ring
                _ ≤ (C_bias + c_bias / 2) * (Δ / (C_bias + c_bias / 2)) :=
                    mul_le_mul_of_nonneg_left hH2_le hcb_pos.le
                _ = Δ := mul_div_cancel₀ _ hcb_pos.ne'
            have hU_mem : U_obs (X, ε) ∈ Set.Icc c.vMin c.vMax :=
              ⟨by linarith [min_le_left (θ₁.sigmaSq - c.vMin) (c.vMax - θ₁.sigmaSq)],
               by linarith [min_le_right (θ₁.sigmaSq - c.vMin) (c.vMax - θ₁.sigmaSq)]⟩
            have hFc_eq : F_c (X, ε) = U_obs (X, ε) := by
              dsimp [F_c, U_obs]; rw [directPairClippedEst_def, clipInterval_eq_self hU_mem]
            rw [hFc_eq]
            exact pow_le_pow_left₀ hη_pos.le (by linarith) 2
          · rw [Set.indicator_of_notMem hε]; exact sq_nonneg _
        have hcond_ge : η ^ 2 * μ_ε.real bad_setᶜ ≤ condRisk X := by
          dsimp [condRisk]; rw [condExpGivenX_def]
          calc η ^ 2 * μ_ε.real bad_setᶜ
              = ∫ ε, bad_setᶜ.indicator (fun _ => η ^ 2) ε ∂μ_ε := by
                rw [integral_indicator hbad_meas.compl, setIntegral_const, smul_eq_mul,
                  mul_comm (μ_ε.real bad_setᶜ) (η ^ 2)]
            _ ≤ ∫ ε, (F_c (X, ε) - θ₁.sigmaSq) ^ 2 ∂μ_ε :=
                integral_mono ((integrable_const (η ^ 2)).indicator hbad_meas.compl) hFc_int
                  hgood_pt
        calc (c_bias ^ 2 / 8) * H ^ 4 * δ ^ 4
            = η ^ 2 * (1 / 2) := by dsimp [η]; ring
          _ ≤ η ^ 2 * μ_ε.real bad_setᶜ := mul_le_mul_of_nonneg_left hgood_ge (sq_nonneg η)
          _ ≤ condRisk X := hcond_ge
      have htheta1_lb : c_bias_uncond * H ^ 4 * δ ^ 4 ≤ riskFun θ₁ := by
        dsimp [riskFun]
        rw [integral_jointSampleLaw_eq θ₁ hF_int]
        let c_b : ℝ := (c_bias ^ 2 / 8) * H ^ 4 * δ ^ 4
        have hcb_nn : 0 ≤ c_b := by positivity
        have hint_ind : c_bias_uncond * H ^ 4 * δ ^ 4 ≤
            ∫ X, E.indicator (fun _ => c_b) X ∂(designPiMeasure θ₁.p n) := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul,
            mul_comm ((designPiMeasure θ₁.p n).real E) c_b]
          calc c_bias_uncond * H ^ 4 * δ ^ 4
              = c_b * c₂ := by dsimp [c_bias_uncond, c_b]; ring
            _ ≤ c_b * (designPiMeasure θ₁.p n).real E := mul_le_mul_of_nonneg_left hE_prob hcb_nn
        exact hint_ind.trans (integral_mono ((integrable_const c_b).indicator hE_meas)
          hcondRisk_int fun X => by
            by_cases hX : X ∈ E
            · rw [Set.indicator_of_mem hX]; exact hcond_E X hX
            · rw [Set.indicator_of_notMem hX]; exact hcond_nn X)
      have hsplit_bias : c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + H ^ 4 * δ ^ 4) ≤ riskFun θ₁ := by
        have h1 : c_lo * ((n : ℝ) * δ ^ c.d)⁻¹ ≤
            (c_bias_uncond * c_star⁻¹ / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
        have h2 : c_lo * (H ^ 4 * δ ^ 4) ≤ (c_bias_uncond / 2) * (H ^ 4 * δ ^ 4) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)
        have h3 : (c_bias_uncond * c_star⁻¹ / 2) * ((n : ℝ) * δ ^ c.d)⁻¹ ≤
            (c_bias_uncond / 2) * (H ^ 4 * δ ^ 4) := by
          calc (c_bias_uncond * c_star⁻¹ / 2) * ((n : ℝ) * δ ^ c.d)⁻¹
              = (c_bias_uncond / 2) * (c_star⁻¹ * ((n : ℝ) * δ ^ c.d)⁻¹) := by ring
            _ ≤ (c_bias_uncond / 2) * (H ^ 4 * δ ^ 4) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [inv_mul_le_iff₀ hc_star]; linarith
        calc c_lo * (((n : ℝ) * δ ^ c.d)⁻¹ + H ^ 4 * δ ^ 4)
            = c_lo * ((n : ℝ) * δ ^ c.d)⁻¹ + c_lo * (H ^ 4 * δ ^ 4) := by ring
          _ ≤ (c_bias_uncond / 2) * (H ^ 4 * δ ^ 4) + (c_bias_uncond / 2) * (H ^ 4 * δ ^ 4) :=
              add_le_add (h1.trans h3) h2
          _ = c_bias_uncond * H ^ 4 * δ ^ 4 := by ring
          _ ≤ riskFun θ₁ := htheta1_lb
      exact hsplit_bias.trans hsup_ge
  · refine csSup_le ⟨riskFun θ₁, θ₁, hθ₁_in, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hupper n hn_up δ hδ0 hδ_le1 θ hθ

end Papers.arxiv_2609_08783


