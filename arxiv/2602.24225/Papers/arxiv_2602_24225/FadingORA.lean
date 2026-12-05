module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.GaussianNormalApprox
public import Papers.arxiv_2602_24225.ORAOptimization
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Orthogonal Resource Allocation (ORA): Ensemble and Finite-Blocklength Bound

This module formalizes the Orthogonal Resource Allocation (ORA) random-coding ensemble and
block-concatenated quasi-static Rayleigh fading channel model (Section I) and the non-asymptotic
achievability lower bound (**Theorem 8**, Section IV) of Adeel Mahmood, *"Weighted Unequal
Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), proved under standard
Lean axioms. See `FadingORAAsymptotics` for the integer-grid simplex rounding map (**Remark 4**)
and first-order asymptotic optimality limit (**Theorem 9**).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Section I ORA Random-Coding Ensemble and Block-Concatenated Channel Model -/

section ORAEnsemble

/-- Uniform probability distribution on a single $m$-bit message block `Fin (2 ^ m)`. -/
def unifBitBlockMeasure (m : ℕ) : Measure (Fin (2 ^ m)) :=
  ((2 ^ m : ℝ≥0∞)⁻¹) • Measure.count

theorem unifBitBlockMeasure_def (m : ℕ) :
    unifBitBlockMeasure m = ((2 ^ m : ℝ≥0∞)⁻¹) • Measure.count := by rfl

instance isProbabilityMeasure_unifBitBlockMeasure (m : ℕ) :
    IsProbabilityMeasure (unifBitBlockMeasure m) where
  measure_univ := by
    rw [unifBitBlockMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel (pow_ne_zero m (by norm_num : (2 : ℝ≥0∞) ≠ 0))
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]

/-- Uniform product distribution on the $K$-block message tuple `Fin K → Fin (2 ^ m)`
(`main.tex:499–500`). -/
def oraMsgMeasure (K m : ℕ) : Measure (Fin K → Fin (2 ^ m)) :=
  Measure.pi fun _ : Fin K ↦ unifBitBlockMeasure m

theorem oraMsgMeasure_def (K m : ℕ) :
    oraMsgMeasure K m = Measure.pi fun _ : Fin K ↦ unifBitBlockMeasure m := by rfl

instance isProbabilityMeasure_oraMsgMeasure (K m : ℕ) :
    IsProbabilityMeasure (oraMsgMeasure K m) := by
  rw [oraMsgMeasure_def]; infer_instance

/-- Independent $\mathcal{CN}(0, \mathbf{I}_{n_i})$ random codebook ensemble across all $K$
orthogonal segments (`main.tex:566–567`). -/
def oraCodebookMeasure {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) :
    Measure (∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) :=
  Measure.pi fun i : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec i) 1

theorem oraCodebookMeasure_def {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) :
    oraCodebookMeasure nVec m =
      Measure.pi fun i : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec i) 1 :=
  by rfl

instance isProbabilityMeasure_oraCodebookMeasure {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) :
    IsProbabilityMeasure (oraCodebookMeasure nVec m) := by
  rw [oraCodebookMeasure_def]; infer_instance

/-- Independent unit-variance complex AWGN noise ensemble
$\mathbf{Z}_i \sim \mathcal{CN}(0, I_{n_i})$ across the $K$ orthogonal segments
(`main.tex:513, 578`). -/
def oraNoiseMeasure {K : ℕ} (nVec : Fin K → ℕ) : Measure (∀ i : Fin K, Fin (nVec i) → ℂ) :=
  Measure.pi fun i : Fin K ↦ awgnInputMeasure (nVec i) 1

theorem oraNoiseMeasure_def {K : ℕ} (nVec : Fin K → ℕ) :
    oraNoiseMeasure nVec = Measure.pi fun i : Fin K ↦ awgnInputMeasure (nVec i) 1 := by rfl

instance isProbabilityMeasure_oraNoiseMeasure {K : ℕ} (nVec : Fin K → ℕ) :
    IsProbabilityMeasure (oraNoiseMeasure nVec) := by
  rw [oraNoiseMeasure_def]; infer_instance

/-- Joint probability measure of `(B, C, H, Z)` for the ORA random-coding ensemble over a
quasi-static Rayleigh fading channel with $H \sim \mathcal{CN}(0, \sigma^2)$
(`main.tex:510–514, 564–581`). -/
def oraEnsembleMeasure {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) :
    Measure ((Fin K → Fin (2 ^ m)) × (∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
      (Fin 1 → ℂ) × (∀ i : Fin K, Fin (nVec i) → ℂ)) :=
  (oraMsgMeasure K m).prod
    ((oraCodebookMeasure nVec m).prod ((awgnInputMeasure 1 σSq).prod (oraNoiseMeasure nVec)))

theorem oraEnsembleMeasure_def {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) :
    oraEnsembleMeasure nVec m σSq =
      (oraMsgMeasure K m).prod ((oraCodebookMeasure nVec m).prod
        ((awgnInputMeasure 1 σSq).prod (oraNoiseMeasure nVec))) := by rfl

instance isProbabilityMeasure_oraEnsembleMeasure {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (oraEnsembleMeasure nVec m σSq) := by
  rw [oraEnsembleMeasure_def]; infer_instance

/-- Canonical index equivalence `(Σ i : Fin K, Fin (nVec i)) ≃ Fin n` when `∑ i, nVec i = n`. -/
def finSigmaEquivFin {K n : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n) :
    (Σ i : Fin K, Fin (nVec i)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr hsum)

theorem finSigmaEquivFin_def {K n : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n) :
    finSigmaEquivFin hsum = finSigmaFinEquiv.trans (finCongr hsum) := by rfl

/-- Concatenation of $K$ orthogonal segment vectors `(u_1, ..., u_K)` into a single length-$n$
vector in `Fin n → ℂ` when `∑ i, nVec i = n` (`main.tex:576, 578`). -/
def oraConcatBlocks {K n : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n)
    (u : ∀ i : Fin K, Fin (nVec i) → ℂ) : Fin n → ℂ :=
  fun t ↦
    let p := (finSigmaEquivFin hsum).symm t
    u p.1 p.2

theorem oraConcatBlocks_def {K n : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n)
    (u : ∀ i : Fin K, Fin (nVec i) → ℂ) :
    oraConcatBlocks hsum u = fun t ↦
      let p := (finSigmaEquivFin hsum).symm t
      u p.1 p.2 := by rfl

@[simp]
theorem oraConcatBlocks_apply {K n : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n)
    (u : ∀ i : Fin K, Fin (nVec i) → ℂ) (t : Fin n) :
    oraConcatBlocks hsum u t =
      u ((finSigmaEquivFin hsum).symm t).1 ((finSigmaEquivFin hsum).symm t).2 := by rfl

theorem oraConcatBlocks_finSigmaEquivFin {K n : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n) (u : ∀ i : Fin K, Fin (nVec i) → ℂ)
    (i : Fin K) (s : Fin (nVec i)) :
    oraConcatBlocks hsum u (finSigmaEquivFin hsum ⟨i, s⟩) = u i s := by
  rw [oraConcatBlocks_apply, Equiv.symm_apply_apply]

/-- Euclidean norm-square isometry of block concatenation (`main.tex:576`). -/
theorem sum_norm_sq_oraConcatBlocks {K n : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n) (u : ∀ i : Fin K, Fin (nVec i) → ℂ) :
    ∑ t : Fin n, ‖oraConcatBlocks hsum u t‖ ^ 2 =
      ∑ i : Fin K, ∑ s : Fin (nVec i), ‖u i s‖ ^ 2 := by
  rw [← (finSigmaEquivFin hsum).sum_comp]
  have hcomp : (fun x : Σ i : Fin K, Fin (nVec i) ↦
      ‖oraConcatBlocks hsum u (finSigmaEquivFin hsum x)‖ ^ 2) =
      fun x ↦ ‖u x.1 x.2‖ ^ 2 := by
    ext ⟨i, s⟩; rw [oraConcatBlocks_finSigmaEquivFin]
  rw [hcomp]
  exact Fintype.sum_sigma (f := fun p : Σ i : Fin K, Fin (nVec i) ↦ ‖u p.1 p.2‖ ^ 2)

private def unitComplexGaussian : Measure ℂ :=
  volume.withDensity fun w : ℂ ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)

private instance isProbabilityMeasure_unitComplexGaussian :
    IsProbabilityMeasure unitComplexGaussian where
  measure_univ := by
    let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)
    have h1 : awgnInputMeasure 1 1 =
        (volume : Measure (Fin 1 → ℂ)).withDensity fun z ↦ g (z 0) := by
      rw [awgnInputMeasure_def, properComplexGaussianMeasure_eq_withDensity 0
        (by simpa using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef)),
        properComplexGaussianPDF_eq_ofReal]
      congr 1; ext z
      rw [properComplexGaussianPDFReal_smul_one 0 z one_pos]
      simp [g]
    have hmp1 := measurePreserving_funUnique (volume : Measure ℂ) (Fin 1)
    rw [unitComplexGaussian, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← hmp1.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding g]
    have hprob1 : IsProbabilityMeasure (awgnInputMeasure 1 1) := inferInstance
    have hu := hprob1.measure_univ
    rwa [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu

private lemma awgnInputMeasure_one_eq_pi_unitComplexGaussian (k : ℕ) :
    awgnInputMeasure k 1 = Measure.pi fun _ : Fin k ↦ unitComplexGaussian := by
  let g : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (Real.exp (-‖w‖ ^ 2) / Real.pi)
  have hg_meas : Measurable g := by refine Measurable.ennreal_ofReal ?_; fun_prop
  symm
  dsimp only [unitComplexGaussian]
  rw [TauCeti.pi_withDensity (fun _ : Fin k ↦ (volume : Measure ℂ)) (fun _ ↦ hg_meas),
    awgnInputMeasure_def, properComplexGaussianMeasure_eq_withDensity 0
      (by simpa using (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℂ).PosDef)),
    properComplexGaussianPDF_eq_ofReal]
  change (volume : Measure (Fin k → ℂ)).withDensity (fun z ↦ ∏ s : Fin k, g (z s)) = _
  congr 1; ext z
  have hnn : ∀ s : Fin k, 0 ≤ Real.exp (-‖z s‖ ^ 2) / Real.pi := fun _ ↦ by positivity
  dsimp only [g]
  rw [← ENNReal.ofReal_prod_of_nonneg fun s _ ↦ hnn s,
    properComplexGaussianPDFReal_smul_one 0 z one_pos]
  congr 1
  simp only [Pi.zero_apply, sub_zero, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_pow, mul_one, div_one, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- Concatenating independent segment noise vectors $\mathbf{Z}_i \sim \mathcal{CN}(0, I_{n_i})$
produces the flat length-$n$ noise law $\mathbf{Z} \sim \mathcal{CN}(0, I_n)$
(`main.tex:513, 578`). -/
theorem map_oraConcatBlocks_oraNoiseMeasure {K n : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n) :
    (oraNoiseMeasure nVec).map (oraConcatBlocks hsum) = awgnInputMeasure n 1 := by
  let e1 := (MeasurableEquiv.piCurry (fun (i : Fin K) (_ : Fin (nVec i)) ↦ ℂ)).symm
  let e2 := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℂ) (finSigmaEquivFin hsum)
  have hcomp : oraConcatBlocks hsum = e2 ∘ e1 := by
    ext u t
    rw [oraConcatBlocks_apply, Function.comp_apply]
    have h2 : e2 (e1 u) t =
        (Equiv.piCongrLeft (fun _ : Fin n ↦ ℂ) (finSigmaEquivFin hsum)) (e1 u) t :=
      congrFun (congrFun (@MeasurableEquiv.coe_piCongrLeft _ _ (fun _ : Fin n ↦ ℂ) _
        (finSigmaEquivFin hsum)) (e1 u)) t
    have h1 : e1 u = Sigma.uncurry u :=
      congrFun (MeasurableEquiv.coe_piCurry_symm _) u
    rw [h2, h1, Equiv.piCongrLeft_apply]
    simp [Sigma.uncurry]
  rw [oraNoiseMeasure_def]
  simp_rw [awgnInputMeasure_one_eq_pi_unitComplexGaussian]
  rw [hcomp, ← Measure.map_map e2.measurable e1.measurable,
    (TauCeti.measurePreserving_piCurry
      (fun (i : Fin K) (_ : Fin (nVec i)) ↦ unitComplexGaussian)).symm.map_eq]
  exact Measure.pi_map_piCongrLeft (finSigmaEquivFin hsum) (fun _ : Fin n ↦ unitComplexGaussian)

/-- Block-concatenated transmitted ORA signal $\mathbf{X} = \sqrt{P}(\mathbf{X}_1, \dots,
\mathbf{X}_K) \in \mathbb{C}^n$ (`main.tex:576`). -/
def oraConcatSignal (P : ℝ) {K n m : ℕ} {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m)) : Fin n → ℂ :=
  fun t ↦ (Real.sqrt P : ℂ) * oraConcatBlocks hsum (fun i ↦ C i (B i)) t

theorem oraConcatSignal_def (P : ℝ) {K n m : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m)) :
    oraConcatSignal P hsum C B =
      fun t ↦ (Real.sqrt P : ℂ) * oraConcatBlocks hsum (fun i ↦ C i (B i)) t := by rfl

@[simp]
theorem oraConcatSignal_apply (P : ℝ) {K n m : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m)) (t : Fin n) :
    oraConcatSignal P hsum C B t =
      (Real.sqrt P : ℂ) * oraConcatBlocks hsum (fun i ↦ C i (B i)) t := by rfl

/-- Total squared Euclidean norm of `oraConcatSignal` decomposes across the $K$ segments. -/
theorem sum_norm_sq_oraConcatSignal {P : ℝ} (hP : 0 ≤ P) {K n m : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m)) :
    ∑ t : Fin n, ‖oraConcatSignal P hsum C B t‖ ^ 2 =
      P * ∑ i : Fin K, ∑ s : Fin (nVec i), ‖C i (B i) s‖ ^ 2 := by
  have hterm : ∀ t : Fin n,
      ‖oraConcatSignal P hsum C B t‖ ^ 2 =
        P * ‖oraConcatBlocks hsum (fun i ↦ C i (B i)) t‖ ^ 2 := fun t ↦ by
    rw [oraConcatSignal_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg P), mul_pow, Real.sq_sqrt hP]
  simp_rw [hterm, ← Finset.mul_sum, sum_norm_sq_oraConcatBlocks]

private lemma measurable_selectCodeword {M k : ℕ} :
    Measurable fun bc : Fin M × (Fin M → Fin k → ℂ) ↦ bc.2 bc.1 := by
  refine measurable_from_prod_countable_right fun b ↦ ?_
  simpa using measurable_pi_apply b

/-- Under the ORA ensemble, each transmitted segment codeword $\mathbf{X}_i = \mathcal{C}_i(B_i^m)$
has law $\mathcal{CN}(0, \mathbf{I}_{n_i})$ (`main.tex:568`). -/
theorem hasLaw_oraSegmentCodeword {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) (i : Fin K) :
    HasLaw
      (fun ω : (Fin K → Fin (2 ^ m)) × (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
          (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ) ↦
        ω.2.1 i (ω.1 i))
      (awgnInputMeasure (nVec i) 1)
      (oraEnsembleMeasure nVec m σSq) := by
  let μC := Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec i) 1
  have : IsProbabilityMeasure μC := inferInstance
  let proj : ((Fin K → Fin (2 ^ m)) × (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
      (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ)) →
      Fin (2 ^ m) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) :=
    fun ω ↦ (ω.1 i, ω.2.1 i)
  have hmp_msg : MeasurePreserving (Function.eval i) (oraMsgMeasure K m) (unifBitBlockMeasure m) :=
    measurePreserving_eval (fun _ : Fin K ↦ unifBitBlockMeasure m) i
  have hmp_code : MeasurePreserving
      (fun c : (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
          (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ) ↦ c.1 i)
      ((oraCodebookMeasure nVec m).prod ((awgnInputMeasure 1 σSq).prod (oraNoiseMeasure nVec)))
      μC :=
    (measurePreserving_eval
      (fun j : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec j) 1) i).comp
      (measurePreserving_fst (μ := oraCodebookMeasure nVec m)
        (ν := (awgnInputMeasure 1 σSq).prod (oraNoiseMeasure nVec)))
  have hmp_proj : MeasurePreserving proj (oraEnsembleMeasure nVec m σSq)
      ((unifBitBlockMeasure m).prod μC) :=
    hmp_msg.prod hmp_code
  have hsel_meas : Measurable fun bc : Fin (2 ^ m) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ↦
      bc.2 bc.1 := measurable_selectCodeword
  refine ⟨(hsel_meas.comp hmp_proj.measurable).aemeasurable, ?_⟩
  have hcomp : (fun ω : (Fin K → Fin (2 ^ m)) × (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
        (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ) ↦ ω.2.1 i (ω.1 i)) =
      (fun bc : Fin (2 ^ m) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ↦ bc.2 bc.1) ∘ proj := rfl
  rw [hcomp, ← Measure.map_map hsel_meas hmp_proj.measurable, hmp_proj.map_eq]
  ext S hS
  rw [Measure.map_apply hsel_meas hS, Measure.prod_apply (hS.preimage hsel_meas),
    unifBitBlockMeasure_def, lintegral_smul_measure, lintegral_count]
  have hslice : ∀ b : Fin (2 ^ m),
      μC (Prod.mk b ⁻¹' ((fun bc : Fin (2 ^ m) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ↦
        bc.2 bc.1) ⁻¹' S)) = awgnInputMeasure (nVec i) 1 S := fun b ↦ by
    have hpre : Prod.mk b ⁻¹' ((fun bc : Fin (2 ^ m) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ↦
        bc.2 bc.1) ⁻¹' S) = Function.eval b ⁻¹' S := rfl
    rw [hpre, (measurePreserving_eval
      (fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec i) 1) b).measure_preimage hS.nullMeasurableSet]
  simp_rw [hslice]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
    one_mul]

/-- Per-segment expected energy identity $\mathbb{E}[\|\mathbf{X}_i\|^2] = n_i$
(`main.tex:568`). -/
theorem integral_sum_norm_sq_oraSegmentCodeword {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ)
    (i : Fin K) :
    (∫ ω, ∑ s : Fin (nVec i), ‖ω.2.1 i (ω.1 i) s‖ ^ 2 ∂oraEnsembleMeasure nVec m σSq) =
      (nVec i : ℝ) := by
  have hlaw := hasLaw_oraSegmentCodeword nVec m σSq i
  have hpsd : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (nVec i)) (Fin (nVec i)) ℂ)).PosSemidef := by
    simpa using (Matrix.PosSemidef.one : (1 : Matrix (Fin (nVec i)) (Fin (nVec i)) ℂ).PosSemidef)
  have hint_coord : ∀ s : Fin (nVec i),
      Integrable (fun x : Fin (nVec i) → ℂ ↦ ‖x s‖ ^ 2) (awgnInputMeasure (nVec i) 1) := fun s ↦ by
    rw [awgnInputMeasure_def]
    simpa only [Pi.zero_apply, sub_zero] using
      integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
        (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (nVec i)) (Fin (nVec i)) ℂ)) s
  have hint_pull : ∀ s : Fin (nVec i),
      Integrable (fun ω ↦ ‖ω.2.1 i (ω.1 i) s‖ ^ 2) (oraEnsembleMeasure nVec m σSq) := fun s ↦ by
    have hm : AEStronglyMeasurable (fun x : Fin (nVec i) → ℂ ↦ ‖x s‖ ^ 2)
        ((oraEnsembleMeasure nVec m σSq).map (fun ω ↦ ω.2.1 i (ω.1 i))) :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    exact (integrable_map_measure hm hlaw.aemeasurable).mp (hlaw.map_eq ▸ hint_coord s)
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint_pull s]
  have hval : ∀ s : Fin (nVec i),
      (∫ ω, ‖ω.2.1 i (ω.1 i) s‖ ^ 2 ∂oraEnsembleMeasure nVec m σSq) = 1 := fun s ↦ by
    have hmap := integral_map hlaw.aemeasurable
      (by fun_prop : Measurable fun x : Fin (nVec i) → ℂ ↦ ‖x s‖ ^ 2).aestronglyMeasurable
    rw [← hmap, hlaw.map_eq, awgnInputMeasure_def]
    have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hpsd s
    simpa only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.ofReal_one, Complex.one_re] using h
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **ORA Expected Block Energy Identity** (`main.tex:515, 568, 576`): when `0 ≤ P` and
`∑ i, nVec i = n`, the concatenated ORA signal satisfies $\mathbb{E}[\|\mathbf{X}\|^2] = n P$. -/
theorem integral_sum_norm_sq_oraConcatSignal_eq {P : ℝ} (hP : 0 ≤ P) {K n m : ℕ}
    {nVec : Fin K → ℕ} (hsum : ∑ i : Fin K, nVec i = n) (σSq : ℝ) :
    (∫ ω, ∑ t : Fin n, ‖oraConcatSignal P hsum ω.2.1 ω.1 t‖ ^ 2
      ∂oraEnsembleMeasure nVec m σSq) = (n : ℝ) * P := by
  simp_rw [sum_norm_sq_oraConcatSignal hP hsum]
  rw [integral_const_mul]
  have hint_seg : ∀ i : Fin K,
      Integrable (fun ω : (Fin K → Fin (2 ^ m)) ×
          (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
          (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ) ↦
        ∑ s : Fin (nVec i), ‖ω.2.1 i (ω.1 i) s‖ ^ 2)
        (oraEnsembleMeasure nVec m σSq) := fun i ↦ by
    have hlaw := hasLaw_oraSegmentCodeword nVec m σSq i
    refine integrable_finsetSum Finset.univ fun s _ ↦ ?_
    have hint_c : Integrable (fun x : Fin (nVec i) → ℂ ↦ ‖x s‖ ^ 2)
        (awgnInputMeasure (nVec i) 1) := by
      rw [awgnInputMeasure_def]
      simpa only [Pi.zero_apply, sub_zero] using
        integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0
          (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (nVec i)) (Fin (nVec i)) ℂ)) s
    have hm : AEStronglyMeasurable (fun x : Fin (nVec i) → ℂ ↦ ‖x s‖ ^ 2)
        ((oraEnsembleMeasure nVec m σSq).map (fun ω ↦ ω.2.1 i (ω.1 i))) :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    exact (integrable_map_measure hm hlaw.aemeasurable).mp (hlaw.map_eq ▸ hint_c)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_seg i]
  simp_rw [integral_sum_norm_sq_oraSegmentCodeword]
  rw [← Nat.cast_sum, hsum, mul_comm]

/-- Received channel output on segment $i$:
$\mathbf{Y}_i = H \sqrt{P}\, \mathcal{C}_i(B_i^m) + \mathbf{Z}_i$ (`main.tex:511, 578`). -/
def oraSegmentOutput (P : ℝ) {K m : ℕ} {nVec : Fin K → ℕ} (H : Fin 1 → ℂ)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m))
    (Z : ∀ i : Fin K, Fin (nVec i) → ℂ) (i : Fin K) : Fin (nVec i) → ℂ :=
  fun s ↦ H 0 * (Real.sqrt P : ℂ) * C i (B i) s + Z i s

theorem oraSegmentOutput_def (P : ℝ) {K m : ℕ} {nVec : Fin K → ℕ} (H : Fin 1 → ℂ)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m))
    (Z : ∀ i : Fin K, Fin (nVec i) → ℂ) (i : Fin K) :
    oraSegmentOutput P H C B Z i =
      fun s ↦ H 0 * (Real.sqrt P : ℂ) * C i (B i) s + Z i s := by rfl

@[simp]
theorem oraSegmentOutput_apply (P : ℝ) {K m : ℕ} {nVec : Fin K → ℕ} (H : Fin 1 → ℂ)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m))
    (Z : ∀ i : Fin K, Fin (nVec i) → ℂ) (i : Fin K) (s : Fin (nVec i)) :
    oraSegmentOutput P H C B Z i s = H 0 * (Real.sqrt P : ℂ) * C i (B i) s + Z i s := by rfl

/-- Concatenating the segment channel outputs matches the flat fading channel equation
$\mathbf{Y} = H \mathbf{X} + \mathbf{Z}$ (`main.tex:511, 578`). -/
theorem oraConcatBlocks_oraSegmentOutput (P : ℝ) {K n m : ℕ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n) (H : Fin 1 → ℂ)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (B : Fin K → Fin (2 ^ m))
    (Z : ∀ i : Fin K, Fin (nVec i) → ℂ) :
    oraConcatBlocks hsum (oraSegmentOutput P H C B Z) =
      fun t ↦ H 0 * oraConcatSignal P hsum C B t + oraConcatBlocks hsum Z t := by
  ext t
  simp only [oraConcatBlocks_apply, oraSegmentOutput_apply, oraConcatSignal_apply, mul_assoc]

/-- A measurable per-segment Euclidean minimum-distance / maximum-likelihood decoder family
$(g_1, \dots, g_K)$ for the ORA scheme (`main.tex:571, 580`). -/
def IsORAMLDecoderFamily {K m : ℕ} (P : ℝ) (nVec : Fin K → ℕ)
    (dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)) : Prop :=
  ∀ i : Fin K,
    (Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
        (Fin (nVec i) → ℂ) ↦ dec i hcy.1 hcy.2.1 hcy.2.2) ∧
      ∀ (H : Fin 1 → ℂ) (Ci : Fin (2 ^ m) → Fin (nVec i) → ℂ)
        (yi : Fin (nVec i) → ℂ) (b : Fin (2 ^ m)),
        ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci (dec i H Ci yi) s‖ ^ 2 ≤
          ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci b s‖ ^ 2

@[simp, grind =]
theorem isORAMLDecoderFamily_iff {K m : ℕ} (P : ℝ) (nVec : Fin K → ℕ)
    (dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)) :
    IsORAMLDecoderFamily P nVec dec ↔
      ∀ i : Fin K,
        (Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
            (Fin (nVec i) → ℂ) ↦ dec i hcy.1 hcy.2.1 hcy.2.2) ∧
          ∀ (H : Fin 1 → ℂ) (Ci : Fin (2 ^ m) → Fin (nVec i) → ℂ)
            (yi : Fin (nVec i) → ℂ) (b : Fin (2 ^ m)),
            ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci (dec i H Ci yi) s‖ ^ 2 ≤
              ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci b s‖ ^ 2 := by rfl

/-- For every fixed fading realization $H$, an `IsORAMLDecoderFamily` induces a channel ML decoder
for `CN(H 0 * √P • x, I_{n_i})` on each segment $i$ (`main.tex:571`). -/
theorem IsORAMLDecoderFamily.isChannelMLDecoder {K m : ℕ} {P : ℝ} {nVec : Fin K → ℕ}
    {dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)}
    (hdec : IsORAMLDecoderFamily P nVec dec) (i : Fin K) (H : Fin 1 → ℂ) :
    IsChannelMLDecoder
      (fun x y : Fin (nVec i) → ℂ ↦
        properComplexGaussianPDFReal ((H 0 * (Real.sqrt P : ℂ)) • x)
          (((1 : ℝ) : ℂ) • (1 : Matrix (Fin (nVec i)) (Fin (nVec i)) ℂ)) y)
      (dec i H) := by
  rw [isChannelMLDecoder_properComplexGaussian_iff_isMinDistDecoder
    (H 0 * (Real.sqrt P : ℂ)) one_pos, isMinDistDecoder_iff]
  refine ⟨?_, fun Ci yi b ↦ by simpa only [mul_assoc] using (hdec i).2 H Ci yi b⟩
  change Measurable ((fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
    (Fin (nVec i) → ℂ) ↦ dec i hcy.1 hcy.2.1 hcy.2.2) ∘ Prod.mk H)
  exact (hdec i).1.comp measurable_prodMk_left

/-- Joint segment-wise decoding `g(Y) = (g_1(Y_1), ..., g_K(Y_K))` minimizes the full length-$n$
Euclidean distance $\|\mathbf{Y} - H\sqrt{P}(\mathbf{X}_1, \dots, \mathbf{X}_K)\|^2$
(`main.tex:578–581`). -/
theorem IsORAMLDecoderFamily.sum_norm_sq_concat_le {K n m : ℕ} {P : ℝ} {nVec : Fin K → ℕ}
    (hsum : ∑ i : Fin K, nVec i = n)
    {dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)}
    (hdec : IsORAMLDecoderFamily P nVec dec) (H : Fin 1 → ℂ)
    (C : ∀ i : Fin K, Fin (2 ^ m) → Fin (nVec i) → ℂ) (y : ∀ i : Fin K, Fin (nVec i) → ℂ)
    (B : Fin K → Fin (2 ^ m)) :
    let Bhat : Fin K → Fin (2 ^ m) := fun i ↦ dec i H (C i) (y i)
    ∑ t : Fin n, ‖oraConcatBlocks hsum y t - H 0 * oraConcatSignal P hsum C Bhat t‖ ^ 2 ≤
      ∑ t : Fin n, ‖oraConcatBlocks hsum y t - H 0 * oraConcatSignal P hsum C B t‖ ^ 2 := by
  intro Bhat
  have hrew : ∀ B' : Fin K → Fin (2 ^ m),
      ∑ t : Fin n, ‖oraConcatBlocks hsum y t - H 0 * oraConcatSignal P hsum C B' t‖ ^ 2 =
        ∑ i : Fin K, ∑ s : Fin (nVec i), ‖y i s - H 0 * (Real.sqrt P : ℂ) * C i (B' i) s‖ ^ 2 :=
    fun B' ↦ by
      have hcongr : (fun t : Fin n ↦
          ‖oraConcatBlocks hsum y t - H 0 * oraConcatSignal P hsum C B' t‖ ^ 2) =
          fun t ↦ ‖oraConcatBlocks hsum
            (fun i s ↦ y i s - H 0 * (Real.sqrt P : ℂ) * C i (B' i) s) t‖ ^ 2 := by
        ext t; simp [oraConcatBlocks_apply, oraConcatSignal_apply, mul_assoc]
      rw [hcongr, sum_norm_sq_oraConcatBlocks]
  rw [hrew Bhat, hrew B]
  exact Finset.sum_le_sum fun i _ ↦ (hdec i).2 H (C i) (y i) (B i)

private def minArgList {M : ℕ} (cost : Fin M → ℝ) : List (Fin M) → Fin M → Fin M
  | [], acc => acc
  | b :: bs, acc => minArgList cost bs (if cost b < cost acc then b else acc)

private lemma minArgList_le_acc {M : ℕ} (cost : Fin M → ℝ) :
    ∀ (l : List (Fin M)) (acc : Fin M), cost (minArgList cost l acc) ≤ cost acc
  | [], acc => le_rfl
  | b :: bs, acc => by
    dsimp [minArgList]
    split_ifs with h
    · exact (minArgList_le_acc cost bs b).trans h.le
    · exact minArgList_le_acc cost bs acc

private lemma minArgList_le_of_mem {M : ℕ} (cost : Fin M → ℝ) :
    ∀ (l : List (Fin M)) (acc x : Fin M), x ∈ l → cost (minArgList cost l acc) ≤ cost x
  | [], _, _, hx => nomatch hx
  | b :: bs, acc, x, hx => by
    dsimp [minArgList]
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine (minArgList_le_acc cost bs _).trans ?_
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp h
    · exact minArgList_le_of_mem cost bs _ x hmem

private lemma measurable_minArgList {α : Type*} [MeasurableSpace α] {M : ℕ}
    {cost : α → Fin M → ℝ} (hcost : ∀ b : Fin M, Measurable fun a ↦ cost a b) :
    ∀ (l : List (Fin M)) {acc : α → Fin M}, Measurable acc →
      Measurable fun a ↦ minArgList (cost a) l (acc a)
  | [], _, hacc => hacc
  | b :: bs, acc, hacc => by
    dsimp only [minArgList]
    refine measurable_minArgList hcost bs ?_
    have hset : MeasurableSet {a : α | cost a b < cost a (acc a)} := by
      have heq : {a : α | cost a b < cost a (acc a)} =
          ⋃ c : Fin M, (acc ⁻¹' {c}) ∩ {a : α | cost a b < cost a c} := by
        ext a; simp
      rw [heq]
      exact MeasurableSet.iUnion fun c ↦
        (hacc (measurableSet_singleton c)).inter (measurableSet_lt (hcost b) (hcost c))
    exact Measurable.ite hset measurable_const hacc

/-- Canonical measurable minimum-distance ORA decoder breaking ties toward smaller message
indices in `Fin (2 ^ m)` (`main.tex:571, 580`). -/
def canonicalORAMLDecoder (P : ℝ) {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) (i : Fin K)
    (H : Fin 1 → ℂ) (Ci : Fin (2 ^ m) → Fin (nVec i) → ℂ) (yi : Fin (nVec i) → ℂ) :
    Fin (2 ^ m) :=
  minArgList
    (fun b : Fin (2 ^ m) ↦ ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci b s‖ ^ 2)
    (List.finRange (2 ^ m)) ⟨0, Nat.pos_of_ne_zero (pow_ne_zero m (by norm_num))⟩

theorem isORAMLDecoderFamily_canonicalORAMLDecoder (P : ℝ) {K : ℕ} (nVec : Fin K → ℕ) (m : ℕ) :
    IsORAMLDecoderFamily P nVec (canonicalORAMLDecoder P nVec m) := by
  rw [isORAMLDecoderFamily_iff]
  intro i
  refine ⟨?_, fun H Ci yi b ↦ ?_⟩
  · dsimp only [canonicalORAMLDecoder]
    refine measurable_minArgList (fun b ↦ ?_) (List.finRange (2 ^ m)) measurable_const
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hH : Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
        (Fin (nVec i) → ℂ) ↦ hcy.1 0 := (measurable_pi_apply 0).comp measurable_fst
    have hC : Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
        (Fin (nVec i) → ℂ) ↦ hcy.2.1 b s :=
      (measurable_pi_apply s).comp
        ((measurable_pi_apply b).comp (measurable_fst.comp measurable_snd))
    have hy : Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
        (Fin (nVec i) → ℂ) ↦ hcy.2.2 s :=
      (measurable_pi_apply s).comp (measurable_snd.comp measurable_snd)
    exact ((hy.sub ((hH.mul measurable_const).mul hC)).norm).pow_const 2
  · dsimp only [canonicalORAMLDecoder]
    exact minArgList_le_of_mem
      (fun b' : Fin (2 ^ m) ↦ ∑ s : Fin (nVec i), ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci b' s‖ ^ 2)
      (List.finRange (2 ^ m)) _ b (List.mem_finRange b)

/-- Operational weighted marginal decoding-success objective
$\sum_{i=1}^K \mathbb{P}(B_i^m = \widehat{B}_i^m) d_i$ under the ORA scheme
(`\label{operational_obj}`, `main.tex:505, 571, 580`). -/
def oraOperationalObj {K : ℕ} (P : ℝ) (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) (d : Fin K → ℝ)
    (dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)) : ℝ :=
  ∑ i : Fin K,
    (oraEnsembleMeasure nVec m σSq).real
      {ω | ω.1 i = dec i ω.2.2.1 (ω.2.1 i)
        (oraSegmentOutput P ω.2.2.1 ω.2.1 ω.1 ω.2.2.2 i)} * d i

theorem oraOperationalObj_def {K : ℕ} (P : ℝ) (nVec : Fin K → ℕ) (m : ℕ) (σSq : ℝ) (d : Fin K → ℝ)
    (dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)) :
    oraOperationalObj P nVec m σSq d dec =
      ∑ i : Fin K,
        (oraEnsembleMeasure nVec m σSq).real
          {ω | ω.1 i = dec i ω.2.2.1 (ω.2.1 i)
            (oraSegmentOutput P ω.2.2.1 ω.2.1 ω.1 ω.2.2.2 i)} * d i := by rfl

end ORAEnsemble

/-! ### 2. Theorem 8: Finite-Blocklength ORA Lower Bound -/

section Theorem8

/-- Finite-blocklength ORA lower-bound objective $T_n(\vec{w})$ (`\label{pqpq}`, `main.tex:1291`):
$\sum_{i=1}^K \mathbb{E}_{\gamma \sim \mathrm{Exp}(1/\sigma^2)}[1 -
\mathcal{E}(w_i n, R / w_i, \gamma P)]\, d_i$. -/
def oraFiniteObj {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d w : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K,
    (∫ γ, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (γ * P)) ∂expMeasure (1 / σSq)) * d i

theorem oraFiniteObj_def {K : ℕ} (n : ℕ) (R P σSq : ℝ) (d w : Fin K → ℝ) :
    oraFiniteObj n R P σSq d w =
      ∑ i : Fin K,
        (∫ γ, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (γ * P)) ∂expMeasure (1 / σSq)) *
          d i := by rfl

private lemma measurable_gallagerExp_max_zero (R : ℝ) :
    Measurable fun ρ : ℝ ↦ gallagerExp R (max 0 ρ) := by
  refine Monotone.measurable fun ρ₁ ρ₂ h12 ↦ ?_
  have h1 : 0 ≤ max 0 ρ₁ := le_max_left _ _
  have h2 : 0 ≤ max 0 ρ₂ := le_max_left _ _
  have hm : max 0 ρ₁ ≤ max 0 ρ₂ := max_le_max_left 0 h12
  rw [gallagerExp_def]
  refine csSup_le ⟨gallagerObj R (max 0 ρ₁) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_trans ?_ (gallagerObj_le_gallagerExp h2 hlam)
  rw [gallagerObj_def, gallagerObj_def]
  have hpos : 0 < 1 + max 0 ρ₁ / (1 + lam) := by
    have : 0 ≤ max 0 ρ₁ / (1 + lam) := div_nonneg h1 (by linarith [hlam.1])
    linarith
  have hle : 1 + max 0 ρ₁ / (1 + lam) ≤ 1 + max 0 ρ₂ / (1 + lam) := by
    have : max 0 ρ₁ / (1 + lam) ≤ max 0 ρ₂ / (1 + lam) :=
      div_le_div_of_nonneg_right hm (by linarith [hlam.1])
    linarith
  have hlog := Real.log_le_log hpos hle
  nlinarith [hlam.1]

private lemma measurable_blockErrorBound_right (n R : ℝ) :
    Measurable fun ρ : ℝ ↦ blockErrorBound n R ρ := by
  have hexp : Measurable fun ρ : ℝ ↦ expErrorBound n R ρ := by
    by_cases hn : n ≤ 0
    · have heq : (fun ρ : ℝ ↦ expErrorBound n R ρ) = fun _ ↦ (1 : ℝ) := by
        ext ρ; rw [expErrorBound_def]
        split_ifs with h
        · rfl
        · exact absurd (Or.inl hn) h
      rw [heq]; exact measurable_const
    · push Not at hn
      have heq : (fun ρ : ℝ ↦ expErrorBound n R ρ) =
          fun ρ ↦ if ρ ≤ 0 then 1 else Real.exp (-n * gallagerExp R (max 0 ρ)) := by
        ext ρ
        by_cases hρ : ρ ≤ 0
        · rw [expErrorBound_def]
          split_ifs with h1
          · rfl
          · exact absurd (Or.inr hρ) h1
        · push Not at hρ
          rw [expErrorBound_of_pos hn hρ]
          split_ifs
          · linarith
          · rw [max_eq_right hρ.le]
      rw [heq]
      exact Measurable.ite measurableSet_Iic measurable_const
        ((measurable_const.mul (measurable_gallagerExp_max_zero R)).exp)
  have hnor : Measurable fun ρ : ℝ ↦ normalErrorBound n R ρ := by
    by_cases hn : n ≤ 0
    · have heq : (fun ρ : ℝ ↦ normalErrorBound n R ρ) = fun _ ↦ (1 : ℝ) := by
        ext ρ; rw [normalErrorBound_def]
        split_ifs with h
        · rfl
        · exact absurd (Or.inl hn) h
      rw [heq]; exact measurable_const
    · push Not at hn
      have heq : (fun ρ : ℝ ↦ normalErrorBound n R ρ) =
          fun ρ ↦ if ρ ≤ 0 then 1 else
            min 1 (stdNormalCDF ((Real.sqrt n * (R - awgnCapacity ρ) +
              Real.logb 2 n / (2 * Real.sqrt n)) / Real.sqrt (awgnTotalVar ρ)) +
                2 / Real.sqrt n) := by
        ext ρ
        by_cases hρ : ρ ≤ 0
        · rw [normalErrorBound_def]
          split_ifs with h1
          · rfl
          · exact absurd (Or.inr hρ) h1
        · push Not at hρ
          rw [normalErrorBound_of_pos hn hρ]
          split_ifs
          · linarith
          · rfl
      rw [heq]
      refine Measurable.ite measurableSet_Iic measurable_const
        (measurable_const.min (Measurable.add ?_ measurable_const))
      refine continuous_stdNormalCDF.measurable.comp (Measurable.div ?_ ?_)
      · refine (measurable_const.mul (measurable_const.sub ?_)).add measurable_const
        have hcap : awgnCapacity = fun ρ : ℝ ↦ Real.log (1 + ρ) / Real.log 2 := by
          ext ρ; rw [awgnCapacity_def, Real.logb]
        rw [hcap]; fun_prop
      · have hv : awgnTotalVar =
            fun ρ : ℝ ↦ (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ)) :=
          funext awgnTotalVar_def
        rw [hv]; fun_prop
  have hb : (fun ρ : ℝ ↦ blockErrorBound n R ρ) =
      fun ρ ↦ min (normalErrorBound n R ρ) (expErrorBound n R ρ) :=
    funext (blockErrorBound_def n R)
  rw [hb]
  exact hnor.min hexp

private lemma map_norm_sq_awgnInputMeasure_one {σSq : ℝ} (hσ : 0 < σSq) :
    (awgnInputMeasure 1 σSq).map (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) = expMeasure (1 / σSq) := by
  have hpsd : ((σSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    have heq : (σSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        σSq • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by ext i j; simp [Complex.real_smul]
    rw [heq]
    exact (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef).smul hσ.le
  have hm := map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 1 → ℂ) hpsd 0
  simp only [Pi.zero_apply, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, Complex.ofReal_re] at hm
  rw [awgnInputMeasure_def, hm, expMeasure_map_const_mul hσ]

private lemma map_smul_awgnInputMeasure_one (k : ℕ) (a : ℂ) :
    (awgnInputMeasure k 1).map (fun x : Fin k → ℂ ↦ a • x) = awgnInputMeasure k (‖a‖ ^ 2) := by
  let L : Matrix (Fin k) (Fin k) ℂ := a • (1 : Matrix (Fin k) (Fin k) ℂ)
  have hfun : (fun x : Fin k → ℂ ↦ a • x) = fun x : Fin k → ℂ ↦ L *ᵥ x + 0 := by
    ext x s; simp [L, Matrix.smul_mulVec]
  have h1 : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) = 1 := by simp
  rw [hfun, awgnInputMeasure_def, awgnInputMeasure_def, h1,
    map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0]
  have hcov : L * 1 * Lᴴ = ((‖a‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    simp only [L, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mulVec_zero, add_zero, hcov]

private lemma map_add_codeword_eq_jointCodeOutMeasure {M k : ℕ}
    (Pbar : Measure (Fin k → ℂ)) (b : Fin M) :
    ((Measure.pi fun _ : Fin M ↦ Pbar).prod (awgnInputMeasure k 1)).map
        (fun cz : (Fin M → Fin k → ℂ) × (Fin k → ℂ) ↦ (cz.1, cz.1 b + cz.2)) =
      jointCodeOutMeasure M Pbar volume (awgnChannelDensity k) b := by
  let addB : (Fin M → Fin k → ℂ) × (Fin k → ℂ) → (Fin M → Fin k → ℂ) × (Fin k → ℂ) :=
    fun cz ↦ (cz.1, cz.1 b + cz.2)
  have hadd_meas : Measurable addB :=
    measurable_fst.prodMk (((measurable_pi_apply b).comp measurable_fst).add measurable_snd)
  have h1 : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) = 1 := by simp
  ext S hS
  rw [Measure.map_apply hadd_meas hS, Measure.prod_apply (hS.preimage hadd_meas),
    jointCodeOutMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hw_meas : Measurable fun cy : (Fin M → Fin k → ℂ) × (Fin k → ℂ) ↦
      awgnChannelDensity k (cy.1 b) cy.2 := by
    change Measurable (Function.uncurry (awgnChannelDensity k) ∘
      fun cy : (Fin M → Fin k → ℂ) × (Fin k → ℂ) ↦ (cy.1 b, cy.2))
    exact (isChannelDensity_awgnChannelDensity k).1.comp
      (((measurable_pi_apply b).comp measurable_fst).prodMk measurable_snd)
  rw [lintegral_prod _ (hw_meas.ennreal_ofReal.indicator hS).aemeasurable]
  refine lintegral_congr fun C ↦ ?_
  have hpre_eq : Prod.mk C ⁻¹' (addB ⁻¹' S) = (C b + ·) ⁻¹' (Prod.mk C ⁻¹' S) := rfl
  rw [hpre_eq, awgnInputMeasure_def, h1,
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    properComplexGaussianPDF_eq_ofReal,
    withDensity_apply _ ((hS.preimage measurable_prodMk_left).preimage (measurable_const_add _)),
    ← lintegral_indicator ((hS.preimage measurable_prodMk_left).preimage (measurable_const_add _))]
  let g : (Fin k → ℂ) → ℝ≥0∞ :=
    (Prod.mk C ⁻¹' S).indicator fun y ↦ ENNReal.ofReal (awgnChannelDensity k (C b) y)
  have hpt : ∀ z : Fin k → ℂ,
      ((C b + ·) ⁻¹' (Prod.mk C ⁻¹' S)).indicator
        (fun z ↦ ENNReal.ofReal (properComplexGaussianPDFReal 0 (1 : Matrix (Fin k) (Fin k) ℂ) z))
          z = g (C b + z) := fun z ↦ by
    have hpdf : properComplexGaussianPDFReal 0 (1 : Matrix (Fin k) (Fin k) ℂ) z =
        awgnChannelDensity k (C b) (C b + z) := by
      rw [awgnChannelDensity_def, properComplexGaussianPDFReal_one (C b) (C b + z),
        properComplexGaussianPDFReal_one 0 z]
      simp
    dsimp only [g]
    by_cases hz : (C, C b + z) ∈ S
    · have hz1 : z ∈ (C b + ·) ⁻¹' (Prod.mk C ⁻¹' S) := hz
      have hz2 : C b + z ∈ Prod.mk C ⁻¹' S := hz
      rw [indicator_of_mem hz1, indicator_of_mem hz2, hpdf]
    · have hz1 : z ∉ (C b + ·) ⁻¹' (Prod.mk C ⁻¹' S) := hz
      have hz2 : C b + z ∉ Prod.mk C ⁻¹' S := hz
      rw [indicator_of_notMem hz1, indicator_of_notMem hz2]
  simp_rw [hpt]
  rw [lintegral_add_left_eq_self g (C b)]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [g]
  by_cases hy : (C, y) ∈ S
  · have hy' : y ∈ Prod.mk C ⁻¹' S := hy
    rw [indicator_of_mem hy', indicator_of_mem hy]
  · have hy' : y ∉ Prod.mk C ⁻¹' S := hy
    rw [indicator_of_notMem hy', indicator_of_notMem hy]

private lemma cond_segment_err_le_blockErrorBound {m n k : ℕ} (hn : 1 ≤ n)
    {P w_i : ℝ} (hP : 0 < P) (hw_eq : (k : ℝ) = w_i * (n : ℝ))
    {dec_i : (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin k → ℂ) → (Fin k → ℂ) → Fin (2 ^ m)}
    (hdec_meas : Measurable fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) ↦
      dec_i hcy.1 hcy.2.1 hcy.2.2)
    (hdec_min : ∀ (H : Fin 1 → ℂ) (Ci : Fin (2 ^ m) → Fin k → ℂ) (yi : Fin k → ℂ)
        (b : Fin (2 ^ m)),
      ∑ s : Fin k, ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci (dec_i H Ci yi) s‖ ^ 2 ≤
        ∑ s : Fin k, ‖yi s - H 0 * (Real.sqrt P : ℂ) * Ci b s‖ ^ 2)
    (H : Fin 1 → ℂ) (b : Fin (2 ^ m)) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    ((Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure k 1).prod (awgnInputMeasure k 1)).real
      {cz | dec_i H cz.1 (fun s ↦ H 0 * (Real.sqrt P : ℂ) * cz.1 b s + cz.2 s) ≠ b} ≤
        blockErrorBound (w_i * (n : ℝ)) (R / w_i) (‖H 0‖ ^ 2 * P) := by
  intro R
  let μCZ := (Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure k 1).prod (awgnInputMeasure k 1)
  have hprob_le_one : ∀ s, μCZ.real s ≤ 1 := fun s ↦
    (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [← hw_eq, Nat.cast_zero, blockErrorBound_zero_left]
    exact hprob_le_one _
  · by_cases hH : H 0 = 0
    · simp only [hH, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, blockErrorBound_zero_right]
      exact hprob_le_one _
    · set a : ℂ := H 0 * (Real.sqrt P : ℂ)
      have ha_ne : a ≠ 0 :=
        mul_ne_zero hH (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hP).ne')
      have ha_norm : ‖a‖ ^ 2 = ‖H 0‖ ^ 2 * P := by
        dsimp only [a]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P), mul_pow,
          Real.sq_sqrt hP.le]
      let gScaled : (Fin (2 ^ m) → Fin k → ℂ) → (Fin k → ℂ) → Fin (2 ^ m) :=
        fun C' y ↦ dec_i H (fun m' s ↦ a⁻¹ * C' m' s) y
      have hg_ml : IsChannelMLDecoder (awgnChannelDensity k) gScaled := by
        have heq_w : awgnChannelDensity k = fun x y : Fin k → ℂ ↦
            properComplexGaussianPDFReal ((1 : ℂ) • x)
              (((1 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) y := by
          ext x y; simp [awgnChannelDensity_def]
        rw [heq_w, isChannelMLDecoder_properComplexGaussian_iff_isMinDistDecoder 1 one_pos,
          isMinDistDecoder_iff]
        refine ⟨?_, fun C' y b' ↦ ?_⟩
        · have hdec_H : Measurable (Function.uncurry (dec_i H)) := by
            change Measurable ((fun hcy : (Fin 1 → ℂ) × (Fin (2 ^ m) → Fin k → ℂ) ×
              (Fin k → ℂ) ↦ dec_i hcy.1 hcy.2.1 hcy.2.2) ∘ Prod.mk H)
            exact hdec_meas.comp measurable_prodMk_left
          have hinv_map : Measurable fun cy : (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) ↦
              (fun m' s ↦ a⁻¹ * cy.1 m' s, cy.2) := by
            refine Measurable.prodMk ?_ measurable_snd
            rw [measurable_pi_iff]; intro m'
            rw [measurable_pi_iff]; intro s
            exact measurable_const.mul
              ((measurable_pi_apply s).comp ((measurable_pi_apply m').comp measurable_fst))
          exact hdec_H.comp hinv_map
        · have hmin := hdec_min H (fun m' s ↦ a⁻¹ * C' m' s) y b'
          have hmul : ∀ (m' : Fin (2 ^ m)) (s : Fin k),
              H 0 * (Real.sqrt P : ℂ) * (a⁻¹ * C' m' s) = 1 * C' m' s := fun m' s ↦ by
            change a * (a⁻¹ * C' m' s) = 1 * C' m' s
            rw [mul_inv_cancel_left₀ ha_ne, one_mul]
          simpa only [gScaled, hmul] using hmin
      let smulCode : (Fin (2 ^ m) → Fin k → ℂ) → (Fin (2 ^ m) → Fin k → ℂ) :=
        fun C (m' : Fin (2 ^ m)) ↦ (fun x : Fin k → ℂ ↦ a • x) (C m')
      have hsmul_meas : Measurable smulCode := by
        dsimp only [smulCode]; fun_prop
      let addB : (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) →
          (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) :=
        fun cz ↦ (cz.1, cz.1 b + cz.2)
      have hadd_meas : Measurable addB :=
        measurable_fst.prodMk (((measurable_pi_apply b).comp measurable_fst).add measurable_snd)
      let scaleMap : (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) →
          (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) :=
        addB ∘ Prod.map smulCode id
      have hscale_meas : Measurable scaleMap :=
        hadd_meas.comp (hsmul_meas.prodMap measurable_id)
      have hmap_law : μCZ.map scaleMap =
          jointCodeOutMeasure (2 ^ m) (awgnInputMeasure k (‖a‖ ^ 2)) volume
            (awgnChannelDensity k) b := by
        have hpi_map : (Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure k 1).map smulCode =
            Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure k (‖a‖ ^ 2) := by
          dsimp only [smulCode]
          rw [Measure.pi_map_pi fun _ ↦
            (by fun_prop : Measurable fun x : Fin k → ℂ ↦ a • x).aemeasurable]
          simp_rw [map_smul_awgnInputMeasure_one k a]
        have hprod_map : μCZ.map (Prod.map smulCode id) =
            (Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure k (‖a‖ ^ 2)).prod
              (awgnInputMeasure k 1) := by
          dsimp only [μCZ]
          rw [← Measure.map_prod_map _ _ hsmul_meas measurable_id, hpi_map, Measure.map_id]
        dsimp only [scaleMap]
        rw [← Measure.map_map hadd_meas (hsmul_meas.prodMap measurable_id),
          hprod_map, map_add_codeword_eq_jointCodeOutMeasure]
      let ErrOut : Set ((Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ)) :=
        {cy | gScaled cy.1 cy.2 ≠ b}
      have hErrOut_meas : MeasurableSet ErrOut :=
        (measurableSet_singleton b).compl.preimage hg_ml.1
      have hpre_err :
          {cz : (Fin (2 ^ m) → Fin k → ℂ) × (Fin k → ℂ) |
            dec_i H cz.1 (fun s ↦ H 0 * (Real.sqrt P : ℂ) * cz.1 b s + cz.2 s) ≠ b} =
          scaleMap ⁻¹' ErrOut := by
        ext ⟨C, z⟩
        have hC_eq : (fun m' s ↦ a⁻¹ * (smulCode C) m' s) = C := by
          ext m' s
          change a⁻¹ * (a * C m' s) = C m' s
          exact inv_mul_cancel_left₀ ha_ne (C m' s)
        have hy_eq : (fun s ↦ H 0 * (Real.sqrt P : ℂ) * C b s + z s) = smulCode C b + z := by
          ext s; rfl
        simp only [ErrOut, gScaled, scaleMap, addB, Function.comp_apply, Prod.map_apply, id_eq,
          mem_ofPred_eq, mem_preimage]
        rw [hC_eq, hy_eq]
      have hM_bound : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * (R / w_i)) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hw_ne : w_i ≠ 0 := by
          intro hw0; rw [hw0, zero_mul] at hw_eq; linarith
        have hexp_eq : (k : ℝ) * (R / w_i) = (m : ℝ) := by
          rw [hw_eq]; dsimp only [R]; field_simp [hn_pos.ne', hw_ne]
        refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq ?_
        rw [hexp_eq, Real.rpow_natCast]; push_cast; rfl
      rw [hpre_err, ← map_measureReal_apply hscale_meas hErrOut_meas, hmap_law,
        ← hw_eq, ← ha_norm]
      exact codeErr_awgn_le_blockErrorBound (sq_nonneg ‖a‖) hM_bound hg_ml b

/-- **Theorem 8 (Per-Allocation Form, `main.tex:1265–1287`)**:
for any blocklength $n \ge 1$, power $P > 0$, fading variance $\sigma^2 > 0$, nonnegative weights
$d_i \ge 0$, integer-grid split $\vec{w} \in \Delta_n^{K-1}$ with $w_i n = n_i$, and ORA ML decoder
family `dec`, $T_n(\vec{w}) \le \sum_{i=1}^K \mathbb{P}(B_i^m = \widehat{B}_i^m) d_i$. -/
theorem oraFiniteObj_le_oraOperationalObj {K m n : ℕ} (hn : 1 ≤ n) {P σSq : ℝ}
    (hP : 0 < P) (hσ : 0 < σSq) {d w : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i)
    {nVec : Fin K → ℕ} (hw_eq : ∀ i, (nVec i : ℝ) = w i * (n : ℝ))
    {dec : ∀ i : Fin K, (Fin 1 → ℂ) → (Fin (2 ^ m) → Fin (nVec i) → ℂ) →
      (Fin (nVec i) → ℂ) → Fin (2 ^ m)}
    (hdec : IsORAMLDecoderFamily P nVec dec) :
    oraFiniteObj n ((m : ℝ) / (n : ℝ)) P σSq d w ≤ oraOperationalObj P nVec m σSq d dec := by
  rw [oraFiniteObj_def, oraOperationalObj_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (hd i)
  set R : ℝ := (m : ℝ) / (n : ℝ)
  let μC := Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec i) 1
  let μH := awgnInputMeasure 1 σSq
  let μZ := awgnInputMeasure (nVec i) 1
  have : IsProbabilityMeasure μC := inferInstance
  have : IsProbabilityMeasure μH := inferInstance
  have : IsProbabilityMeasure μZ := inferInstance
  have hdec_i := (isORAMLDecoderFamily_iff P nVec dec).mp hdec i
  let proj : ((Fin K → Fin (2 ^ m)) × (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
      (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ)) →
      Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) × ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) :=
    fun ω ↦ (ω.1 i, (ω.2.1 i, (ω.2.2.1, ω.2.2.2 i)))
  have hmp1 : MeasurePreserving (Function.eval i) (oraMsgMeasure K m) (unifBitBlockMeasure m) := by
    rw [oraMsgMeasure_def]
    exact measurePreserving_eval (fun _ : Fin K ↦ unifBitBlockMeasure m) i
  have hmp2 : MeasurePreserving (Function.eval i) (oraCodebookMeasure nVec m) μC := by
    rw [oraCodebookMeasure_def]
    exact measurePreserving_eval
      (fun j : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure (nVec j) 1) i
  have hmp4 : MeasurePreserving (Function.eval i) (oraNoiseMeasure nVec) μZ := by
    rw [oraNoiseMeasure_def]
    exact measurePreserving_eval (fun j : Fin K ↦ awgnInputMeasure (nVec j) 1) i
  have hmp_proj : MeasurePreserving proj (oraEnsembleMeasure nVec m σSq)
      ((unifBitBlockMeasure m).prod (μC.prod (μH.prod μZ))) := by
    rw [oraEnsembleMeasure_def]
    exact hmp1.prod (hmp2.prod ((MeasurePreserving.id (awgnInputMeasure 1 σSq)).prod hmp4))
  let Succ4 : Set (Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
      ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ)))) :=
    {q | q.1 = dec i q.2.2.1 q.2.1
      (fun s ↦ q.2.2.1 0 * (Real.sqrt P : ℂ) * q.2.1 q.1 s + q.2.2.2 s)}
  have hSucc4_meas : MeasurableSet Succ4 := by
    have hdec_comp : Measurable fun q : Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
        ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) ↦
        dec i q.2.2.1 q.2.1
          (fun s ↦ q.2.2.1 0 * (Real.sqrt P : ℂ) * q.2.1 q.1 s + q.2.2.2 s) := by
      refine hdec_i.1.comp (Measurable.prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
        (Measurable.prodMk (measurable_fst.comp measurable_snd) ?_))
      rw [measurable_pi_iff]; intro s
      have h1 : Measurable fun q : Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
          ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) ↦ q.2.2.1 0 :=
        (measurable_pi_apply 0).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have h2 : Measurable fun q : Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
          ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) ↦ q.2.1 q.1 s :=
        (measurable_pi_apply s).comp
          (measurable_selectCodeword.comp (measurable_fst.prodMk
            (measurable_fst.comp measurable_snd)))
      have h3 : Measurable fun q : Fin (2 ^ m) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) ×
          ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) ↦ q.2.2.2 s :=
        (measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact ((h1.mul measurable_const).mul h2).add h3
    exact measurableSet_eq_fun measurable_fst hdec_comp
  have hpre_succ :
      {ω : (Fin K → Fin (2 ^ m)) × (∀ j : Fin K, Fin (2 ^ m) → Fin (nVec j) → ℂ) ×
          (Fin 1 → ℂ) × (∀ j : Fin K, Fin (nVec j) → ℂ) |
        ω.1 i = dec i ω.2.2.1 (ω.2.1 i) (oraSegmentOutput P ω.2.2.1 ω.2.1 ω.1 ω.2.2.2 i)} =
      proj ⁻¹' Succ4 := by
    ext ω
    change (ω.1 i = dec i ω.2.2.1 (ω.2.1 i) (oraSegmentOutput P ω.2.2.1 ω.2.1 ω.1 ω.2.2.2 i)) ↔
      ω.1 i = dec i ω.2.2.1 (ω.2.1 i)
        (fun s ↦ ω.2.2.1 0 * (Real.sqrt P : ℂ) * ω.2.1 i (ω.1 i) s + ω.2.2.2 i s)
    rw [oraSegmentOutput_def]
  rw [hpre_succ, hmp_proj.measureReal_preimage hSucc4_meas.nullMeasurableSet]
  let ν3 := μC.prod (μH.prod μZ)
  have : IsProbabilityMeasure ν3 := inferInstance
  have havg : ((unifBitBlockMeasure m).prod ν3).real Succ4 =
      (1 / (2 ^ m : ℝ)) * ∑ b : Fin (2 ^ m), ν3.real (Prod.mk b ⁻¹' Succ4) := by
    rw [Measure.real, Measure.prod_apply hSucc4_meas, unifBitBlockMeasure_def,
      lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div,
      ENNReal.toReal_sum fun b _ ↦ measure_ne_top ν3 _]
    rfl
  rw [havg]
  let eSwap : ((Fin (2 ^ m) → Fin (nVec i) → ℂ) × ((Fin 1 → ℂ) × (Fin (nVec i) → ℂ))) ≃ᵐ
      ((Fin 1 → ℂ) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) × (Fin (nVec i) → ℂ))) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (.refl _)).trans MeasurableEquiv.prodAssoc)
  have hmp_swap : MeasurePreserving eSwap ν3 (μH.prod (μC.prod μZ)) :=
    (measurePreserving_prodAssoc (μa := μH) (μb := μC) (μc := μZ)).comp
      (((Measure.measurePreserving_swap (μ := μC) (ν := μH)).prod (MeasurePreserving.id μZ)).comp
        (measurePreserving_prodAssoc (μa := μC) (μb := μH) (μc := μZ)).symm)
  have hF_meas : Measurable fun γ : ℝ ↦
      1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (γ * P) :=
    measurable_const.sub ((measurable_blockErrorBound_right _ _).comp
      (measurable_id.mul measurable_const))
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hσ)
  have hpull_H : (∫ γ, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (γ * P))
        ∂expMeasure (1 / σSq)) =
      ∫ H, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)) ∂μH := by
    rw [← map_norm_sq_awgnInputMeasure_one hσ,
      integral_map (by fun_prop : Measurable fun H : Fin 1 → ℂ ↦ ‖H 0‖ ^ 2).aemeasurable
        hF_meas.aestronglyMeasurable]
  rw [hpull_H]
  have hInt_lhs : Integrable
      (fun H : Fin 1 → ℂ ↦ 1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)) μH := by
    refine (integrable_const (1 : ℝ)).mono'
      (hF_meas.comp (by fun_prop : Measurable fun H : Fin 1 → ℂ ↦ ‖H 0‖ ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun H ↦ ?_)
    have h0 := blockErrorBound_nonneg (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)
    have h1 := blockErrorBound_le_one (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)
    rw [Real.norm_of_nonneg (by linarith)]
    linarith
  have hper_b : ∀ b : Fin (2 ^ m),
      (∫ H, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)) ∂μH) ≤
        ν3.real (Prod.mk b ⁻¹' Succ4) := fun b ↦ by
    let Sb : Set ((Fin 1 → ℂ) × ((Fin (2 ^ m) → Fin (nVec i) → ℂ) × (Fin (nVec i) → ℂ))) :=
      eSwap.symm ⁻¹' (Prod.mk b ⁻¹' Succ4)
    have hSb_meas : MeasurableSet Sb :=
      (hSucc4_meas.preimage measurable_prodMk_left).preimage eSwap.symm.measurable
    have hpre_b : Prod.mk b ⁻¹' Succ4 = eSwap ⁻¹' Sb := by
      ext x; simp [Sb]
    rw [hpre_b, hmp_swap.measureReal_preimage hSb_meas.nullMeasurableSet]
    have hfub : (μH.prod (μC.prod μZ)).real Sb =
        ∫ H, (μC.prod μZ).real (Prod.mk H ⁻¹' Sb) ∂μH := by
      rw [← integral_indicator_one hSb_meas]
      change (∫ x, Sb.indicator (fun _ ↦ (1 : ℝ)) x ∂μH.prod (μC.prod μZ)) = _
      rw [integral_prod (fun x ↦ Sb.indicator (fun _ ↦ (1 : ℝ)) x)
        ((integrable_const (1 : ℝ)).indicator hSb_meas)]
      refine integral_congr_ae (ae_of_all _ fun H ↦ ?_)
      have hind : (fun cz ↦ Sb.indicator (fun _ ↦ (1 : ℝ)) (H, cz)) =
          (Prod.mk H ⁻¹' Sb).indicator (fun _ ↦ (1 : ℝ)) := by
        ext cz
        by_cases hcz : (H, cz) ∈ Sb
        · have hcz' : cz ∈ Prod.mk H ⁻¹' Sb := hcz
          rw [indicator_of_mem hcz, indicator_of_mem hcz']
        · have hcz' : cz ∉ Prod.mk H ⁻¹' Sb := hcz
          rw [indicator_of_notMem hcz, indicator_of_notMem hcz']
      dsimp only
      rw [hind, integral_indicator (hSb_meas.preimage measurable_prodMk_left), setIntegral_const,
        smul_eq_mul, mul_one]
    rw [hfub]
    have hInt_rhs : Integrable (fun H : Fin 1 → ℂ ↦ (μC.prod μZ).real (Prod.mk H ⁻¹' Sb)) μH :=
      (integrable_const (1 : ℝ)).mono'
        (measurable_measure_prodMk_left hSb_meas).ennreal_toReal.aestronglyMeasurable
        (ae_of_all _ fun H ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    refine integral_mono hInt_lhs hInt_rhs fun H ↦ ?_
    have herr_compl : (Prod.mk H ⁻¹' Sb)ᶜ =
        {cz : (Fin (2 ^ m) → Fin (nVec i) → ℂ) × (Fin (nVec i) → ℂ) |
          dec i H cz.1 (fun s ↦ H 0 * (Real.sqrt P : ℂ) * cz.1 b s + cz.2 s) ≠ b} := by
      ext cz
      have heswap : eSwap.symm (H, cz) = (cz.1, (H, cz.2)) := rfl
      simp only [Sb, Succ4, mem_compl_iff, mem_preimage, mem_ofPred_eq, heswap]
      exact eq_comm.not
    have hcompl_prob :
        (μC.prod μZ).real (Prod.mk H ⁻¹' Sb) = 1 - (μC.prod μZ).real (Prod.mk H ⁻¹' Sb)ᶜ := by
      have hm := hSb_meas.preimage (measurable_prodMk_left (x := H))
      rw [measureReal_compl hm]
      simp [probReal_univ]
    rw [hcompl_prob, herr_compl]
    linarith [cond_segment_err_le_blockErrorBound hn hP (hw_eq i) hdec_i.1 hdec_i.2 H b]
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  calc ((2 : ℝ) ^ m) * ∫ H, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)) ∂μH
      = ∑ _b : Fin (2 ^ m),
          ∫ H, (1 - blockErrorBound (w i * (n : ℝ)) (R / w i) (‖H 0‖ ^ 2 * P)) ∂μH := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
    _ ≤ ∑ b : Fin (2 ^ m), ν3.real (Prod.mk b ⁻¹' Succ4) :=
        Finset.sum_le_sum fun b _ ↦ hper_b b

/-- The integer-grid resource-allocation simplex $\Delta_n^{K-1}$ is finite for $n \ge 1$. -/
theorem finite_intSimplex {n : ℕ} (hn : 1 ≤ n) (K : ℕ) : (intSimplex n K).Finite := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let f : (Fin K → Fin (n + 1)) → (Fin K → ℝ) := fun k i ↦ ((k i : ℕ) : ℝ) / (n : ℝ)
  refine (Set.finite_range f).subset fun w hw ↦ ?_
  obtain ⟨hw_prob, hnat⟩ := mem_intSimplex_iff_nat.mp hw
  choose k hk using hnat
  have hk_lt : ∀ i : Fin K, k i < n + 1 := fun i ↦ by
    have hle1 : w i ≤ 1 := le_one_of_mem_probSimplex hw_prob i
    have hkn : (k i : ℝ) ≤ (n : ℝ) := by
      rw [← hk i]; nlinarith
    have hle : k i ≤ n := by exact_mod_cast hkn
    omega
  refine ⟨fun i ↦ ⟨k i, hk_lt i⟩, ?_⟩
  ext i
  dsimp only [f]
  rw [← hk i, mul_div_cancel_right₀ _ hn_pos.ne']

/-- The integer-grid resource-allocation simplex $\Delta_n^{K-1}$ is nonempty for $K \ge 1$. -/
theorem intSimplex_nonempty {K : ℕ} (hK : 0 < K) (n : ℕ) : (intSimplex n K).Nonempty := by
  let i0 : Fin K := ⟨0, hK⟩
  refine ⟨fun i ↦ if i = i0 then 1 else 0, ?_⟩
  rw [mem_intSimplex_iff, mem_probSimplex_iff]
  refine ⟨⟨fun i ↦ by split_ifs <;> positivity, ?_⟩, fun i ↦ ?_⟩
  · simp [i0]
  · split_ifs
    · exact ⟨(n : ℤ), by simp⟩
    · exact ⟨0, by simp⟩

/-- For $K \ge 1$ and $n \ge 1$, $T_n(\vec{w})$ attains its maximum on the finite grid
$\Delta_n^{K-1}$. -/
theorem exists_isMaxOn_oraFiniteObj {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    (R P σSq : ℝ) (d : Fin K → ℝ) :
    ∃ w ∈ intSimplex n K,
      IsMaxOn (oraFiniteObj n R P σSq d) (intSimplex n K) w ∧
        oraFiniteObj n R P σSq d w = sSup (oraFiniteObj n R P σSq d '' intSimplex n K) := by
  have hfin := finite_intSimplex hn K
  have hne := intSimplex_nonempty hK n
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image hfin.toFinset (oraFiniteObj n R P σSq d)
      (hfin.toFinset_nonempty.mpr hne)
  rw [Set.Finite.mem_toFinset] at hw_mem
  have hmax : IsMaxOn (oraFiniteObj n R P σSq d) (intSimplex n K) w :=
    fun w' hw' ↦ hw_max w' (hfin.mem_toFinset.mpr hw')
  refine ⟨w, hw_mem, hmax, le_antisymm ?_ ?_⟩
  · exact le_csSup (hfin.image _).bddAbove ⟨w, hw_mem, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨w', hw', rfl⟩
    exact hmax hw'

/-- Every grid point $\vec{w} \in \Delta_n^{K-1}$ corresponds to an integer segment allocation
`nVec : Fin K → ℕ` summing to $n$ with `nVec i = w i * n`. -/
theorem exists_nat_alloc_of_mem_intSimplex {K n : ℕ} {w : Fin K → ℝ}
    (hw : w ∈ intSimplex n K) :
    ∃ nVec : Fin K → ℕ, (∑ i : Fin K, nVec i = n) ∧ ∀ i, (nVec i : ℝ) = w i * (n : ℝ) := by
  obtain ⟨hw_prob, hnat⟩ := mem_intSimplex_iff_nat.mp hw
  choose nVec hnVec using hnat
  refine ⟨nVec, ?_, fun i ↦ (hnVec i).symm⟩
  have hsum_real : ((∑ i : Fin K, nVec i : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [← hnVec, ← Finset.sum_mul, (mem_probSimplex_iff.mp hw_prob).2, one_mul]
  exact_mod_cast hsum_real

/-- **Theorem 8 (Grid-Maximum Form, `main.tex:1265–1276`)**:
for $K \ge 1$, $n \ge 1$, $P > 0$, $\sigma^2 > 0$, and $d_i \ge 0$, there exists an ORA integer
blocklength allocation `nVec` summing to $n$ whose operational objective under
`canonicalORAMLDecoder` achieves at least $\max_{\vec{w} \in \Delta_n^{K-1}} T_n(\vec{w})$. -/
theorem exists_oraAllocation_ge_sSup_oraFiniteObj {K : ℕ} (hK : 0 < K) {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq) {d : Fin K → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∃ nVec : Fin K → ℕ,
      (∑ i : Fin K, nVec i = n) ∧
        sSup (oraFiniteObj n ((m : ℝ) / (n : ℝ)) P σSq d '' intSimplex n K) ≤
          oraOperationalObj P nVec m σSq d (canonicalORAMLDecoder P nVec m) := by
  obtain ⟨w, hw, _, hsup⟩ :=
    exists_isMaxOn_oraFiniteObj hK hn ((m : ℝ) / (n : ℝ)) P σSq d
  obtain ⟨nVec, hsum, hw_eq⟩ := exists_nat_alloc_of_mem_intSimplex hw
  refine ⟨nVec, hsum, ?_⟩
  rw [← hsup]
  exact oraFiniteObj_le_oraOperationalObj hn hP hσ hd hw_eq
    (isORAMLDecoderFamily_canonicalORAMLDecoder P nVec m)

end Theorem8

end Papers.arxiv_2602_24225
