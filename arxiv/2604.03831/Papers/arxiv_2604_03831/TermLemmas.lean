module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravindran Kannan, Kijun Shin, David
   Woodruff, "SVD Provably Denoises Nearest Neighbor Data", arXiv:2604.03831,
   https://arxiv.org/abs/2604.03831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2604_03831.Defs
public import Papers.arxiv_2604_03831.SubspaceMeasurability

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_03831.ChiSquaredAndMills
import Papers.arxiv_2604_03831.GaussianMatrixNorm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Term-by-Term Probabilistic Estimates (Lemmas 2.4, 2.5, and 2.7)

Establishes three of the four probabilistic term bounds in Section 2.2 of *SVD Provably Denoises
Nearest Neighbor Data* (`arXiv:2604.03831`) unconditionally under standard Lean axioms, together
with the reusable Gaussian half-splitting and bad-event tail helpers needed for Lemma 2.6
(`Lemma26.lean`), Lemma 2.1, Corollary 2.8, and Theorem 1.1:

* **Lemma 2.4** (`lemma_second_term`, `main.tex:239-242`): simultaneous subspace-perturbation
  squared-norm bound
  `‖(P_{U^{(2)}} - P_V) B^{(1)} x_j‖² ≤ (100 σ² n / s_k(B^{(2)})²) ‖B^{(1)} x_j‖²`
  for all `1 ≤ j ≤ n/2` with probability at least `1 - 1 / (4 n²)`, for all even `n = 2m ≥ 2`.
* **Lemma 2.5** (`lemma_third_term`, `main.tex:245-247`): simultaneous projected-noise χ²
  concentration `|‖P_{U^{(2)}} C^{(1)} x_j‖² - 2 k σ²| ≤ 40 √(ln n) √k σ²` for all `1 ≤ j ≤ n/2`
  with probability at least `1 - 1 / (2 n²)`, for all even `n = 2m ≥ 2` and `k ≥ ln n`.
* **Lemma 2.7** (`lemma_fifth_term`, `main.tex:257-260`): per-index signal--noise inner product
  bound `|⟪B^{(1)} x_j, P_{U^{(2)}} C^{(1)} x_j⟫| ≤ 3 σ ‖B^{(1)} x_j‖ √(ln n)` with the paper's
  exact literal constant `3` and probability at least `1 - 1 / (4 n²)`, for all even `n = 2m ≥ 4`.
-/

public section

namespace Papers.arxiv_2604_03831

open MeasureTheory ProbabilityTheory Matrix.OrderedSVD Real Set Filter
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### Section 1: Probability Space, Coordinate-Projection, and Difference-Vector Helpers -/

section Helpers

/-- Any measure `P` under which the `(d × (2m+1))` noise entries have the product Gaussian law is a
probability measure. -/
theorem isProbabilityMeasure_of_hasLaw_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {σ : ℝ} {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IsProbabilityMeasure P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hlaw : P.map (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2) =
      Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 v := hC.map_eq
  refine ⟨?_⟩
  rw [← Set.preimage_univ (f := fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2),
    ← Measure.map_apply_of_aemeasurable hC.aemeasurable MeasurableSet.univ, hlaw, measure_univ]

/-- Lower-bounding the probability of an arbitrary (not necessarily measurable) event `Good` via a
bad-event cover `Bad` satisfying `Badᶜ ⊆ Good` and `P.real Bad ≤ δ`. -/
theorem probReal_ge_of_bad_compl_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Bad Good : Set Ω} {δ : ℝ}
    (hsub : Badᶜ ⊆ Good) (hbad : P.real Bad ≤ δ) :
    1 - δ ≤ P.real Good := by
  let T := toMeasurable P Bad
  have hmT : MeasurableSet T := measurableSet_toMeasurable P Bad
  have hT_sub : Tᶜ ⊆ Good := (Set.compl_subset_compl.mpr (subset_toMeasurable P Bad)).trans hsub
  have hT_real : P.real T = P.real Bad := by
    rw [Measure.real_def, Measure.real_def, measure_toMeasurable Bad]
  have hcompl : P.real Tᶜ = 1 - P.real T := probReal_compl_eq_one_sub hmT
  have hmono : P.real Tᶜ ≤ P.real Good := measureReal_mono hT_sub
  linarith

/-- Coordinate restriction of an i.i.d. product law along any injective index map preserves the
product law. -/
private theorem hasLaw_coordProj_pi {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {P : Measure Ω} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X : Ω → ι₂ → ℝ} (hX : HasLaw X (Measure.pi fun _ : ι₂ ↦ ν) P)
    (f : ι₁ → ι₂) (hf : Function.Injective f) :
    HasLaw (fun w (i : ι₁) ↦ X w (f i)) (Measure.pi fun _ : ι₁ ↦ ν) P := by
  classical
  let proj : (ι₂ → ℝ) → (ι₁ → ℝ) := fun g i ↦ g (f i)
  have hm_proj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i)
  refine ⟨hm_proj.comp_aemeasurable hX.aemeasurable, ?_⟩
  change P.map (proj ∘ X) = Measure.pi fun _ : ι₁ ↦ ν
  rw [← AEMeasurable.map_map_of_aemeasurable hm_proj.aemeasurable hX.aemeasurable, hX.map_eq]
  let eRange : ι₁ ≃ {j : ι₂ // j ∈ Set.range f} := Equiv.ofInjective f hf
  have hmp_split := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : ι₂ ↦ ν) (fun j : ι₂ ↦ j ∈ Set.range f)
  have hmp_reidx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eRange.symm)
      (@Measure.pi {j : ι₂ // j ∈ Set.range f} (fun _ ↦ ℝ)
        (Subtype.fintype fun j ↦ j ∈ Set.range f) _ fun _ ↦ ν)
      (Measure.pi fun _ : ι₁ ↦ ν) := by
    convert MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι₁ ↦ ν) eRange.symm
  have hmp := (hmp_reidx.comp (measurePreserving_fst.comp hmp_split)).map_eq
  convert hmp using 2
  ext g i
  simp [proj, eRange, MeasurableEquiv.piCongrLeft, MeasurableEquiv.piEquivPiSubtypeProd,
    Equiv.piCongrLeft, Equiv.piEquivPiSubtypeProd]

/-- The entries of `secondHalfData (C w)` are i.i.d. `N(0, σ²)`. -/
theorem hasLaw_secondHalfData {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {σ : ℝ} {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : Fin d × Fin m → Fin d × Fin (2 * m + 1) := fun p ↦ (p.1, ⟨p.2.1 + m, by omega⟩)
  have hf : Function.Injective f := fun p q h ↦ by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext (by omega))
  have h := hasLaw_coordProj_pi (ν := gaussianReal 0 v) hC f hf
  have heq : (fun w (p : Fin d × Fin m) ↦ secondHalfData (C w) p.1 p.2) =
      fun w (p : Fin d × Fin m) ↦ C w (f p).1 (f p).2 := by
    ext w p; exact secondHalfData_apply (C w) p.1 p.2
  rwa [heq]

/-- The entries of `firstHalfData (C w)` are i.i.d. `N(0, σ²)`. -/
theorem hasLaw_firstHalfData {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {σ : ℝ} {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun w (p : Fin d × Fin m) ↦ firstHalfData (C w) p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let f : Fin d × Fin m → Fin d × Fin (2 * m + 1) := fun p ↦ (p.1, ⟨p.2.1, by omega⟩)
  have hf : Function.Injective f := fun p q h ↦ by
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext h.2)
  have h := hasLaw_coordProj_pi (ν := gaussianReal 0 v) hC f hf
  have heq : (fun w (p : Fin d × Fin m) ↦ firstHalfData (C w) p.1 p.2) =
      fun w (p : Fin d × Fin m) ↦ C w (f p).1 (f p).2 := by
    ext w p; exact firstHalfData_apply (C w) p.1 p.2
  rwa [heq]

/-- Under i.i.d. `N(0, σ²)` entries `f : Fin d × Fin (m + 1) → ℝ`, the column difference
`(Matrix.of fun i r ↦ f (i, r)) * x_j` has law `N(0, 2 σ² I_d)`, i.e. the pushforward of
`stdGaussian (EuclideanSpace ℝ (Fin d))` under scaling by `√2 * σ`. -/
theorem map_diffVec_eq_scale_stdGaussian {d m : ℕ} {σ : ℝ} (j : Fin m) :
    (Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun f : Fin d × Fin (m + 1) → ℝ ↦
          Matrix.toEuclideanLin (Matrix.of fun i r ↦ f (i, r)) (diffVec m j)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ (√2 * σ) • g) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 v
  let φ : (Fin d × Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun f ↦ Matrix.toEuclideanLin (Matrix.of fun i r ↦ f (i, r)) (diffVec m j)
  have hφ_coord : ∀ (f : Fin d × Fin (m + 1) → ℝ) (i : Fin d),
      (φ f).ofLp i = f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩) := fun f i ↦
    toEuclideanLin_diffVec (Matrix.of fun r s ↦ f (r, s)) j i
  have hφ_eq : φ = (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
      (fun (f : Fin d × Fin (m + 1) → ℝ) (i : Fin d) ↦
        f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩)) := by
    ext f i; exact hφ_coord f i
  -- Factor `f ↦ (fun i ↦ f (i, j) - f (i, m))` through `Fin d × Fin 2 → ℝ`:
  let idx : Fin d × Fin 2 → Fin d × Fin (m + 1) := fun p ↦
    (p.1, if p.2 = 0 then ⟨j.1, by omega⟩ else ⟨m, by omega⟩)
  have hidx : Function.Injective idx := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    simp only [idx, Prod.mk.injEq] at h
    refine Prod.ext h.1 ?_
    have h2 := congrArg Fin.val h.2
    fin_cases p2 <;> fin_cases q2 <;> simp_all
    · omega
    · omega
  have hlaw_id : HasLaw (id : (Fin d × Fin (m + 1) → ℝ) → _) μ₁ μ₁ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw_pair : HasLaw (fun (f : Fin d × Fin (m + 1) → ℝ) (p : Fin d × Fin 2) ↦ f (idx p))
      (Measure.pi fun _ : Fin d × Fin 2 ↦ gaussianReal 0 v) μ₁ :=
    hasLaw_coordProj_pi (ν := gaussianReal 0 v) hlaw_id idx hidx
  let diff2 : (Fin d × Fin 2 → ℝ) → (Fin d → ℝ) := fun g i ↦ g (i, 0) - g (i, 1)
  have hm_diff2 : Measurable diff2 := measurable_pi_iff.mpr fun i ↦
    (measurable_pi_apply (i, 0)).sub (measurable_pi_apply (i, 1))
  have hcomp_diff :
      (fun (f : Fin d × Fin (m + 1) → ℝ) (i : Fin d) ↦
        f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩)) =
      diff2 ∘ (fun (f : Fin d × Fin (m + 1) → ℝ) (p : Fin d × Fin 2) ↦ f (idx p)) := by
    ext f i; simp [diff2, idx]
  have hm_sub : Measurable (fun (f : Fin d × Fin (m + 1) → ℝ) (i : Fin d) ↦
      f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩)) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (m + 1))).sub
        (measurable_pi_apply ((i, ⟨m, by omega⟩) : Fin d × Fin (m + 1)))
  -- Compute the 1D difference law `(Measure.pi fun _ : Fin 2 ↦ N(0, v)).map (u ↦ u 0 - u 1)`:
  have h1d : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v).map (fun u : Fin 2 → ℝ ↦ u 0 - u 1) =
      gaussianReal 0 (v + v) := by
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp_e2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v)
        ((gaussianReal 0 v).prod (gaussianReal 0 v)) :=
      MeasureTheory.measurePreserving_finTwoArrow (gaussianReal 0 v)
    have hsub_eq : (fun u : Fin 2 → ℝ ↦ u 0 - u 1) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ∘ e2 := by
      ext u; simp [e2, sub_eq_add_neg]
    rw [hsub_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) e2.measurable, hmp_e2.map_eq]
    have hprod_neg : ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
        (fun p : ℝ × ℝ ↦ (p.1, -p.2)) = (gaussianReal 0 v).prod (gaussianReal 0 v) := by
      have h := Measure.map_prod_map (gaussianReal 0 v) (gaussianReal 0 v)
        (f := id) (g := fun x : ℝ ↦ -x) measurable_id measurable_neg
      rw [Measure.map_id, gaussianReal_map_neg, neg_zero] at h
      exact h.symm
    rw [hprod_neg]
    have hconv : (gaussianReal 0 v) ∗ (gaussianReal 0 v) = gaussianReal (0 + 0) (v + v) :=
      ProbabilityTheory.gaussianReal_conv_gaussianReal
    rw [Measure.conv, zero_add] at hconv
    exact hconv
  -- Lift the 1D difference law to `Fin d → ℝ` via currying:
  have hmap_diff2 : (Measure.pi fun _ : Fin d × Fin 2 ↦ gaussianReal 0 v).map diff2 =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (v + v) := by
    let eSig : (Fin d × Fin 2 → ℝ) ≃ᵐ ((_ : Fin d) × Fin 2 → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.sigmaEquivProd (Fin d) (Fin 2)).symm
    let currySig : ((_ : Fin d) × Fin 2 → ℝ) ≃ᵐ (Fin d → Fin 2 → ℝ) :=
      MeasurableEquiv.piCurry (fun (_ : Fin d) (_ : Fin 2) ↦ ℝ)
    have hmp_sig : MeasurePreserving eSig
        (Measure.pi fun _ : Fin d × Fin 2 ↦ gaussianReal 0 v)
        (Measure.pi fun _ : (_ : Fin d) × Fin 2 ↦ gaussianReal 0 v) :=
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : (_ : Fin d) × Fin 2 ↦ gaussianReal 0 v) (Equiv.sigmaEquivProd (Fin d) (Fin 2)).symm
    have hmp_curry : MeasurePreserving (eSig.trans currySig)
        (Measure.pi fun _ : Fin d × Fin 2 ↦ gaussianReal 0 v)
        (Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v) :=
      (TauCeti.measurePreserving_piCurry (fun (_ : Fin d) (_ : Fin 2) ↦ gaussianReal 0 v)).comp
        hmp_sig
    let fDiff : (Fin d → Fin 2 → ℝ) → (Fin d → ℝ) := fun h i ↦ h i 0 - h i 1
    have hm_fDiff : Measurable fDiff := measurable_pi_iff.mpr fun i ↦ by
      change Measurable (fun h : Fin d → Fin 2 → ℝ ↦ h i 0 - h i 1)
      fun_prop
    have hcomp_c : diff2 = fDiff ∘ (eSig.trans currySig) := by
      ext g i
      simp [diff2, fDiff, currySig, eSig, MeasurableEquiv.piCurry, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, Equiv.piCongrLeft', Equiv.sigmaEquivProd, Sigma.curry]
    rw [hcomp_c, ← Measure.map_map hm_fDiff (eSig.trans currySig).measurable, hmp_curry.map_eq]
    have hm1 : Measurable (fun u : Fin 2 → ℝ ↦ u 0 - u 1) :=
      (measurable_pi_apply (0 : Fin 2)).sub (measurable_pi_apply (1 : Fin 2))
    have hsf : ∀ _ : Fin d, SigmaFinite
        ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 v).map (fun u : Fin 2 → ℝ ↦ u 0 - u 1)) :=
      fun _ ↦ by rw [h1d]; infer_instance
    rw [Measure.pi_map_pi (f := fun (_ : Fin d) (u : Fin 2 → ℝ) ↦ u 0 - u 1)
      (fun _ ↦ hm1.aemeasurable)]
    congr 1; funext _; exact h1d
  -- Match RHS `(stdGaussian _).map (fun g ↦ (√2 * σ) • g)`:
  have h2v : (gaussianReal 0 1).map (fun x : ℝ ↦ (√2 * σ) * x) = gaussianReal 0 (v + v) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.eq
      change (√2 * σ) ^ 2 * 1 = σ ^ 2 + σ ^ 2
      rw [mul_one, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
  have hRHS : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ (√2 * σ) • g) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (v + v)).map (WithLp.toLp 2) := by
    have hm_smul : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) :=
      (continuous_const_smul (√2 * σ)).measurable
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
      Measure.map_map hm_smul (WithLp.measurable_toLp 2 _)]
    have hcomp_s : (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) ∘ WithLp.toLp 2 =
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ∘
          (fun f (i : Fin d) ↦ (√2 * σ) * f i) := by
      ext f i; rfl
    have hm_mul : Measurable (fun (f : Fin d → ℝ) (i : Fin d) ↦ (√2 * σ) * f i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
    rw [hcomp_s, ← Measure.map_map (WithLp.measurable_toLp 2 _) hm_mul]
    congr 1
    have hsf : ∀ _ : Fin d, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ (√2 * σ) * x)) :=
      fun _ ↦ by rw [h2v]; infer_instance
    rw [Measure.pi_map_pi (f := fun (_ : Fin d) (x : ℝ) ↦ (√2 * σ) * x)
      (fun _ ↦ (measurable_const.mul measurable_id).aemeasurable)]
    congr 1; funext _; exact h2v
  change μ₁.map φ = _
  rw [hRHS, hφ_eq, ← Measure.map_map (WithLp.measurable_toLp 2 _) hm_sub, hcomp_diff,
    ← AEMeasurable.map_map_of_aemeasurable hm_diff2.aemeasurable hlaw_pair.aemeasurable,
    hlaw_pair.map_eq, hmap_diff2]

/-- Direct Borel measurability of `q ↦ q.1 * (q.2 * x_j)` on pairs of matrices. -/
private theorem measurable_proj_diffVec {d m : ℕ} (j : Fin m) :
    Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
      Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))) := by
  have hm_q1 : ∀ (i r : Fin d),
      Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦ q.1 i r) :=
    fun i r ↦ (measurable_pi_apply r).comp ((measurable_pi_apply i).comp
      (measurable_fst : Measurable fun q : Matrix (Fin d) (Fin d) ℝ ×
        Matrix (Fin d) (Fin (m + 1)) ℝ ↦ (q.1 : Fin d → Fin d → ℝ)))
  have hm_q2 : ∀ (r : Fin d) (s : Fin (m + 1)),
      Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦ q.2 r s) :=
    fun r s ↦ (measurable_pi_apply s).comp ((measurable_pi_apply r).comp
      (measurable_snd : Measurable fun q : Matrix (Fin d) (Fin d) ℝ ×
        Matrix (Fin d) (Fin (m + 1)) ℝ ↦ (q.2 : Fin d → Fin (m + 1) → ℝ)))
  have hm_coord : ∀ i : Fin d,
      Measurable (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
        (Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))).ofLp i) := by
    intro i
    have hsum : (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
        (Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))).ofLp i) =
        fun q ↦ ∑ r : Fin d, q.1 i r * (q.2 r ⟨j.1, by omega⟩ - q.2 r ⟨m, by omega⟩) := by
      ext q
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      change ∑ r : Fin d, q.1 i r * (Matrix.toEuclideanLin q.2 (diffVec m j)).ofLp r = _
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [toEuclideanLin_diffVec]
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      (hm_q1 i r).mul ((hm_q2 r ⟨j.1, by omega⟩).sub (hm_q2 r ⟨m, by omega⟩))
  exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hm_coord)

end Helpers

/-! ### Section 2: Lemma 2.4 (`lemma:second-term`, `main.tex:239-242`) -/

section Lemma24

/-- Reusable sharp spectral-norm tail for `secondHalfData (C w)`:
for `1 ≤ m`, `d ≤ 2m`, `0 < σ`,
`P.real {w | 4 * σ * √(2m) < spectralOpNorm (secondHalfData (C w))} ≤ 1 / (4 * (2m)²)`. -/
theorem prob_secondHalfData_spectralOpNorm_gt_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} (hm : 1 ≤ m) (hd : d ≤ 2 * m) {σ : ℝ} (hσ : 0 < σ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {w | 4 * σ * √((2 * m : ℕ) : ℝ) < spectralOpNorm (secondHalfData (C w))} ≤
      1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h16_pos : (0 : ℝ) < 16 * (m : ℝ) ^ 2 := by positivity
  have hlog_ge : 0 ≤ Real.log (16 * (m : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
  set t : ℝ := σ * √(2 * Real.log (16 * (m : ℝ) ^ 2))
  have ht_nn : 0 ≤ t := by positivity
  have hlog_le : Real.log (16 * (m : ℝ) ^ 2) ≤ 4 * (m : ℝ) := by
    have hsplit : Real.log (16 * (m : ℝ) ^ 2) = 4 * Real.log 2 + 2 * Real.log (m : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity),
        show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    linarith
  have ht_le : √(2 * Real.log (16 * (m : ℝ) ^ 2)) ≤ 2 * √((2 * m : ℕ) : ℝ) := by
    have hsq : 2 * Real.log (16 * (m : ℝ) ^ 2) ≤ (2 * √((2 * m : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hthresh : σ * (√(m : ℝ) + √(d : ℝ)) + t ≤ 4 * σ * √((2 * m : ℕ) : ℝ) := by
    have hsm : √(m : ℝ) ≤ √((2 * m : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by push_cast; linarith)
    have hsd : √(d : ℝ) ≤ √((2 * m : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hd)
    have ht_mul : t ≤ 2 * σ * √((2 * m : ℕ) : ℝ) := by
      dsimp only [t]; nlinarith
    nlinarith
  have hsub : {w | 4 * σ * √((2 * m : ℕ) : ℝ) < spectralOpNorm (secondHalfData (C w))} ⊆
      {w | σ * (√(m : ℝ) + √(d : ℝ)) + t < spectralOpNorm (secondHalfData (C w))} :=
    fun _ hw ↦ lt_of_le_of_lt hthresh hw
  have htail := gaussian_matrix_spectralOpNorm_tail_sharp hσ (hasLaw_secondHalfData hC) ht_nn
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  have hexp_arg : -t ^ 2 / (2 * σ ^ 2) = -Real.log (16 * (m : ℝ) ^ 2) := by
    dsimp only [t]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_log h16_pos, one_div]
  congr 1
  push_cast; ring

/-- **Lemma 2.4** (`lemma:second-term`, `main.tex:239-242`):
assuming `n = 2m ≥ 2`, `d ≤ n`, `1 ≤ k ≤ min d m`, all columns of `B` lie in the `k`-dimensional
subspace `V`, and `rank (secondHalfData B) = k`, with probability at least `1 - 1 / (4 n²)`,
simultaneously for all `j : Fin m`,
`‖(P_{U^{(2)}} - P_V) B^{(1)} x_j‖² ≤ (100 σ² n / s_k(B^{(2)})²) ‖B^{(1)} x_j‖²`. -/
theorem lemma_second_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 1 ≤ m) (hd : d ≤ 2 * m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    {σ : ℝ} (hσ : 0 < σ)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdimV : Module.finrank ℝ V = k)
    {B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hV : ∀ j : Fin (2 * m + 1), WithLp.toLp 2 (fun i ↦ B i j) ∈ V)
    (hrank : (secondHalfData B).rank = k)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2) ≤
      P.real {w | ∀ j : Fin m,
        ‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf B) (diffVec m j)) -
          V.starProjection (Matrix.toEuclideanLin (firstHalf B) (diffVec m j))‖ ^ 2 ≤
        (100 * σ ^ 2 * ((2 * m : ℕ) : ℝ) / kthSingVal (secondHalfData B) k ^ 2) *
          ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  refine probReal_ge_of_bad_compl_subset ?_
    (prob_secondHalfData_spectralOpNorm_gt_four_le hm hd hσ hC)
  intro w hw j
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
  set B₂ := secondHalfData B
  set E₂ := secondHalfData (C w)
  set U₂ := topLeftSingularSubspace (secondHalfData (B + C w)) k hkm
  have hB2_spec := topSingularSubspacePair_spec B₂ hkm
  have hU_B_eq : topLeftSingularSubspace B₂ k hkm = V :=
    leftSubspace_eq_of_rank_eq hdimV (cols_mem_secondHalfData hV) hrank hB2_spec
  have hsk_pos : 0 < kthSingVal B₂ k := (kthSingVal_pos_iff B₂ hk1).mpr hrank.ge
  have hsk1_zero : kthSingVal B₂ (k + 1) = 0 := kthSingVal_eq_zero_of_rank_lt B₂ (by omega)
  have hgap : kthSingVal B₂ (k + 1) < kthSingVal B₂ k := by linarith
  have hA_pair : IsTopSingularSubspacePair (B₂ + E₂) k U₂
      (topRightSingularSubspace (secondHalfData (B + C w)) k hkm) := by
    rw [← secondHalfData_add]
    exact topSingularSubspacePair_spec (secondHalfData (B + C w)) hkm
  have hpert := (lemma_perturb_spectral_bound B₂ E₂ hk1 hrank.ge hgap hB2_spec hA_pair).1.2
  rw [hU_B_eq, hsk1_zero, sub_zero] at hpert
  have hop_le : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) ≤
      10 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal B₂ k := by
    have hneg : spectralOpNorm (orthProjMatrix U₂ - orthProjMatrix V) =
        spectralOpNorm (orthProjMatrix V - orthProjMatrix U₂) := by
      rw [show orthProjMatrix U₂ - orthProjMatrix V = -(orthProjMatrix V - orthProjMatrix U₂) by
        abel, spectralOpNorm_neg]
    rw [hneg]
    refine hpert.trans ?_
    rw [div_le_div_iff_of_pos_right hsk_pos]
    have hsqrt_nn : 0 ≤ √((2 * m : ℕ) : ℝ) := Real.sqrt_nonneg _
    nlinarith
  set v := Matrix.toEuclideanLin (firstHalf B) (diffVec m j)
  have hdiff_eq : U₂.starProjection v - V.starProjection v =
      Matrix.toEuclideanLin (orthProjMatrix U₂ - orthProjMatrix V) v := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_orthProjMatrix, toEuclideanLin_orthProjMatrix]
    rfl
  have hnorm_le : ‖U₂.starProjection v - V.starProjection v‖ ≤
      (10 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal B₂ k) * ‖v‖ := by
    rw [hdiff_eq]
    exact (norm_toEuclideanLin_le_spectralOpNorm_mul _ v).trans
      (mul_le_mul_of_nonneg_right hop_le (norm_nonneg v))
  have hsq : ‖U₂.starProjection v - V.starProjection v‖ ^ 2 ≤
      ((10 * σ * √((2 * m : ℕ) : ℝ) / kthSingVal B₂ k) * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  refine hsq.trans_eq ?_
  rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end Lemma24

/-! ### Section 3: Lemma 2.5 (`lemma:third-term`, `main.tex:245-247`) -/

section Lemma25

/-- Per-index χ²-tail helper for `‖P_{U^{(2)}} C^{(1)} x_j‖²`:
for any fixed `j : Fin m` and `x ≥ 0`, the probability that
`|‖P_{U^{(2)}} C^{(1)} x_j‖² - 2 k σ²| > 4 σ² (√(k x) + x)` is at most `2 exp(-x)`. -/
theorem prob_firstHalf_proj_noise_norm_sq_single_bad_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) {x : ℝ} (hx : 0 ≤ x) :
    P.real {w | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2|} ≤
      2 * Real.exp (-x) := by
  let Bad : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ) :=
    {q | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
      |‖Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))‖ ^ 2 -
        2 * (k : ℝ) * σ ^ 2|}
  have hBad : MeasurableSet Bad := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((((measurable_proj_diffVec j).norm.pow_const 2).sub measurable_const)))
  have hset_eq :
      {w | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2|} =
      {w | (topLeftProj (secondHalfData (B + C w)) k hkm, firstHalf (C w)) ∈ Bad} := by
    ext w
    simp only [Bad, Set.mem_ofPred_eq, topLeftProj_eq, toEuclideanLin_orthProjMatrix,
      ContinuousLinearMap.coe_coe]
  rw [hset_eq]
  refine prob_firstHalf_topLeftProj_le_of_fixed_subspace hk1 hkm hσ B hC hBad (by positivity) ?_
  intro U hdimU
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let T : (Fin d × Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun f ↦ Matrix.toEuclideanLin (Matrix.of fun i r ↦ f (i, r)) (diffVec m j)
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) < |‖U.starProjection v‖ ^ 2 - 2 * (k : ℝ) * σ ^ 2|}
  have hmT : Measurable T := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hcoord : (fun f : Fin d × Fin (m + 1) → ℝ ↦ (T f).ofLp i) =
        fun f ↦ f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩) := funext fun f ↦
      toEuclideanLin_diffVec (Matrix.of fun r s ↦ f (r, s)) j i
    change Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦ (T f).ofLp i)
    rw [hcoord]
    exact (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (m + 1))).sub
      (measurable_pi_apply ((i, ⟨m, by omega⟩) : Fin d × Fin (m + 1)))
  have hmS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hm_smul : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) :=
    (continuous_const_smul (√2 * σ)).measurable
  have hlaw := map_diffVec_eq_scale_stdGaussian (d := d) (σ := σ) j
  have hset_f : {f : Fin d × Fin (m + 1) → ℝ |
      (orthProjMatrix U, Matrix.of fun i r ↦ f (i, r)) ∈ Bad} = T ⁻¹' S := by
    ext f; simp [Bad, T, S, toEuclideanLin_orthProjMatrix]
  rw [hset_f]
  have hprob_eq : μ₁.real (T ⁻¹' S) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real ((fun g ↦ (√2 * σ) • g) ⁻¹' S) := by
    rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hmT hmS, hlaw,
      Measure.map_apply hm_smul hmS]
  rw [hprob_eq]
  have hsub : (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) ⁻¹' S =
      {g | 2 * √((k : ℝ) * x) + 2 * x < |‖U.starProjection g‖ ^ 2 - (k : ℝ)|} := by
    ext g
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, map_smul, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hfac : 2 * σ ^ 2 * ‖U.starProjection g‖ ^ 2 - 2 * (k : ℝ) * σ ^ 2 =
        (2 * σ ^ 2) * (‖U.starProjection g‖ ^ 2 - (k : ℝ)) := by ring
    rw [hfac, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * σ ^ 2)]
    have hlhs : 4 * σ ^ 2 * (√((k : ℝ) * x) + x) =
        (2 * σ ^ 2) * (2 * √((k : ℝ) * x) + 2 * x) := by ring
    rw [hlhs]
    exact mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 * σ ^ 2)
  rw [hsub]
  exact stdGaussian_proj_norm_sq_tail U hdimU hx

/-- Simultaneous χ²-tail helper for the projected noise norms `‖P_{U^{(2)}} C^{(1)} x_j‖²`:
for any `x ≥ 0`, the probability that any `j : Fin m` violates
`|‖P_{U^{(2)}} C^{(1)} x_j‖² - 2 k σ²| ≤ 4 σ² (√(k x) + x)` is at most `2 m exp(-x)`. -/
theorem prob_firstHalf_proj_noise_norm_sq_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {w | ∃ j : Fin m,
        4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
          |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
              (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
            2 * (k : ℝ) * σ ^ 2|} ≤
      2 * (m : ℝ) * Real.exp (-x) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  have hunion : {w | ∃ j : Fin m,
        4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
          |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
              (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
            2 * (k : ℝ) * σ ^ 2|} =
      ⋃ j : Fin m, {w | 4 * σ ^ 2 * (√((k : ℝ) * x) + x) <
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2|} := by
    ext w; simp
  rw [hunion]
  calc P.real (⋃ j : Fin m, _)
      ≤ ∑ j : Fin m, P.real _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin m, (2 * Real.exp (-x)) := Finset.sum_le_sum fun j _ ↦
        prob_firstHalf_proj_noise_norm_sq_single_bad_le hk1 hkm hσ B hC j hx
    _ = 2 * (m : ℝ) * Real.exp (-x) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Lemma 2.5** (`lemma:third-term`, `main.tex:245-247`):
assuming `n = 2m ≥ 2`, `1 ≤ k ≤ min d m`, `ln n ≤ k`, and `0 < σ`, with probability at least
`1 - 1 / (2 n²)`, simultaneously for all `j : Fin m`,
`|‖P_{U^{(2)}} C^{(1)} x_j‖² - 2 k σ²| ≤ 40 √(ln n) √k σ²`. -/
theorem lemma_third_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m)
    (hklog : Real.log ((2 * m : ℕ) : ℝ) ≤ (k : ℝ))
    {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 - 1 / (2 * ((2 * m : ℕ) : ℝ) ^ 2) ≤
      P.real {w | ∀ j : Fin m,
        |‖(topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))‖ ^ 2 -
          2 * (k : ℝ) * σ ^ 2| ≤
        40 * √(Real.log ((2 * m : ℕ) : ℝ)) * √(k : ℝ) * σ ^ 2} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ nR := by
    dsimp only [nR]; exact_mod_cast (by omega : 2 ≤ 2 * m)
  have hn_pos : 0 < nR := by linarith
  have hlog_nn : 0 ≤ Real.log nR := Real.log_nonneg (by linarith)
  set x : ℝ := 6 * Real.log nR
  have hx_nn : 0 ≤ x := by positivity
  have hbad := prob_firstHalf_proj_noise_norm_sq_bad_le hk1 hkm hσ B hC hx_nn
  have hprob_le : 2 * (m : ℝ) * Real.exp (-x) ≤ 1 / (2 * nR ^ 2) := by
    have hexp : Real.exp (-x) = (nR ^ 6)⁻¹ := by
      dsimp only [x]
      rw [show -(6 * Real.log nR) = -((6 : ℕ) * Real.log nR) by norm_num,
        Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos 6)]
    rw [hexp]
    have h2m : 2 * (m : ℝ) = nR := by dsimp only [nR]; push_cast; ring
    rw [h2m, one_div]
    have hden1 : 0 < nR ^ 6 := pow_pos hn_pos 6
    have hden2 : 0 < 2 * nR ^ 2 := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hden1, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hden2]
    have h2n3 : (2 : ℝ) ≤ nR ^ 3 := by nlinarith
    have : 2 * nR ^ 2 * nR = 2 * nR ^ 3 := by ring
    have : nR ^ 6 = nR ^ 3 * nR ^ 3 := by ring
    nlinarith [sq_nonneg nR, pow_nonneg hn_pos.le 3]
  refine probReal_ge_of_bad_compl_subset ?_ (hbad.trans hprob_le)
  intro w hw j
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt] at hw
  refine (hw j).trans ?_
  have hlog_le_sqrt : Real.log nR ≤ √(Real.log nR) * √(k : ℝ) :=
    calc Real.log nR
        = √(Real.log nR) * √(Real.log nR) := (Real.mul_self_sqrt hlog_nn).symm
      _ ≤ √(Real.log nR) * √(k : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hklog) (Real.sqrt_nonneg _)
  have hsqrt_kx : √((k : ℝ) * x) = √6 * (√(Real.log nR) * √(k : ℝ)) := by
    dsimp only [x]
    rw [show (k : ℝ) * (6 * Real.log nR) = 6 * (Real.log nR * (k : ℝ)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul hlog_nn]
  have hsqrt6 : √6 ≤ 4 := by
    have : (6 : ℝ) ≤ 4 ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4))
  have hmain : 4 * (√((k : ℝ) * x) + x) ≤ 40 * (√(Real.log nR) * √(k : ℝ)) := by
    rw [hsqrt_kx]
    have hprod_nn : 0 ≤ √(Real.log nR) * √(k : ℝ) := by positivity
    dsimp only [x]
    nlinarith
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  nlinarith

end Lemma25

/-! ### Section 4: Lemma 2.7 (`lemma:fifth-term`, `main.tex:257-260`) -/

section Lemma27

/-- Reusable per-index inner-product tail for the first half:
for `2 ≤ m` (`n = 2m ≥ 4`), `1 ≤ k ≤ min d m`, `0 < σ`, and `j : Fin m`,
`P.real {w | 3 σ ‖B^{(1)} x_j‖ √(ln n) < |⟪B^{(1)} x_j, P_{U^{(2)}} C^{(1)} x_j⟫|} ≤ 1 / (4 n²)`. -/
theorem prob_firstHalf_inner_noise_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) :
    P.real {w | 3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) <
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|} ≤
      1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2) := by
  set w₀ : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (firstHalf B) (diffVec m j)
  set nR : ℝ := ((2 * m : ℕ) : ℝ)
  have hn_ge4 : 4 ≤ 2 * m := by omega
  have hlog_pos : 0 < Real.log nR :=
    Real.log_pos (by dsimp only [nR]; exact_mod_cast (by omega : 1 < 2 * m))
  let Bad : Set (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ) :=
    {q | 3 * σ * ‖w₀‖ * √(Real.log nR) <
      |⟪w₀, Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))⟫|}
  have hm_inner : Measurable
      (fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin (m + 1)) ℝ ↦
        ⟪w₀, Matrix.toEuclideanLin q.1 (Matrix.toEuclideanLin q.2 (diffVec m j))⟫) :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_proj_diffVec j)
  have hBad : MeasurableSet Bad :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hm_inner)
  have hset_eq :
      {w | 3 * σ * ‖w₀‖ * √(Real.log nR) <
        |⟪w₀, (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|} =
      {w | (topLeftProj (secondHalfData (B + C w)) k hkm, firstHalf (C w)) ∈ Bad} := by
    ext w
    simp only [Bad, Set.mem_ofPred_eq, topLeftProj_eq, toEuclideanLin_orthProjMatrix,
      ContinuousLinearMap.coe_coe]
  rw [hset_eq]
  refine prob_firstHalf_topLeftProj_le_of_fixed_subspace hk1 hkm hσ B hC hBad (by positivity) ?_
  intro U _
  let μ₁ := Measure.pi fun _ : Fin d × Fin (m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let T : (Fin d × Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun f ↦ Matrix.toEuclideanLin (Matrix.of fun i r ↦ f (i, r)) (diffVec m j)
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {v | 3 * σ * ‖w₀‖ * √(Real.log nR) < |⟪w₀, U.starProjection v⟫|}
  have hmT : Measurable T := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hcoord : (fun f : Fin d × Fin (m + 1) → ℝ ↦ (T f).ofLp i) =
        fun f ↦ f (i, ⟨j.1, by omega⟩) - f (i, ⟨m, by omega⟩) := funext fun f ↦
      toEuclideanLin_diffVec (Matrix.of fun r s ↦ f (r, s)) j i
    change Measurable (fun f : Fin d × Fin (m + 1) → ℝ ↦ (T f).ofLp i)
    rw [hcoord]
    exact (measurable_pi_apply ((i, ⟨j.1, by omega⟩) : Fin d × Fin (m + 1))).sub
      (measurable_pi_apply ((i, ⟨m, by omega⟩) : Fin d × Fin (m + 1)))
  have hmS : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hm_smul : Measurable (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) :=
    (continuous_const_smul (√2 * σ)).measurable
  have hlaw := map_diffVec_eq_scale_stdGaussian (d := d) (σ := σ) j
  have hset_f : {f : Fin d × Fin (m + 1) → ℝ |
      (orthProjMatrix U, Matrix.of fun i r ↦ f (i, r)) ∈ Bad} = T ⁻¹' S := by
    ext f; simp [Bad, T, S, toEuclideanLin_orthProjMatrix]
  rw [hset_f]
  have hprob_eq : μ₁.real (T ⁻¹' S) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real ((fun g ↦ (√2 * σ) • g) ⁻¹' S) := by
    rw [Measure.real_def, Measure.real_def, ← Measure.map_apply hmT hmS, hlaw,
      Measure.map_apply hm_smul hmS]
  rw [hprob_eq]
  have hsub : (fun g : EuclideanSpace ℝ (Fin d) ↦ (√2 * σ) • g) ⁻¹' S =
      {g | ((3 / √2) * √(Real.log nR)) * ‖w₀‖ < |⟪w₀, U.starProjection g⟫|} := by
    ext g
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, map_smul, inner_smul_right, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < √2 * σ)]
    have hscale : 3 * σ * ‖w₀‖ * √(Real.log nR) =
        (√2 * σ) * (((3 / √2) * √(Real.log nR)) * ‖w₀‖) := by
      have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      field_simp [hs2]
    rw [hscale]
    exact mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < √2 * σ)
  rw [hsub]
  exact (stdGaussian_inner_proj_tail U w₀ (by positivity)).trans
    (mills_three_div_sqrt_two_le hn_ge4)

/-- Simultaneous union bound over `j : Fin m` of the Lemma 2.7 inner-product tail:
for `2 ≤ m` (`n = 2m ≥ 4`), failure probability across all `j : Fin m` is at most `1 / (8 n)`. -/
theorem prob_firstHalf_inner_noise_any_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {w | ∃ j : Fin m, 3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) <
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|} ≤
      1 / (8 * ((2 * m : ℕ) : ℝ)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  have hunion : {w | ∃ j : Fin m, 3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) <
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|} =
      ⋃ j : Fin m, {w | 3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ)) <
        |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫|} := by
    ext w; simp
  rw [hunion]
  calc P.real (⋃ j : Fin m, _)
      ≤ ∑ j : Fin m, P.real _ := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin m, (1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun j _ ↦ prob_firstHalf_inner_noise_bad_le hm hk1 hkm hσ B hC j
    _ = (m : ℝ) * (1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = 1 / (8 * ((2 * m : ℕ) : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        push_cast; field_simp [hm_pos.ne']; ring

/-- **Lemma 2.7** (`lemma:fifth-term`, `main.tex:257-260`):
for all even `n = 2m ≥ 4`, `1 ≤ k ≤ min d m`, `0 < σ`, and every `j : Fin m`, with probability at
least `1 - 1 / (4 n²)`,
`|⟪B^{(1)} x_j, P_{U^{(2)}} C^{(1)} x_j⟫| ≤ 3 σ ‖B^{(1)} x_j‖ √(ln n)`. -/
theorem lemma_fifth_term {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ min d m) {σ : ℝ} (hσ : 0 < σ)
    (B : Matrix (Fin d) (Fin (2 * m + 1)) ℝ)
    {C : Ω → Matrix (Fin d) (Fin (2 * m + 1)) ℝ}
    (hC : HasLaw (fun w (p : Fin d × Fin (2 * m + 1)) ↦ C w p.1 p.2)
      (Measure.pi fun _ : Fin d × Fin (2 * m + 1) ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (j : Fin m) :
    1 - 1 / (4 * ((2 * m : ℕ) : ℝ) ^ 2) ≤
      P.real {w | |⟪Matrix.toEuclideanLin (firstHalf B) (diffVec m j),
          (topLeftSingularSubspace (secondHalfData (B + C w)) k hkm).starProjection
            (Matrix.toEuclideanLin (firstHalf (C w)) (diffVec m j))⟫| ≤
        3 * σ * ‖Matrix.toEuclideanLin (firstHalf B) (diffVec m j)‖ *
          √(Real.log ((2 * m : ℕ) : ℝ))} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_noise hC
  refine probReal_ge_of_bad_compl_subset ?_ (prob_firstHalf_inner_noise_bad_le hm hk1 hkm hσ B hC j)
  intro w hw
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw
  exact hw

end Lemma27

end Papers.arxiv_2604_03831
