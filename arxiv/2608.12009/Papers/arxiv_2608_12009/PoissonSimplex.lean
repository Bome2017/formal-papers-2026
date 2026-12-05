/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhan Jin, Shengze Xu, Binghui Xie,
   Kaiwen Zhou, Fan Jia, James Cheng, Tieyong Zeng, "Adaptive Bregman Proximal Stochastic
   Gradient with a Stabilized Barzilai--Borwein Step Size", arXiv:2608.12009,
   https://arxiv.org/abs/2608.12009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12009.EntropySimplex
public import Papers.arxiv_2608_12009.ConvexConvergence
public import Papers.arxiv_2608_12009.NonconvexConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 4.2: Simplex-Constrained Poisson Inverse Problem and Non-Euclidean Witness

Formalizes the simplex-constrained Poisson inverse problem (`\eqref{simplex-poisson}`,
`sections/04_experiment.tex:70-85`) on `L1Space d` with the `ℓ₁ / ℓ_∞` dual geometry, the
negative-entropy Bregman kernel `negEntropy`, and the simplex indicator `simplexIndicator d`:

- Linear-prediction Poisson loss `poissonScalarLoss b u = u - b * Real.log u`, dual dictionary
  atom functionals `poissonAtomDual`, composite component loss `poissonComp`, and the open
  positive prediction cone `poissonOpenCone`.
- Smoothness (`ContDiffOn ℝ 2`), Fréchet derivatives, convexity, the exact component Lipschitz
  constant `M = (bMax / pMin ^ 2) * aMax ^ 2`, the convex self-bounding inequality, and relative
  smoothness/convexity (`0`-weak convexity) with respect to `negEntropy`.
- Closed-form entropic mirror / softmax updates along Ada-BPSG trajectories and exact equivalence
  with Algorithm 2 (`adaBpsgScalarRun`) via a global `C¹` extension `poissonScalarSmoothExt`.
- A concrete, genuinely non-Euclidean (`L1Space 2`) joint non-vacuity witness satisfying every
  hypothesis of `IsAdaBpsgCommon`, `IsAdaBpsgConvex`, Theorem 1 (`theorem_1_ergodic_rate`),
  Theorem 3 (`theorem_3_nonconvex_residual`), and Algorithm 2 (`adaBpsgScalarRun_equiv`).

## Main declarations

- Linear-prediction Poisson loss & cone: `poissonScalarLoss`, `poissonAtomDual`,
  `poissonAtomDual_apply`, `poissonAtomDual_basisVec`, `norm_poissonAtomDual`, `poissonComp`,
  `poissonOpenCone`, `isOpen_poissonOpenCone`, `convex_poissonOpenCone`,
  `simplexSet_subset_poissonOpenCone`, `pMin_le_poissonAtomDual_of_mem_simplexSet`.
- Calculus, Lipschitz, self-bounding, and relative smoothness: `hasDerivAt_poissonScalarLoss`,
  `contDiffOn_poissonScalarLoss`, `convexOn_poissonScalarLoss`, `hasFDerivAt_poissonComp`,
  `fderiv_poissonComp`, `contDiffOn_poissonComp`, `convexOn_poissonComp`, `poissonComp_fderiv_lip`,
  `poissonComp_self_bound`, `poisson_isSmoothAdaptableOn`.
- Closed-form softmax trajectory & Algorithm 2 equivalence: `poisson_adaBpsgRun_mem_simplexPosSet`,
  `poisson_adaBpsg_step_softmax`, `poissonScalarSmoothExt`, `poisson_scalar_equiv`,
  `poisson_scalar_equiv_smoothExt`.
- Concrete `L1Space 2` joint non-vacuity witness: `poissonWitnessA`, `poissonWitnessB`,
  `poissonWitnessF`, `poissonWitness_isMinOn`, `poissonWitnessStart`,
  `poissonWitnessStart_props`, `poissonWitness_isAdaBpsgCommon`,
  `poissonWitness_isAdaBpsgConvex`, `poisson_witness_theorem_1`, `poisson_witness_theorem_3`,
  `poisson_witness_joint`.

## Source correspondence

- `sections/04_experiment.tex` (, `\eqref{simplex-poisson}`, lines 70–85):
  Poisson inverse problem on the probability simplex, entropic mirror softmax update, lower
  prediction bound `pMin`, component gradient bound `M`, finite relative smoothness `Lbar`, and
  Algorithm 2 scalar-table equivalence.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_12009

/-! ### Linear-prediction Poisson loss and open positive prediction cone -/

section PoissonLossAndCone

/-- Scalar Poisson generalized Kullback--Leibler loss `Ψ_b(u) = u - b * log u`
(`\eqref{simplex-poisson}`, `sections/04_experiment.tex:72-78`). -/
def poissonScalarLoss (b u : ℝ) : ℝ :=
  u - b * Real.log u

/-- Definitional unfolding of `poissonScalarLoss`. -/
theorem poissonScalarLoss_def (b u : ℝ) :
    poissonScalarLoss b u = u - b * Real.log u :=
  (rfl)

/-- Continuous linear functional `x ↦ ⟨a, x⟩ = ∑ j, a j * x j` on `L1Space d` associated with
dictionary atom `a : Fin d → ℝ` (`sections/04_experiment.tex:72-84`). -/
def poissonAtomDual {d : ℕ} (a : Fin d → ℝ) : StrongDual ℝ (L1Space d) :=
  ∑ j : Fin d, a j • PiLp.proj 1 (fun _ : Fin d ↦ ℝ) j

/-- Definitional unfolding of `poissonAtomDual`. -/
theorem poissonAtomDual_def {d : ℕ} (a : Fin d → ℝ) :
    poissonAtomDual a = ∑ j : Fin d, a j • PiLp.proj 1 (fun _ : Fin d ↦ ℝ) j :=
  (rfl)

@[simp]
theorem poissonAtomDual_apply {d : ℕ} (a : Fin d → ℝ) (x : L1Space d) :
    poissonAtomDual a x = ∑ j : Fin d, a j * x j := by
  simp [poissonAtomDual_def, smul_apply, PiLp.proj_apply, smul_eq_mul]

/-- Evaluation of `poissonAtomDual a` on the `j`-th standard basis vector `basisVec j`. -/
theorem poissonAtomDual_basisVec {d : ℕ} (a : Fin d → ℝ) (j : Fin d) :
    poissonAtomDual a (basisVec j) = a j := by
  rw [poissonAtomDual_apply]
  simp

/-- Dual `ℓ_∞` norm formula `‖poissonAtomDual a‖ = ⨆ j, |a j|` (`sections/03_theory.tex:43`,
`sections/04_experiment.tex:84`). -/
theorem norm_poissonAtomDual {d : ℕ} (a : Fin d → ℝ) :
    ‖poissonAtomDual a‖ = ⨆ j : Fin d, |a j| := by
  rw [strongDual_l1_norm_eq_ciSup]
  simp_rw [← basisVec_def, poissonAtomDual_basisVec]

/-- Dual-norm bound `‖poissonAtomDual a‖ ≤ C` (`0 ≤ C`) in terms of coordinate bounds
`|a j| ≤ C`. -/
theorem norm_poissonAtomDual_le_iff {d : ℕ} (a : Fin d → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ‖poissonAtomDual a‖ ≤ C ↔ ∀ j : Fin d, |a j| ≤ C := by
  rw [strongDual_l1_opNorm_le_iff _ hC]
  simp_rw [poissonAtomDual_basisVec]

/-- Component Poisson loss `f_i(x) = Ψ_b(⟨a, x⟩)` on `L1Space d`
(`\eqref{simplex-poisson}`, `sections/04_experiment.tex:72-78`). -/
def poissonComp {d : ℕ} (a : Fin d → ℝ) (b : ℝ) (x : L1Space d) : ℝ :=
  poissonScalarLoss b (poissonAtomDual a x)

/-- Definitional unfolding of `poissonComp`. -/
theorem poissonComp_def {d : ℕ} (a : Fin d → ℝ) (b : ℝ) (x : L1Space d) :
    poissonComp a b x = poissonScalarLoss b (poissonAtomDual a x) :=
  (rfl)

/-- Open positive prediction cone `X = {x ∈ L1Space d | ∀ i, 0 < ⟨a_i, x⟩}` on which every
Poisson component loss is smooth. -/
def poissonOpenCone {n d : ℕ} (a : Fin n → Fin d → ℝ) : Set (L1Space d) :=
  {x | ∀ i : Fin n, 0 < poissonAtomDual (a i) x}

@[simp]
theorem mem_poissonOpenCone_iff {n d : ℕ} {a : Fin n → Fin d → ℝ} {x : L1Space d} :
    x ∈ poissonOpenCone a ↔ ∀ i : Fin n, 0 < poissonAtomDual (a i) x :=
  Iff.rfl

/-- `poissonOpenCone a` is open in `L1Space d`. -/
theorem isOpen_poissonOpenCone {n d : ℕ} (a : Fin n → Fin d → ℝ) :
    IsOpen (poissonOpenCone a) := by
  have hset : poissonOpenCone a = ⋂ i : Fin n, (poissonAtomDual (a i)) ⁻¹' Set.Ioi 0 := by
    ext x
    simp
  rw [hset]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (poissonAtomDual (a i)).continuous

/-- `poissonOpenCone a` is convex in `L1Space d`. -/
theorem convex_poissonOpenCone {n d : ℕ} (a : Fin n → Fin d → ℝ) :
    Convex ℝ (poissonOpenCone a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
  rw [mem_poissonOpenCone_iff] at hx hy
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · have hc₂_pos : 0 < c₂ := by linarith
    simpa using mul_pos hc₂_pos (hy i)
  · have h1 : 0 < c₁ * poissonAtomDual (a i) x := mul_pos hc₁_pos (hx i)
    have h2 : 0 ≤ c₂ * poissonAtomDual (a i) y := mul_nonneg hc₂ (hy i).le
    linarith

/-- Lower prediction bound on `simplexSet d` (`sections/04_experiment.tex:84`): if `pMin ≤ a i j`
for all `i, j`, then `pMin ≤ ⟨a_i, x⟩` for every `x ∈ simplexSet d`. -/
theorem pMin_le_poissonAtomDual_of_mem_simplexSet {n d : ℕ} {a : Fin n → Fin d → ℝ}
    {pMin : ℝ} (ha : ∀ i j, pMin ≤ a i j) {x : L1Space d} (hx : x ∈ simplexSet d) (i : Fin n) :
    pMin ≤ poissonAtomDual (a i) x := by
  rw [mem_simplexSet_iff] at hx
  rw [poissonAtomDual_apply]
  calc pMin = pMin * ∑ j : Fin d, x j := by rw [hx.2, mul_one]
    _ = ∑ j : Fin d, pMin * x j := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin d, a i j * x j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (ha i j) (hx.1 j)

/-- Whenever all atom entries satisfy `0 < a i j`, `simplexSet d ⊆ poissonOpenCone a`. -/
theorem simplexSet_subset_poissonOpenCone {n d : ℕ} {a : Fin n → Fin d → ℝ}
    (ha : ∀ i j, 0 < a i j) :
    simplexSet d ⊆ poissonOpenCone a := by
  intro x hx i
  rw [mem_simplexSet_iff] at hx
  have hpos_j : ∃ j₀ : Fin d, 0 < x j₀ := by
    by_contra h
    push Not at h
    have hsum : ∑ j : Fin d, x j ≤ 0 := Finset.sum_nonpos fun j _ ↦ h j
    linarith [hx.2]
  obtain ⟨j₀, hj₀⟩ := hpos_j
  rw [poissonAtomDual_apply]
  have hterm_pos : 0 < a i j₀ * x j₀ := mul_pos (ha i j₀) hj₀
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ a i j * x j :=
    fun j _ ↦ mul_nonneg (ha i j).le (hx.1 j)
  have hle : a i j₀ * x j₀ ≤ ∑ j : Fin d, a i j * x j :=
    Finset.single_le_sum hterm_nn (Finset.mem_univ j₀)
  linarith

/-- Whenever `0 < d` and `∀ i j, 0 < a i j`, `poissonOpenCone a` is nonempty (witnessed by
`simplexUniform d`). -/
theorem nonempty_poissonOpenCone {n d : ℕ} (hd : 0 < d) {a : Fin n → Fin d → ℝ}
    (ha : ∀ i j, 0 < a i j) :
    (poissonOpenCone a).Nonempty :=
  ⟨simplexUniform d,
    simplexSet_subset_poissonOpenCone ha
      (simplexPosSet_subset_simplexSet d (simplexUniform_mem_simplexPosSet hd))⟩

end PoissonLossAndCone

/-! ### Smoothness, derivatives, convexity, Lipschitz constant `M`, and relative smoothness -/

section PoissonSmoothnessAndBounds

/-- Derivative of `poissonScalarLoss b` at any nonzero `u : ℝ`: `(1 - b / u)`. -/
theorem hasDerivAt_poissonScalarLoss {b u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (poissonScalarLoss b) (1 - b / u) u := by
  have hsub := (hasDerivAt_id u).sub ((Real.hasDerivAt_log hu).const_mul b)
  have hfun : (id - fun y : ℝ ↦ b * Real.log y) = poissonScalarLoss b := by
    ext y
    simp [poissonScalarLoss_def]
  rw [hfun, ← div_eq_mul_inv] at hsub
  exact hsub

/-- `poissonScalarLoss b` is differentiable at every nonzero `u : ℝ`. -/
theorem differentiableAt_poissonScalarLoss {b u : ℝ} (hu : u ≠ 0) :
    DifferentiableAt ℝ (poissonScalarLoss b) u :=
  (hasDerivAt_poissonScalarLoss hu).differentiableAt

/-- Exact value of `deriv (poissonScalarLoss b) u` for `u ≠ 0`. -/
theorem deriv_poissonScalarLoss {b u : ℝ} (hu : u ≠ 0) :
    deriv (poissonScalarLoss b) u = 1 - b / u :=
  (hasDerivAt_poissonScalarLoss hu).deriv

/-- `poissonScalarLoss b` is `C^m` (`m : WithTop ℕ∞`) on `{u : ℝ | 0 < u}`. -/
theorem contDiffOn_poissonScalarLoss {m : WithTop ℕ∞} (b : ℝ) :
    ContDiffOn ℝ m (poissonScalarLoss b) (Set.Ioi 0) := by
  have hne : ∀ u ∈ Set.Ioi (0 : ℝ), u ≠ 0 := fun _ hu ↦ ne_of_gt hu
  exact contDiffOn_id.sub (contDiffOn_const.mul (Real.contDiffOn_log.mono hne))

/-- Convexity of `poissonScalarLoss b` on `Set.Ioi 0` when `0 ≤ b`
(`sections/04_experiment.tex:84`). -/
theorem convexOn_poissonScalarLoss {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ (Set.Ioi 0) (poissonScalarLoss b) := by
  have hneglog : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ -Real.log u) := by
    refine ⟨convex_Ioi 0, fun u hu v hv c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    rw [Set.mem_Ioi] at hu hv
    have hw : 0 < c₁ * u + c₂ * v := by
      rcases hc₁.eq_or_lt with rfl | hc₁p
      · have hc₂p : 0 < c₂ := by linarith
        simpa using mul_pos hc₂p hv
      · linarith [mul_pos hc₁p hu, mul_nonneg hc₂ hv.le]
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu hw)) hc₁
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv hw)) hc₂
    rw [Real.log_div hu.ne' hw.ne'] at h1
    rw [Real.log_div hv.ne' hw.ne'] at h2
    have hrhs : c₁ * (u / (c₁ * u + c₂ * v) - 1) + c₂ * (v / (c₁ * u + c₂ * v) - 1) = 0 := by
      calc c₁ * (u / (c₁ * u + c₂ * v) - 1) + c₂ * (v / (c₁ * u + c₂ * v) - 1)
          = (c₁ * u + c₂ * v) / (c₁ * u + c₂ * v) - (c₁ + c₂) := by ring
        _ = 1 - 1 := by rw [div_self hw.ne', hsum]
        _ = 0 := sub_self 1
    have hlin :
        c₁ * (Real.log u - Real.log (c₁ * u + c₂ * v)) +
            c₂ * (Real.log v - Real.log (c₁ * u + c₂ * v)) =
          c₁ * Real.log u + c₂ * Real.log v - (c₁ + c₂) * Real.log (c₁ * u + c₂ * v) := by
      ring
    rw [hsum, one_mul] at hlin
    simp only [smul_eq_mul]
    linarith
  have hsum : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun u : ℝ ↦ u + b * (-Real.log u)) :=
    (convexOn_id (convex_Ioi 0)).add (hneglog.smul hb)
  refine hsum.congr fun u _ ↦ ?_
  rw [poissonScalarLoss_def]
  ring

/-- Fréchet derivative of `poissonComp a b` at any `x` with `poissonAtomDual a x ≠ 0`. -/
theorem hasFDerivAt_poissonComp {d : ℕ} (a : Fin d → ℝ) (b : ℝ) {x : L1Space d}
    (hx : poissonAtomDual a x ≠ 0) :
    HasFDerivAt (poissonComp a b) ((1 - b / poissonAtomDual a x) • poissonAtomDual a) x :=
  (hasDerivAt_poissonScalarLoss hx).comp_hasFDerivAt x (poissonAtomDual a).hasFDerivAt

/-- `fderiv ℝ (poissonComp a b) x = (1 - b / ⟨a, x⟩) • poissonAtomDual a` when `⟨a, x⟩ ≠ 0`. -/
theorem fderiv_poissonComp {d : ℕ} (a : Fin d → ℝ) (b : ℝ) {x : L1Space d}
    (hx : poissonAtomDual a x ≠ 0) :
    fderiv ℝ (poissonComp a b) x = (1 - b / poissonAtomDual a x) • poissonAtomDual a :=
  (hasFDerivAt_poissonComp a b hx).fderiv

/-- `poissonComp a b` is Fréchet differentiable at every `x` with `⟨a, x⟩ ≠ 0`. -/
theorem differentiableAt_poissonComp {d : ℕ} (a : Fin d → ℝ) (b : ℝ) {x : L1Space d}
    (hx : poissonAtomDual a x ≠ 0) :
    DifferentiableAt ℝ (poissonComp a b) x :=
  (hasFDerivAt_poissonComp a b hx).differentiableAt

/-- Each component `poissonComp (a i) (bVec i)` is `C^m` (in particular `C²`) on
`poissonOpenCone a`. -/
theorem contDiffOn_poissonComp {n d : ℕ} {m : WithTop ℕ∞} (a : Fin n → Fin d → ℝ)
    (bVec : Fin n → ℝ) (i : Fin n) :
    ContDiffOn ℝ m (poissonComp (a i) (bVec i)) (poissonOpenCone a) :=
  (contDiffOn_poissonScalarLoss (bVec i)).comp (poissonAtomDual (a i)).contDiff.contDiffOn
    fun _ hx ↦ hx i

/-- `fderiv ℝ (poissonComp (a i) (bVec i))` is continuous on `poissonOpenCone a`. -/
theorem continuousOn_fderiv_poissonComp {n d : ℕ} (a : Fin n → Fin d → ℝ) (bVec : Fin n → ℝ)
    (i : Fin n) :
    ContinuousOn (fderiv ℝ (poissonComp (a i) (bVec i))) (poissonOpenCone a) := by
  have hcongr :
      EqOn (fderiv ℝ (poissonComp (a i) (bVec i)))
        (fun x : L1Space d ↦ (1 - bVec i / poissonAtomDual (a i) x) • poissonAtomDual (a i))
        (poissonOpenCone a) :=
    fun x hx ↦ fderiv_poissonComp (a i) (bVec i) (hx i).ne'
  refine ContinuousOn.congr ?_ hcongr
  have hcoeff : ContinuousOn (fun x : L1Space d ↦ 1 - bVec i / poissonAtomDual (a i) x)
      (poissonOpenCone a) :=
    continuousOn_const.sub
      (continuousOn_const.div (poissonAtomDual (a i)).continuous.continuousOn
        fun x hx ↦ (hx i).ne')
  exact hcoeff.smul continuousOn_const

/-- Convexity of `poissonComp a b` on `{x : L1Space d | 0 < poissonAtomDual a x}` whenever
`0 ≤ b` (`sections/04_experiment.tex:78`). -/
theorem convexOn_poissonComp {d : ℕ} (a : Fin d → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ {x : L1Space d | 0 < poissonAtomDual a x} (poissonComp a b) := by
  have hconv_set : Convex ℝ {x : L1Space d | 0 < poissonAtomDual a x} := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases hc₁.eq_or_lt with rfl | hc₁p
    · have hc₂p : 0 < c₂ := by linarith
      simpa using mul_pos hc₂p hy
    · linarith [mul_pos hc₁p hx, mul_nonneg hc₂ hy.le]
  refine ⟨hconv_set, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hx hy
  simp only [poissonComp_def, smul_eq_mul, map_add, map_smul]
  exact (convexOn_poissonScalarLoss hb).2 hx hy hc₁ hc₂ hsum

/-- **Exact component-gradient Lipschitz bound on the simplex (`sections/04_experiment.tex:84`)**:
with `M = (bMax / pMin ^ 2) * aMax ^ 2`, every component gradient `∇f_i` is `M`-Lipschitz on
`simplexSet d`. -/
theorem poissonComp_fderiv_lip {n d : ℕ} {a : Fin n → Fin d → ℝ} {bVec : Fin n → ℝ}
    {pMin bMax aMax : ℝ} (hpMin : 0 < pMin) (ha_min : ∀ i j, pMin ≤ a i j)
    (hb_nonneg : ∀ i, 0 ≤ bVec i) (hb_max : ∀ i, bVec i ≤ bMax)
    (ha_max : ∀ i, ‖poissonAtomDual (a i)‖ ≤ aMax) :
    let M : ℝ := (bMax / pMin ^ 2) * aMax ^ 2
    ∀ i : Fin n, ∀ x ∈ simplexSet d, ∀ y ∈ simplexSet d,
      ‖fderiv ℝ (poissonComp (a i) (bVec i)) x -
          fderiv ℝ (poissonComp (a i) (bVec i)) y‖ ≤ M * ‖x - y‖ := by
  dsimp only
  intro i x hx y hy
  set u : ℝ := poissonAtomDual (a i) x
  set v : ℝ := poissonAtomDual (a i) y
  have hu_ge : pMin ≤ u := pMin_le_poissonAtomDual_of_mem_simplexSet ha_min hx i
  have hv_ge : pMin ≤ v := pMin_le_poissonAtomDual_of_mem_simplexSet ha_min hy i
  have hu_pos : 0 < u := lt_of_lt_of_le hpMin hu_ge
  have hv_pos : 0 < v := lt_of_lt_of_le hpMin hv_ge
  rw [fderiv_poissonComp (a i) (bVec i) hu_pos.ne',
    fderiv_poissonComp (a i) (bVec i) hv_pos.ne', ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hscalar : (1 - bVec i / u) - (1 - bVec i / v) = bVec i * (u - v) / (u * v) := by
    field_simp [hu_pos.ne', hv_pos.ne']
    ring
  have habs_sc : |(1 - bVec i / u) - (1 - bVec i / v)| =
      (bVec i / (u * v)) * |u - v| := by
    rw [hscalar, abs_div, abs_mul, abs_of_nonneg (hb_nonneg i),
      abs_of_pos (mul_pos hu_pos hv_pos)]
    ring
  have huv_lip : |u - v| ≤ ‖poissonAtomDual (a i)‖ * ‖x - y‖ := by
    have heq : u - v = poissonAtomDual (a i) (x - y) := (map_sub (poissonAtomDual (a i)) x y).symm
    rw [heq, ← Real.norm_eq_abs]
    exact (poissonAtomDual (a i)).le_opNorm (x - y)
  have hb_ratio : bVec i / (u * v) ≤ bMax / pMin ^ 2 := by
    have huv_ge : pMin ^ 2 ≤ u * v := by
      have h1 : pMin * pMin ≤ u * v := mul_le_mul hu_ge hv_ge hpMin.le hu_pos.le
      simpa [sq] using h1
    have h1 : bVec i / (u * v) ≤ bVec i / pMin ^ 2 :=
      div_le_div_of_nonneg_left (hb_nonneg i) (sq_pos_of_pos hpMin) huv_ge
    have h2 : bVec i / pMin ^ 2 ≤ bMax / pMin ^ 2 :=
      div_le_div_of_nonneg_right (hb_max i) (sq_nonneg pMin)
    exact h1.trans h2
  have ha_sq : ‖poissonAtomDual (a i)‖ ^ 2 ≤ aMax ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ha_max i) 2
  have hnorm_le :
      |(1 - bVec i / u) - (1 - bVec i / v)| * ‖poissonAtomDual (a i)‖ ≤
        (bVec i / (u * v)) * ‖poissonAtomDual (a i)‖ ^ 2 * ‖x - y‖ := by
    rw [habs_sc]
    have hmul := mul_le_mul_of_nonneg_left huv_lip
      (div_nonneg (hb_nonneg i) (mul_pos hu_pos hv_pos).le)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg (poissonAtomDual (a i)))
    refine hmul2.trans_eq ?_
    ring
  have hconst_le : (bVec i / (u * v)) * ‖poissonAtomDual (a i)‖ ^ 2 ≤
      (bMax / pMin ^ 2) * aMax ^ 2 :=
    mul_le_mul hb_ratio ha_sq (sq_nonneg _)
      (div_nonneg (hb_nonneg i) (mul_pos hu_pos hv_pos).le |>.trans hb_ratio)
  exact hnorm_le.trans (mul_le_mul_of_nonneg_right hconst_le (norm_nonneg _))

private lemma one_sub_sq_le_two_mul_kl_scalar {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 - r) ^ 2 ≤ 2 * (r - 1 - Real.log r) := by
  let g : ℝ → ℝ := fun t ↦ 2 * (t - 1 - Real.log t) - (1 - t) ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc r 1,
      HasDerivWithinAt g (-2 * (1 - t) ^ 2 / t) (Set.Icc r 1) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hr0 ht.1
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1 - Real.log s)) (2 * (1 - t⁻¹)) t := by
      simpa using
        (((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht_pos.ne')).const_mul 2
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
      ((hasDerivAt_id t).const_sub 1).pow 2
    have hd : HasDerivAt g (-2 * (1 - t) ^ 2 / t) t := by
      convert h1.sub h2 using 1
      field_simp [ht_pos.ne']
      ring
    exact hd.hasDerivWithinAt
  have hanti : AntitoneOn g (Set.Icc r 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc r 1)
      (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le hr0 (interior_subset ht).1
    have hnum : -2 * (1 - t) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (1 - t)]
    exact div_nonpos_of_nonpos_of_nonneg hnum ht_pos.le
  have hge := hanti ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
  dsimp only [g] at hge
  simp only [sub_self, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at hge
  linarith

private lemma one_sub_inv_sq_le_two_mul_kl_scalar {r : ℝ} (hr1 : 1 ≤ r) :
    (1 - r⁻¹) ^ 2 ≤ 2 * (r - 1 - Real.log r) := by
  let h : ℝ → ℝ := fun t ↦ 2 * (t - 1 - Real.log t) - (1 - t⁻¹) ^ 2
  have hh_deriv : ∀ t ∈ Set.Icc 1 r,
      HasDerivWithinAt h (2 * (1 - t⁻¹) * (1 - (t ^ 2)⁻¹)) (Set.Icc 1 r) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1 - Real.log s)) (2 * (1 - t⁻¹)) t := by
      simpa using
        (((hasDerivAt_id t).sub_const 1).sub (Real.hasDerivAt_log ht_pos.ne')).const_mul 2
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 - s⁻¹) (-( -(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv ht_pos.ne').const_sub 1
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s⁻¹) ^ 2) (2 * (1 - t⁻¹) ^ 1 * (- -(t ^ 2)⁻¹)) t :=
      hinv.pow 2
    have hd : HasDerivAt h (2 * (1 - t⁻¹) * (1 - (t ^ 2)⁻¹)) t := by
      convert h1.sub h2 using 1
      ring
    exact hd.hasDerivWithinAt
  have hmono : MonotoneOn h (Set.Icc 1 r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 r)
      (fun t ht ↦ (hh_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (interior_subset ht).1
    have h1 : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1)
    have h2 : 0 ≤ 1 - (t ^ 2)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ ht1))
    positivity
  have hle := hmono ⟨le_rfl, hr1⟩ ⟨hr1, le_rfl⟩ hr1
  dsimp only [h] at hle
  simp only [sub_self, Real.log_one, mul_zero, inv_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hle
  linarith

private lemma inv_sub_inv_sq_le_two_div_pMin_sq {pMin u v : ℝ} (hpMin : 0 < pMin)
    (hu : pMin ≤ u) (hv : pMin ≤ v) :
    (u⁻¹ - v⁻¹) ^ 2 ≤ (2 / pMin ^ 2) * (u / v - 1 - Real.log (u / v)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le hpMin hu
  have hv_pos : 0 < v := lt_of_lt_of_le hpMin hv
  set r : ℝ := u / v
  have hr_pos : 0 < r := div_pos hu_pos hv_pos
  rcases le_or_gt u v with huv | hvu
  · have hr1 : r ≤ 1 := (div_le_one hv_pos).mpr huv
    have hkl := one_sub_sq_le_two_mul_kl_scalar hr_pos hr1
    have hid : (u⁻¹ - v⁻¹) ^ 2 = (1 - r) ^ 2 / u ^ 2 := by
      dsimp only [r]
      field_simp [hu_pos.ne', hv_pos.ne']
    have hu_sq : pMin ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hpMin.le hu 2
    have hdiv : (1 - r) ^ 2 / u ^ 2 ≤ (1 - r) ^ 2 / pMin ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpMin) hu_sq
    have hmul := div_le_div_of_nonneg_right hkl (sq_nonneg pMin)
    rw [hid]
    refine hdiv.trans (hmul.trans_eq ?_)
    ring
  · have hr1 : 1 ≤ r := (one_le_div hv_pos).mpr hvu.le
    have hkl := one_sub_inv_sq_le_two_mul_kl_scalar hr1
    have hid : (u⁻¹ - v⁻¹) ^ 2 = (1 - r⁻¹) ^ 2 / v ^ 2 := by
      dsimp only [r]
      field_simp [hu_pos.ne', hv_pos.ne']
      ring
    have hv_sq : pMin ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hpMin.le hv 2
    have hdiv : (1 - r⁻¹) ^ 2 / v ^ 2 ≤ (1 - r⁻¹) ^ 2 / pMin ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpMin) hv_sq
    have hmul := div_le_div_of_nonneg_right hkl (sq_nonneg pMin)
    rw [hid]
    refine hdiv.trans (hmul.trans_eq ?_)
    ring

/-- **Convex self-bounding inequality ( Item 6) on the simplex**:
`‖∇f_i(x) - ∇f_i(y)‖_*^2 ≤ 2 M (f_i(x) - f_i(y) - ⟨∇f_i(y), x - y⟩)` for
`M = (bMax / pMin^2) aMax^2`. -/
theorem poissonComp_self_bound {n d : ℕ} {a : Fin n → Fin d → ℝ} {bVec : Fin n → ℝ}
    {pMin bMax aMax : ℝ} (hpMin : 0 < pMin) (ha_min : ∀ i j, pMin ≤ a i j)
    (hb_nonneg : ∀ i, 0 ≤ bVec i) (hb_max : ∀ i, bVec i ≤ bMax)
    (ha_max : ∀ i, ‖poissonAtomDual (a i)‖ ≤ aMax) :
    let M : ℝ := (bMax / pMin ^ 2) * aMax ^ 2
    ∀ i : Fin n, ∀ x ∈ simplexSet d, ∀ y ∈ simplexSet d,
      ‖fderiv ℝ (poissonComp (a i) (bVec i)) x -
          fderiv ℝ (poissonComp (a i) (bVec i)) y‖ ^ 2 ≤
        2 * M *
          (poissonComp (a i) (bVec i) x - poissonComp (a i) (bVec i) y -
            fderiv ℝ (poissonComp (a i) (bVec i)) y (x - y)) := by
  dsimp only
  intro i x hx y hy
  set u : ℝ := poissonAtomDual (a i) x
  set v : ℝ := poissonAtomDual (a i) y
  have hu_ge : pMin ≤ u := pMin_le_poissonAtomDual_of_mem_simplexSet ha_min hx i
  have hv_ge : pMin ≤ v := pMin_le_poissonAtomDual_of_mem_simplexSet ha_min hy i
  have hu_pos : 0 < u := lt_of_lt_of_le hpMin hu_ge
  have hv_pos : 0 < v := lt_of_lt_of_le hpMin hv_ge
  rw [fderiv_poissonComp (a i) (bVec i) hu_pos.ne',
    fderiv_poissonComp (a i) (bVec i) hv_pos.ne', ← sub_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hlhs :
      ((1 - bVec i / u) - (1 - bVec i / v)) ^ 2 * ‖poissonAtomDual (a i)‖ ^ 2 =
        bVec i ^ 2 * ‖poissonAtomDual (a i)‖ ^ 2 * (u⁻¹ - v⁻¹) ^ 2 := by
    have hdiff : (1 - bVec i / u) - (1 - bVec i / v) = -(bVec i * (u⁻¹ - v⁻¹)) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hdiff]
    ring
  have hrhs :
      poissonComp (a i) (bVec i) x - poissonComp (a i) (bVec i) y -
          ((1 - bVec i / v) • poissonAtomDual (a i)) (x - y) =
        bVec i * (u / v - 1 - Real.log (u / v)) := by
    simp only [poissonComp_def, poissonScalarLoss_def, smul_apply, smul_eq_mul, map_sub]
    rw [show poissonAtomDual (a i) x = u from rfl, show poissonAtomDual (a i) y = v from rfl,
      Real.log_div hu_pos.ne' hv_pos.ne']
    field_simp [hv_pos.ne']
    ring
  rw [show poissonAtomDual (a i) x = u from rfl, show poissonAtomDual (a i) y = v from rfl,
    hlhs, hrhs]
  have h1d := inv_sub_inv_sq_le_two_div_pMin_sq hpMin hu_ge hv_ge
  have hbMax_nn : 0 ≤ bMax := (hb_nonneg i).trans (hb_max i)
  have ha_sq : ‖poissonAtomDual (a i)‖ ^ 2 ≤ aMax ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ha_max i) 2
  have hcoef : bVec i ^ 2 * ‖poissonAtomDual (a i)‖ ^ 2 ≤ bVec i * (bMax * aMax ^ 2) := by
    have h1 : bVec i * ‖poissonAtomDual (a i)‖ ^ 2 ≤ bMax * aMax ^ 2 :=
      mul_le_mul (hb_max i) ha_sq (sq_nonneg _) hbMax_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (hb_nonneg i)
    linarith [show bVec i * (bVec i * ‖poissonAtomDual (a i)‖ ^ 2) =
      bVec i ^ 2 * ‖poissonAtomDual (a i)‖ ^ 2 by ring]
  have hmul1 : bVec i ^ 2 * ‖poissonAtomDual (a i)‖ ^ 2 * (u⁻¹ - v⁻¹) ^ 2 ≤
      bVec i * (bMax * aMax ^ 2) * (u⁻¹ - v⁻¹) ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hmul2 := mul_le_mul_of_nonneg_left h1d
    (mul_nonneg (hb_nonneg i) (mul_nonneg hbMax_nn (sq_nonneg aMax)))
  refine hmul1.trans (hmul2.trans_eq ?_)
  ring

/-- **Relative smoothness and convexity (`0`-relative weak convexity) wrt `negEntropy`**
(`sections/04_experiment.tex:84`): on `simplexSet d ∩ simplexPosSet d`, `finiteSumObj f` is
`M`-relatively smooth and `0`-relatively weakly convex with respect to `negEntropy`. -/
theorem poisson_isSmoothAdaptableOn {n d : ℕ} {a : Fin n → Fin d → ℝ} {bVec : Fin n → ℝ}
    {pMin bMax aMax : ℝ} (hpMin : 0 < pMin) (ha_min : ∀ i j, pMin ≤ a i j)
    (hb_nonneg : ∀ i, 0 ≤ bVec i) (hb_max : ∀ i, bVec i ≤ bMax) (hbMax_nn : 0 ≤ bMax)
    (ha_max : ∀ i, ‖poissonAtomDual (a i)‖ ≤ aMax) :
    let f : Fin n → L1Space d → ℝ := fun i ↦ poissonComp (a i) (bVec i)
    let M : ℝ := (bMax / pMin ^ 2) * aMax ^ 2
    Optimization.IsRelativelySmoothOn (simplexSet d ∩ simplexPosSet d) M negEntropy
        (finiteSumObj f) ∧
      Optimization.IsRelativelyWeaklyConvexOn (simplexSet d ∩ simplexPosSet d) 0 negEntropy
        (finiteSumObj f) := by
  dsimp only
  set f : Fin n → L1Space d → ℝ := fun i ↦ poissonComp (a i) (bVec i)
  set M : ℝ := (bMax / pMin ^ 2) * aMax ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have ha_pos : ∀ i j, 0 < a i j := fun i j ↦ lt_of_lt_of_le hpMin (ha_min i j)
  have hcone : simplexSet d ⊆ poissonOpenCone a := simplexSet_subset_poissonOpenCone ha_pos
  have hf_diff : ∀ i : Fin n, ∀ z ∈ simplexSet d, DifferentiableAt ℝ (f i) z :=
    fun i z hz ↦ differentiableAt_poissonComp (a i) (bVec i) (hcone hz i).ne'
  have hlip := poissonComp_fderiv_lip hpMin ha_min hb_nonneg hb_max ha_max
  refine ⟨?_, ?_⟩
  · intro x hx y hy
    have hcomp_le : ∀ i : Fin n,
        f i x - f i y - fderiv ℝ (f i) y (x - y) ≤ (M / 2) * ‖x - y‖ ^ 2 := by
      intro i
      have hdesc := le_add_fderiv_add_div_two (convex_simplexSet d)
        (fun z hz ↦ (hf_diff i z hz).hasFDerivAt.hasFDerivWithinAt) (hlip i) hx.1 hy.1
      linarith
    have hsum_le :
        finiteSumObj f x - finiteSumObj f y - fderiv ℝ (finiteSumObj f) y (x - y) ≤
          (M / 2) * ‖x - y‖ ^ 2 := by
      rw [fderiv_finiteSumObj (fun i ↦ hf_diff i y hy.1), finiteSumObj_def, finiteSumObj_def,
        finiteSumGrad_apply]
      have hrewrite :
          (n : ℝ)⁻¹ * ∑ i : Fin n, f i x - (n : ℝ)⁻¹ * ∑ i : Fin n, f i y -
              (n : ℝ)⁻¹ * ∑ i : Fin n, fderiv ℝ (f i) y (x - y) =
            (n : ℝ)⁻¹ * ∑ i : Fin n, (f i x - f i y - fderiv ℝ (f i) y (x - y)) := by
        simp_rw [Finset.sum_sub_distrib]
        ring
      rw [hrewrite]
      have havg_le : (n : ℝ)⁻¹ * ∑ i : Fin n, (f i x - f i y - fderiv ℝ (f i) y (x - y)) ≤
          (n : ℝ)⁻¹ * ∑ _i : Fin n, ((M / 2) * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp_le i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
      have htail : (n : ℝ)⁻¹ * ∑ _i : Fin n, ((M / 2) * ‖x - y‖ ^ 2) ≤
          (M / 2) * ‖x - y‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [mul_nonneg (by linarith : 0 ≤ M / 2) (sq_nonneg _)]
        · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      exact havg_le.trans htail
    have hkl := half_norm_sq_le_bregmanDivergence_negEntropy hx.1 hy.2
    have hmul := mul_le_mul_of_nonneg_left hkl hM_nn
    linarith
  · intro x hx y hy
    have hcomp_nn : ∀ i : Fin n, 0 ≤ f i x - f i y - fderiv ℝ (f i) y (x - y) := by
      intro i
      have hsub : simplexSet d ⊆ {z : L1Space d | 0 < poissonAtomDual (a i) z} :=
        fun z hz ↦ (mem_poissonOpenCone_iff.mp (hcone hz) i)
      have hconv := (convexOn_poissonComp (a i) (hb_nonneg i)).subset hsub (convex_simplexSet d)
      rw [← componentLinGap_def]
      exact componentLinGap_nonneg hconv hy.1 hx.1 (hf_diff i y hy.1)
    rw [fderiv_finiteSumObj (fun i ↦ hf_diff i y hy.1), finiteSumObj_def, finiteSumObj_def,
      finiteSumGrad_apply]
    have hrewrite :
        (n : ℝ)⁻¹ * ∑ i : Fin n, f i x - (n : ℝ)⁻¹ * ∑ i : Fin n, f i y -
            (n : ℝ)⁻¹ * ∑ i : Fin n, fderiv ℝ (f i) y (x - y) =
          (n : ℝ)⁻¹ * ∑ i : Fin n, (f i x - f i y - fderiv ℝ (f i) y (x - y)) := by
      simp_rw [Finset.sum_sub_distrib]
      ring
    rw [hrewrite, zero_mul, neg_zero]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hcomp_nn i)

/-- Monotonicity lift of `poisson_isSmoothAdaptableOn` to the strictly positive smoothness scale
`max ((bMax / pMin ^ 2) * aMax ^ 2) 1` on `simplexPosSet d` (`IsAdaBpsgCommon` requires
`0 < Lbar`). -/
theorem poisson_isRelativelySmoothOn_max_one {n d : ℕ} {a : Fin n → Fin d → ℝ}
    {bVec : Fin n → ℝ} {pMin bMax aMax : ℝ} (hpMin : 0 < pMin) (ha_min : ∀ i j, pMin ≤ a i j)
    (hb_nonneg : ∀ i, 0 ≤ bVec i) (hb_max : ∀ i, bVec i ≤ bMax) (hbMax_nn : 0 ≤ bMax)
    (ha_max : ∀ i, ‖poissonAtomDual (a i)‖ ≤ aMax) :
    Optimization.IsRelativelySmoothOn (simplexPosSet d)
      (max ((bMax / pMin ^ 2) * aMax ^ 2) 1) negEntropy
      (finiteSumObj fun i ↦ poissonComp (a i) (bVec i)) := by
  have hsa := (poisson_isSmoothAdaptableOn hpMin ha_min hb_nonneg hb_max hbMax_nn ha_max).1
  have hset : simplexSet d ∩ simplexPosSet d = simplexPosSet d :=
    inter_eq_right.mpr (simplexPosSet_subset_simplexSet d)
  rw [hset] at hsa
  have hconv_pos : ConvexOn ℝ (simplexPosSet d) negEntropy :=
    ((isDGFOn_iff.mp (isDGFOn_negEntropy d)).2.2.2.2.2.convexOn zero_le_one).subset
      (simplexPosSet_subset_simplexSet d) (convex_simplexPosSet d)
  exact hsa.mono (le_max_left _ _) hconv_pos fun _ hx ↦ differentiableAt_negEntropy_of_mem hx

end PoissonSmoothnessAndBounds

/-! ### Closed-form entropic mirror updates and Algorithm 2 scalar-table equivalence -/

section SoftmaxAndScalarEquiv

/-- Under `h = simplexIndicator d` and `ψ = negEntropy`, starting from `x₀ ∈ simplexPosSet d` with
`0 < ηMin` and `η₀ ∈ [ηMin, ηMax]`, every Ada-BPSG iterate `x_k` and table point `φ_i^k` stays in
`simplexPosSet d`. -/
theorem poisson_adaBpsgRun_mem_simplexPosSet {K n b d : ℕ} (hbn : b ≤ n)
    (f : Fin n → L1Space d → ℝ) {x₀ : L1Space d} (hx₀ : x₀ ∈ simplexPosSet d)
    {η₀ ηMin ηMax α θ : ℝ} (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k).x ∈
        simplexPosSet d ∧
      ∀ i : Fin n,
        (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k).phi i ∈
          simplexPosSet d := by
  induction k with
  | zero =>
    simp only [adaBpsgRun_def, adaBpsgSeq_zero, adaBpsgInit_x, adaBpsgInit_phi]
    exact ⟨hx₀, fun _ ↦ hx₀⟩
  | succ k ih =>
    have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f (simplexIndicator d) negEntropy x₀
      (α := α) (θ := θ) hη₀ m ω k
    have hη_pos : 0 < adaBpsgStepSizeRun hbn f (simplexIndicator d) negEntropy
        x₀ η₀ ηMin ηMax α θ m ω k :=
      lt_of_lt_of_le hηMin hη_mem.1
    set st := adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
    set g := adaBpsgGradEst f (extendBatchSeq hbn ω k) st
    set η := adaBpsgStepSizeRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
    have hx_eq :
        (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x =
          softmaxProx g η st.x := by
      rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, ← adaBpsgRun_def,
        ← adaBpsgStepSizeRun_def]
      exact bregmanProx_negEntropy_eq_softmaxProx g hη_pos ih.1
    refine ⟨hx_eq ▸ softmaxProx_mem_simplexPosSet g η ih.1, fun i ↦ ?_⟩
    rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_phi, ← adaBpsgRun_def]
    split_ifs
    · exact ih.1
    · exact ih.2 i

/-- **Closed-form entropic mirror update (`sections/04_experiment.tex:79-83`)**: every step of
Ada-BPSG under `h = simplexIndicator d` and `ψ = negEntropy` updates by `softmaxProx` inside
`simplexPosSet d`. -/
theorem poisson_adaBpsg_step_softmax {K n b d : ℕ} (hbn : b ≤ n)
    (f : Fin n → L1Space d → ℝ) {x₀ : L1Space d} (hx₀ : x₀ ∈ simplexPosSet d)
    {η₀ ηMin ηMax α θ : ℝ} (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (m : ℕ) (ω : BatchSeq K n b) (k : ℕ) :
    let st := adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
    let stNext :=
      adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω (k + 1)
    let ηk := adaBpsgStepSizeRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
    let gk := adaBpsgGradEst f (extendBatchSeq hbn ω k) st
    stNext.x ∈ simplexPosSet d ∧
      stNext.x = softmaxProx gk ηk st.x ∧
      ∀ j : Fin d, stNext.x j =
        (st.x j * Real.exp (-ηk * gk (basisVec j))) /
          ∑ l : Fin d, st.x l * Real.exp (-ηk * gk (basisVec l)) := by
  dsimp only
  have ih := poisson_adaBpsgRun_mem_simplexPosSet (α := α) (θ := θ) hbn f hx₀ hηMin hη₀ m ω k
  have hη_mem := adaBpsgStepSizeRun_mem_Icc hbn f (simplexIndicator d) negEntropy x₀
    (α := α) (θ := θ) hη₀ m ω k
  have hη_pos : 0 < adaBpsgStepSizeRun hbn f (simplexIndicator d) negEntropy
      x₀ η₀ ηMin ηMax α θ m ω k :=
    lt_of_lt_of_le hηMin hη_mem.1
  have hstep :
      (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω (k + 1)).x =
        softmaxProx
          (adaBpsgGradEst f (extendBatchSeq hbn ω k)
            (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k))
          (adaBpsgStepSizeRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k)
          (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k).x := by
    rw [adaBpsgRun_def, adaBpsgSeq_succ, adaBpsgStep_x, ← adaBpsgRun_def,
      ← adaBpsgStepSizeRun_def]
    exact bregmanProx_negEntropy_eq_softmaxProx _ hη_pos ih.1
  refine ⟨hstep ▸ softmaxProx_mem_simplexPosSet _ _ ih.1, hstep, fun j ↦ ?_⟩
  rw [hstep, softmaxProx_apply]

/-- Explicit global `C¹` extension of `poissonScalarLoss b` matching `poissonScalarLoss b` on
`Set.Ici p` (`p > 0`) and extending affinely along its tangent line at `p` for `u < p`. -/
def poissonScalarSmoothExt (p b u : ℝ) : ℝ :=
  if p ≤ u then poissonScalarLoss b u else poissonScalarLoss b p + (1 - b / p) * (u - p)

/-- Definitional unfolding of `poissonScalarSmoothExt`. -/
theorem poissonScalarSmoothExt_def (p b u : ℝ) :
    poissonScalarSmoothExt p b u =
      if p ≤ u then poissonScalarLoss b u else poissonScalarLoss b p + (1 - b / p) * (u - p) :=
  (rfl)

/-- Agreement `poissonScalarSmoothExt p b = poissonScalarLoss b` on `Set.Ici p`. -/
theorem poissonScalarSmoothExt_eqOn (p b : ℝ) :
    Set.EqOn (poissonScalarSmoothExt p b) (poissonScalarLoss b) (Set.Ici p) := by
  intro u hu
  simp only [Set.mem_Ici] at hu
  simp [poissonScalarSmoothExt_def, hu]

/-- Global `HasDerivAt` for `poissonScalarSmoothExt p b` when `0 < p`. -/
theorem hasDerivAt_poissonScalarSmoothExt {p : ℝ} (hp : 0 < p) (b u : ℝ) :
    HasDerivAt (poissonScalarSmoothExt p b) (1 - b / max p u) u := by
  rcases lt_trichotomy p u with hpu | rfl | hup
  · rw [max_eq_right hpu.le]
    refine (hasDerivAt_poissonScalarLoss (lt_trans hp hpu).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hpu] with t ht
    exact poissonScalarSmoothExt_eqOn p b (le_of_lt ht)
  · rw [max_self]
    have hIci : HasDerivWithinAt (poissonScalarSmoothExt p b) (1 - b / p) (Set.Ici p) p :=
      (hasDerivAt_poissonScalarLoss hp.ne').hasDerivWithinAt.congr
        (fun t ht ↦ poissonScalarSmoothExt_eqOn p b ht)
        (poissonScalarSmoothExt_eqOn p b le_rfl)
    have haff : HasDerivAt (fun t : ℝ ↦ poissonScalarLoss b p + (1 - b / p) * (t - p))
        (1 - b / p) p := by
      have hlin := ((hasDerivAt_id p).sub_const p).const_mul (1 - b / p)
      simpa using hlin.const_add (poissonScalarLoss b p)
    have hIic : HasDerivWithinAt (poissonScalarSmoothExt p b) (1 - b / p) (Set.Iic p) p := by
      refine haff.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [poissonScalarSmoothExt_def])
      by_cases htp : p ≤ t
      · obtain rfl : t = p := le_antisymm ht htp
        simp [poissonScalarSmoothExt_def]
      · simp [poissonScalarSmoothExt_def, htp]
    have hunion := hIic.union hIci
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · rw [max_eq_left hup.le]
    have haff : HasDerivAt (fun t : ℝ ↦ poissonScalarLoss b p + (1 - b / p) * (t - p))
        (1 - b / p) u := by
      have hlin := ((hasDerivAt_id u).sub_const p).const_mul (1 - b / p)
      simpa using hlin.const_add (poissonScalarLoss b p)
    refine haff.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hup] with t ht
    simp [poissonScalarSmoothExt_def, not_le.mpr ht]

/-- `poissonScalarSmoothExt p b` is everywhere differentiable on `ℝ` whenever `0 < p`. -/
theorem differentiable_poissonScalarSmoothExt {p : ℝ} (hp : 0 < p) (b : ℝ) :
    Differentiable ℝ (poissonScalarSmoothExt p b) :=
  fun u ↦ (hasDerivAt_poissonScalarSmoothExt hp b u).differentiableAt

/-- `poissonScalarSmoothExt p b` is globally `C¹` on `ℝ` whenever `0 < p`. -/
theorem contDiff_one_poissonScalarSmoothExt {p : ℝ} (hp : 0 < p) (b : ℝ) :
    ContDiff ℝ 1 (poissonScalarSmoothExt p b) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_poissonScalarSmoothExt hp b, ?_⟩
  have hderiv : deriv (poissonScalarSmoothExt p b) = fun u : ℝ ↦ 1 - b / max p u :=
    funext fun u ↦ (hasDerivAt_poissonScalarSmoothExt hp b u).deriv
  rw [hderiv]
  exact continuous_const.sub
    (continuous_const.div (continuous_const.max continuous_id)
      fun u ↦ (lt_of_lt_of_le hp (le_max_left p u)).ne')

private lemma deriv_eq_poissonScalarLoss_of_mem_Ici {Ψ : ℝ → ℝ} {pMin b u : ℝ}
    (hpMin : 0 < pMin) (hΨ : Differentiable ℝ Ψ)
    (hEq : Set.EqOn Ψ (poissonScalarLoss b) (Set.Ici pMin)) (hu : pMin ≤ u) :
    deriv Ψ u = 1 - b / u := by
  have h1 : HasDerivWithinAt (poissonScalarLoss b) (deriv Ψ u) (Set.Ici pMin) u :=
    (hΨ u).hasDerivAt.hasDerivWithinAt.congr (fun t ht ↦ (hEq ht).symm) (hEq hu).symm
  have h2 : HasDerivWithinAt (poissonScalarLoss b) (1 - b / u) (Set.Ici pMin) u :=
    (hasDerivAt_poissonScalarLoss (lt_of_lt_of_le hpMin hu).ne').hasDerivWithinAt
  exact (uniqueDiffOn_Ici pMin u hu).eq_deriv _ h1 h2

/-- **Algorithm 2 equivalence for simplex-constrained Poisson optimization**
(`sections/04_experiment.tex:78-84`, `sections/10_appendix.tex:35-123`): for any global
differentiable extension `Ψ` matching `poissonScalarLoss (bVec i)` on `Set.Ici pMin`, Algorithm 2
(`adaBpsgScalarRun`) reproduces the exact same primal iterates, step sizes, secant accumulators,
aggregate gradient, scalar predictions, and stochastic gradient estimators as Algorithm 1 on the
true Poisson component losses `poissonComp (a i) (bVec i)`. -/
theorem poisson_scalar_equiv {K n b d : ℕ} (hbn : b ≤ n)
    (a : Fin n → Fin d → ℝ) (bVec : Fin n → ℝ) {pMin : ℝ} (hpMin : 0 < pMin)
    (ha_min : ∀ i j, pMin ≤ a i j) (Ψ : Fin n → ℝ → ℝ)
    (hΨ_diff : ∀ i, Differentiable ℝ (Ψ i))
    (hΨ_eq : ∀ i, Set.EqOn (Ψ i) (poissonScalarLoss (bVec i)) (Set.Ici pMin))
    {x₀ : L1Space d} (hx₀ : x₀ ∈ simplexPosSet d)
    {η₀ ηMin ηMax α θ : ℝ} (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (m : ℕ) (ω : BatchSeq K n b) :
    let f : Fin n → L1Space d → ℝ := fun i ↦ poissonComp (a i) (bVec i)
    let aDual : Fin n → StrongDual ℝ (L1Space d) := fun i ↦ poissonAtomDual (a i)
    (∀ k : ℕ,
      let s1 := adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
      let s2 := adaBpsgScalarRun hbn aDual Ψ (simplexIndicator d) negEntropy
        x₀ η₀ ηMin ηMax α θ m ω k
      s2.x = s1.x ∧ s2.eta = s1.eta ∧ s2.xi = s1.xi ∧ s2.delta = s1.delta ∧
        s2.mu = s1.mu ∧ (∀ i : Fin n, s2.phiScalar i = aDual i (s1.phi i))) ∧
      (∀ k : Fin K,
        adaBpsgScalarGradEstRun hbn aDual Ψ (simplexIndicator d) negEntropy
            x₀ η₀ ηMin ηMax α θ m ω k =
          adaBpsgGradEstRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k) := by
  dsimp only
  let f : Fin n → L1Space d → ℝ := fun i ↦ poissonComp (a i) (bVec i)
  let aDual : Fin n → StrongDual ℝ (L1Space d) := fun i ↦ poissonAtomDual (a i)
  let fExt : Fin n → L1Space d → ℝ := fun i x ↦ Ψ i (aDual i x)
  have hf_fderiv_eq : ∀ i : Fin n, ∀ z ∈ simplexSet d, fderiv ℝ (fExt i) z = fderiv ℝ (f i) z := by
    intro i z hz
    have hpz : pMin ≤ aDual i z := pMin_le_poissonAtomDual_of_mem_simplexSet ha_min hz i
    have hpos : aDual i z ≠ 0 := (lt_of_lt_of_le hpMin hpz).ne'
    have hderiv_ext : HasFDerivAt (fExt i) (deriv (Ψ i) (aDual i z) • aDual i) z :=
      ((hΨ_diff i (aDual i z)).hasDerivAt).comp_hasFDerivAt z (aDual i).hasFDerivAt
    rw [hderiv_ext.fderiv,
      deriv_eq_poissonScalarLoss_of_mem_Ici hpMin (hΨ_diff i) (hΨ_eq i) hpz,
      fderiv_poissonComp (a i) (bVec i) hpos]
  have hrun_eq : ∀ k : ℕ,
      adaBpsgRun hbn fExt (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k =
        adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k := by
    intro k
    induction k with
    | zero =>
      have hx₀_s : x₀ ∈ simplexSet d := simplexPosSet_subset_simplexSet d hx₀
      rw [adaBpsgRun_def, adaBpsgRun_def, adaBpsgSeq_zero, adaBpsgSeq_zero]
      ext1
      · simp only [adaBpsgInit_x]
      · funext i; simp only [adaBpsgInit_phi]
      · funext i; simp only [adaBpsgInit_gradTable]; exact hf_fderiv_eq i x₀ hx₀_s
      · simp only [adaBpsgInit_mu]
        congr 2
        funext i
        exact hf_fderiv_eq i x₀ hx₀_s
      · simp only [adaBpsgInit_eta]
      · simp only [adaBpsgInit_xi]
      · simp only [adaBpsgInit_delta]
    | succ k ih =>
      have hmem := poisson_adaBpsgRun_mem_simplexPosSet (α := α) (θ := θ) hbn f hx₀ hηMin hη₀ m ω k
      have hxk_s :
          (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k).x ∈
            simplexSet d :=
        simplexPosSet_subset_simplexSet d hmem.1
      rw [adaBpsgRun_def] at hxk_s
      simp only [adaBpsgRun_def, adaBpsgSeq_succ] at ih ⊢
      rw [ih]
      set st := adaBpsgSeq f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m
        (extendBatchSeq hbn ω) k
      set B := extendBatchSeq hbn ω k
      have hgrad_eq : ∀ i : Fin n, fderiv ℝ (fExt i) st.x = fderiv ℝ (f i) st.x :=
        fun i ↦ hf_fderiv_eq i st.x hxk_s
      have hgEst : adaBpsgGradEst fExt B st = adaBpsgGradEst f B st := by
        simp only [adaBpsgGradEst_def]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgrad_eq i]
      ext1
      · simp only [adaBpsgStep_x, hgEst]
      · funext i; simp only [adaBpsgStep_phi]
      · funext i; simp only [adaBpsgStep_gradTable, hgrad_eq i]
      · simp only [adaBpsgStep_mu]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgrad_eq i]
      · simp only [adaBpsgStep_eta]
      · simp only [adaBpsgStep_xi]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgrad_eq i]
      · simp only [adaBpsgStep_delta]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hgrad_eq i]
  have hequiv := adaBpsgScalarRun_equiv hbn fExt aDual Ψ (fun _ _ ↦ rfl) hΨ_diff
    (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simpa only [hrun_eq k] using hequiv.1 k
  · have hest := hequiv.2 k
    have hmem := poisson_adaBpsgRun_mem_simplexPosSet (α := α) (θ := θ)
      hbn f hx₀ hηMin hη₀ m ω k.val
    have hxk_s :
        (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k.val).x ∈
          simplexSet d :=
      simplexPosSet_subset_simplexSet d hmem.1
    have hgrad_eq : ∀ i : Fin n,
        fderiv ℝ (fExt i)
            (adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k.val).x =
          fderiv ℝ (f i)
            (adaBpsgRun hbn f (simplexIndicator d) negEntropy
              x₀ η₀ ηMin ηMax α θ m ω k.val).x :=
      fun i ↦ hf_fderiv_eq i _ hxk_s
    have hgest_eq :
        adaBpsgGradEstRun hbn fExt (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k =
          adaBpsgGradEstRun hbn f (simplexIndicator d) negEntropy
            x₀ η₀ ηMin ηMax α θ m ω k := by
      simp only [adaBpsgGradEstRun_def, hrun_eq k.val]
      simp only [adaBpsgGradEst_def]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hgrad_eq i]
    exact hest.trans hgest_eq

/-- Explicit `C¹` instantiation of `poisson_scalar_equiv` using `poissonScalarSmoothExt pMin`. -/
theorem poisson_scalar_equiv_smoothExt {K n b d : ℕ} (hbn : b ≤ n)
    (a : Fin n → Fin d → ℝ) (bVec : Fin n → ℝ) {pMin : ℝ} (hpMin : 0 < pMin)
    (ha_min : ∀ i j, pMin ≤ a i j) {x₀ : L1Space d} (hx₀ : x₀ ∈ simplexPosSet d)
    {η₀ ηMin ηMax α θ : ℝ} (hηMin : 0 < ηMin) (hη₀ : η₀ ∈ Set.Icc ηMin ηMax)
    (m : ℕ) (ω : BatchSeq K n b) :
    let f : Fin n → L1Space d → ℝ := fun i ↦ poissonComp (a i) (bVec i)
    let aDual : Fin n → StrongDual ℝ (L1Space d) := fun i ↦ poissonAtomDual (a i)
    let Ψ : Fin n → ℝ → ℝ := fun i ↦ poissonScalarSmoothExt pMin (bVec i)
    (∀ k : ℕ,
      let s1 := adaBpsgRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k
      let s2 := adaBpsgScalarRun hbn aDual Ψ (simplexIndicator d) negEntropy
        x₀ η₀ ηMin ηMax α θ m ω k
      s2.x = s1.x ∧ s2.eta = s1.eta ∧ s2.xi = s1.xi ∧ s2.delta = s1.delta ∧
        s2.mu = s1.mu ∧ (∀ i : Fin n, s2.phiScalar i = aDual i (s1.phi i))) ∧
      (∀ k : Fin K,
        adaBpsgScalarGradEstRun hbn aDual Ψ (simplexIndicator d) negEntropy
            x₀ η₀ ηMin ηMax α θ m ω k =
          adaBpsgGradEstRun hbn f (simplexIndicator d) negEntropy x₀ η₀ ηMin ηMax α θ m ω k) :=
  poisson_scalar_equiv hbn a bVec hpMin ha_min (fun i ↦ poissonScalarSmoothExt pMin (bVec i))
    (fun i ↦ differentiable_poissonScalarSmoothExt hpMin (bVec i))
    (fun i ↦ poissonScalarSmoothExt_eqOn pMin (bVec i)) hx₀ hηMin hη₀ m ω

end SoftmaxAndScalarEquiv

/-! ### Concrete `L1Space 2` joint non-vacuity witness for Theorems 1, 3, and Algorithm 2 -/

section PoissonWitness

/-- Dictionary atoms for the concrete 2-dimensional Poisson simplex witness:
`a₀ = ![1, 2]` and `a₁ = ![2, 1]`. -/
def poissonWitnessA : Fin 2 → Fin 2 → ℝ :=
  ![![1, 2], ![2, 1]]

/-- Observation counts `bVec = ![1, 1]` for the concrete 2-dimensional Poisson simplex witness. -/
def poissonWitnessB : Fin 2 → ℝ :=
  ![1, 1]

/-- Component Poisson losses for the concrete 2-dimensional Poisson simplex witness. -/
def poissonWitnessF : Fin 2 → L1Space 2 → ℝ :=
  fun i ↦ poissonComp (poissonWitnessA i) (poissonWitnessB i)

private lemma poissonWitnessA_ge_one (i j : Fin 2) : (1 : ℝ) ≤ poissonWitnessA i j := by
  fin_cases i <;> fin_cases j <;> norm_num [poissonWitnessA]

private lemma poissonWitnessB_nonneg (i : Fin 2) : 0 ≤ poissonWitnessB i := by
  fin_cases i <;> norm_num [poissonWitnessB]

private lemma poissonWitnessB_le_one (i : Fin 2) : poissonWitnessB i ≤ 1 := by
  fin_cases i <;> norm_num [poissonWitnessB]

private lemma poissonWitnessA_norm_le_two (i : Fin 2) :
    ‖poissonAtomDual (poissonWitnessA i)‖ ≤ 2 := by
  rw [norm_poissonAtomDual_le_iff _ (by norm_num)]
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [poissonWitnessA]

/-- Exact global optimality of `simplexUniform 2` for `compositeObj (finiteSumObj poissonWitnessF)
(simplexIndicator 2)`, proved via `9 / 4 - (2 - t) * (1 + t) = (t - 1 / 2) ^ 2 ≥ 0`. -/
theorem poissonWitness_isMinOn :
    IsMinOn (compositeObj (finiteSumObj poissonWitnessF) (simplexIndicator 2)) Set.univ
      (simplexUniform 2) := by
  rw [isMinOn_univ_iff]
  intro x
  have hxStar_mem : simplexUniform 2 ∈ simplexSet 2 :=
    simplexPosSet_subset_simplexSet 2 (simplexUniform_mem_simplexPosSet (by norm_num))
  by_cases hx : x ∈ simplexSet 2
  · rw [compositeObj_def, compositeObj_def, simplexIndicator_of_mem hxStar_mem,
      simplexIndicator_of_mem hx, add_zero, add_zero, EReal.coe_le_coe_iff]
    rw [mem_simplexSet_iff] at hx
    set t : ℝ := x 0
    have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hx1 : x 1 = 1 - t := by linarith
    have ht_ge : 0 ≤ t := hx.1 0
    have ht_le : t ≤ 1 := by linarith [hx.1 1]
    have ha0_x : poissonAtomDual (poissonWitnessA 0) x = 2 - t := by
      rw [poissonAtomDual_apply, Fin.sum_univ_two, hx1]
      norm_num [poissonWitnessA, t]
      ring
    have ha1_x : poissonAtomDual (poissonWitnessA 1) x = 1 + t := by
      rw [poissonAtomDual_apply, Fin.sum_univ_two, hx1]
      norm_num [poissonWitnessA, t]
      ring
    have ha0_s : poissonAtomDual (poissonWitnessA 0) (simplexUniform 2) = 3 / 2 := by
      rw [poissonAtomDual_apply, Fin.sum_univ_two]
      norm_num [poissonWitnessA, simplexUniform_apply]
    have ha1_s : poissonAtomDual (poissonWitnessA 1) (simplexUniform 2) = 3 / 2 := by
      rw [poissonAtomDual_apply, Fin.sum_univ_two]
      norm_num [poissonWitnessA, simplexUniform_apply]
    have hfx : finiteSumObj poissonWitnessF x =
        (2 : ℝ)⁻¹ * (3 - Real.log ((2 - t) * (1 + t))) := by
      rw [finiteSumObj_def, Fin.sum_univ_two]
      simp only [poissonWitnessF, poissonComp_def, poissonScalarLoss_def, Nat.cast_ofNat]
      rw [ha0_x, ha1_x]
      have hb0 : poissonWitnessB 0 = 1 := by norm_num [poissonWitnessB]
      have hb1 : poissonWitnessB 1 = 1 := by norm_num [poissonWitnessB]
      rw [hb0, hb1, one_mul, one_mul, Real.log_mul (by linarith) (by linarith)]
      ring
    have hfs : finiteSumObj poissonWitnessF (simplexUniform 2) =
        (2 : ℝ)⁻¹ * (3 - Real.log (9 / 4)) := by
      rw [finiteSumObj_def, Fin.sum_univ_two]
      simp only [poissonWitnessF, poissonComp_def, poissonScalarLoss_def, Nat.cast_ofNat]
      rw [ha0_s, ha1_s]
      have hb0 : poissonWitnessB 0 = 1 := by norm_num [poissonWitnessB]
      have hb1 : poissonWitnessB 1 = 1 := by norm_num [poissonWitnessB]
      have hlog : Real.log (3 / 2) + Real.log (3 / 2) = Real.log (9 / 4) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [hb0, hb1]
      linarith
    have hquad : (2 - t) * (1 + t) ≤ 9 / 4 := by
      have hid : 9 / 4 - (2 - t) * (1 + t) = (t - 1 / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hlog_le : Real.log ((2 - t) * (1 + t)) ≤ Real.log (9 / 4) :=
      Real.log_le_log (mul_pos (by linarith) (by linarith)) hquad
    rw [hfx, hfs]
    linarith
  · rw [compositeObj_def, compositeObj_def, simplexIndicator_of_mem hxStar_mem,
      simplexIndicator_of_notMem hx, EReal.coe_add_top, add_zero]
    exact le_top

/-- Non-degenerate interior starting point `x₀ = (1/4, 3/4) ≠ x*` for the Poisson witness. -/
def poissonWitnessStart : L1Space 2 :=
  (WithLp.equiv 1 (Fin 2 → ℝ)).symm ![1 / 4, 3 / 4]

private lemma poissonWitnessStart_apply (i : Fin 2) :
    poissonWitnessStart i = (![1 / 4, 3 / 4] : Fin 2 → ℝ) i :=
  (rfl)

/-- Non-degeneracy properties of `poissonWitnessStart`: membership in `simplexPosSet 2`,
distinctness from `x* = simplexUniform 2`, strictly positive objective gap
`F(x₀) - F(x*) = 2⁻¹ * log(36/35) > 0`, and `0 < D_ψ(x*, x₀)`. -/
theorem poissonWitnessStart_props :
    poissonWitnessStart ∈ simplexPosSet 2 ∧
      poissonWitnessStart ≠ simplexUniform 2 ∧
      0 < compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          poissonWitnessStart -
        compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          (simplexUniform 2) ∧
      0 < bregmanDivergence negEntropy (simplexUniform 2) poissonWitnessStart := by
  have hx₀_pos : poissonWitnessStart ∈ simplexPosSet 2 := by
    rw [mem_simplexPosSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [poissonWitnessStart_apply]
    · rw [Fin.sum_univ_two]
      norm_num [poissonWitnessStart_apply]
  have hx₀_mem : poissonWitnessStart ∈ simplexSet 2 :=
    simplexPosSet_subset_simplexSet 2 hx₀_pos
  have hxStar_mem : simplexUniform 2 ∈ simplexSet 2 :=
    simplexPosSet_subset_simplexSet 2 (simplexUniform_mem_simplexPosSet (by norm_num))
  have hne : poissonWitnessStart ≠ simplexUniform 2 := by
    intro heq
    have h0 : poissonWitnessStart 0 = simplexUniform 2 0 :=
      congrArg (fun z : L1Space 2 ↦ z 0) heq
    rw [poissonWitnessStart_apply, simplexUniform_apply] at h0
    norm_num at h0
  have ha0 : poissonAtomDual (poissonWitnessA 0) poissonWitnessStart = 7 / 4 := by
    rw [poissonAtomDual_apply, Fin.sum_univ_two]
    norm_num [poissonWitnessA, poissonWitnessStart_apply]
  have ha1 : poissonAtomDual (poissonWitnessA 1) poissonWitnessStart = 5 / 4 := by
    rw [poissonAtomDual_apply, Fin.sum_univ_two]
    norm_num [poissonWitnessA, poissonWitnessStart_apply]
  have has0 : poissonAtomDual (poissonWitnessA 0) (simplexUniform 2) = 3 / 2 := by
    rw [poissonAtomDual_apply, Fin.sum_univ_two]
    norm_num [poissonWitnessA, simplexUniform_apply]
  have has1 : poissonAtomDual (poissonWitnessA 1) (simplexUniform 2) = 3 / 2 := by
    rw [poissonAtomDual_apply, Fin.sum_univ_two]
    norm_num [poissonWitnessA, simplexUniform_apply]
  have hfx₀ : finiteSumObj poissonWitnessF poissonWitnessStart =
      (2 : ℝ)⁻¹ * (3 - Real.log (35 / 16)) := by
    rw [finiteSumObj_def, Fin.sum_univ_two]
    simp only [poissonWitnessF, poissonComp_def, poissonScalarLoss_def, Nat.cast_ofNat]
    rw [ha0, ha1]
    have hb0 : poissonWitnessB 0 = 1 := by norm_num [poissonWitnessB]
    have hb1 : poissonWitnessB 1 = 1 := by norm_num [poissonWitnessB]
    have hlog : Real.log (7 / 4) + Real.log (5 / 4) = Real.log (35 / 16) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hb0, hb1]
    linarith
  have hfxs : finiteSumObj poissonWitnessF (simplexUniform 2) =
      (2 : ℝ)⁻¹ * (3 - Real.log (9 / 4)) := by
    rw [finiteSumObj_def, Fin.sum_univ_two]
    simp only [poissonWitnessF, poissonComp_def, poissonScalarLoss_def, Nat.cast_ofNat]
    rw [has0, has1]
    have hb0 : poissonWitnessB 0 = 1 := by norm_num [poissonWitnessB]
    have hb1 : poissonWitnessB 1 = 1 := by norm_num [poissonWitnessB]
    have hlog : Real.log (3 / 2) + Real.log (3 / 2) = Real.log (9 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hb0, hb1]
    linarith
  have hgap :
      0 < compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          poissonWitnessStart -
        compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          (simplexUniform 2) := by
    rw [compositeObjReal_def, compositeObjReal_def, simplexIndicator_of_mem hx₀_mem,
      simplexIndicator_of_mem hxStar_mem, EReal.toReal_zero, add_zero, add_zero, hfx₀, hfxs]
    have hlt : Real.log (35 / 16) < Real.log (9 / 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hbreg : 0 < bregmanDivergence negEntropy (simplexUniform 2) poissonWitnessStart := by
    have hge := half_norm_sq_le_bregmanDivergence_negEntropy hxStar_mem hx₀_pos
    have hnorm_pos : 0 < ‖simplexUniform 2 - poissonWitnessStart‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hsq : 0 < (1 / 2 : ℝ) * ‖simplexUniform 2 - poissonWitnessStart‖ ^ 2 := by positivity
    linarith
  exact ⟨hx₀_pos, hne, hgap, hbreg⟩

/-- Concrete `IsAdaBpsgCommon` witness (`d = 2, n = 2, b = 2, σb = 2, K = 1, m = 1, M = 4,
Lbar = 4, Lubar = 0, ηMin = ηMax = 1 / 132`) on the non-Hilbert space `L1Space 2` from any
initial point `x₀ ∈ simplexPosSet 2`. -/
theorem poissonWitness_isAdaBpsgCommon {x₀ : L1Space 2} (hx₀ : x₀ ∈ simplexPosSet 2) :
    IsAdaBpsgCommon 1 2 2 (le_rfl : 2 ≤ 2) (poissonOpenCone poissonWitnessA) (simplexPosSet 2)
      (simplexSet 2) (simplexPosSet 2) poissonWitnessF (simplexIndicator 2) negEntropy
      x₀ (1 / 132) (1 / 132) (1 / 132) 1 1 4 0 4 2 1 := by
  have ha_pos : ∀ i j, 0 < poissonWitnessA i j :=
    fun i j ↦ lt_of_lt_of_le zero_lt_one (poissonWitnessA_ge_one i j)
  have hD_sub_cone : simplexPosSet 2 ⊆ poissonOpenCone poissonWitnessA :=
    (simplexPosSet_subset_simplexSet 2).trans (simplexSet_subset_poissonOpenCone ha_pos)
  have hsa := poisson_isSmoothAdaptableOn (hpMin := zero_lt_one) poissonWitnessA_ge_one
    poissonWitnessB_nonneg poissonWitnessB_le_one (by norm_num) poissonWitnessA_norm_le_two
  have hM_eq : (1 / (1 : ℝ) ^ 2) * (2 : ℝ) ^ 2 = 4 := by norm_num
  have hset_eq : simplexSet 2 ∩ simplexPosSet 2 = simplexPosSet 2 ∩ simplexPosSet 2 := by
    rw [inter_self, inter_eq_right.mpr (simplexPosSet_subset_simplexSet 2)]
  have hf_eq : (fun i ↦ poissonComp (poissonWitnessA i) (poissonWitnessB i)) =
      poissonWitnessF := rfl
  have hrel_sm :
      Optimization.IsRelativelySmoothOn (simplexPosSet 2 ∩ simplexPosSet 2) 4 negEntropy
        (finiteSumObj poissonWitnessF) := by
    have h1 := hsa.1
    rw [hf_eq, hM_eq, hset_eq] at h1
    exact h1
  have hrel_wk :
      Optimization.IsRelativelyWeaklyConvexOn (simplexPosSet 2 ∩ simplexPosSet 2) 0 negEntropy
        (finiteSumObj poissonWitnessF) := by
    have h2 := hsa.2
    rw [hf_eq, hset_eq] at h2
    exact h2
  have hlip := poissonComp_fderiv_lip (hpMin := zero_lt_one) poissonWitnessA_ge_one
    poissonWitnessB_nonneg poissonWitnessB_le_one poissonWitnessA_norm_le_two
  refine
    { hn := by norm_num
      hb := by norm_num
      hm := le_rfl
      hα := zero_lt_one
      hθ := zero_lt_one
      hηMin := by norm_num
      hηMinMax := le_rfl
      hη₀ := ⟨le_rfl, le_rfl⟩
      hLbar := by norm_num
      hLubar := le_rfl
      hM := by norm_num
      hσb := by norm_num
      hX_ne := nonempty_poissonOpenCone (by norm_num) ha_pos
      hX_conv := convex_poissonOpenCone poissonWitnessA
      hX_open := isOpen_poissonOpenCone poissonWitnessA
      hf_diff := fun i x hx ↦ differentiableAt_poissonComp _ _ (hx i).ne'
      hf_cont := fun i ↦ continuousOn_fderiv_poissonComp poissonWitnessA poissonWitnessB i
      hD_ne := ⟨x₀, hx₀⟩
      hD_conv := convex_simplexPosSet 2
      hD_bdd := (isCompact_simplexSet 2).isBounded.subset (simplexPosSet_subset_simplexSet 2)
      hDX := hD_sub_cone
      hDΩsc := simplexPosSet_subset_simplexSet 2
      hx₀_mem_D := hx₀
      hx₀_mem_diff := hx₀
      hx₀_dom := by simp [simplexPosSet_subset_simplexSet 2 hx₀]
      hdgf := isDGFOn_negEntropy 2
      hprop := isProper_simplexIndicator (by norm_num)
      hlsc := lowerSemicontinuous_simplexIndicator 2
      hepi := convex_epigraph_simplexIndicator 2
      hdom_sc := by simp
      hprox_ex := fun x hx g η hη ↦
        ⟨softmaxProx g η x,
          isBregmanProxMin_softmaxProx g (lt_of_lt_of_le (by norm_num) hη.1) hx,
          softmaxProx_mem_simplexPosSet g η hx⟩
      hrun_mem_D := fun ω k _ ↦
        poisson_adaBpsgRun_mem_simplexPosSet (le_rfl : 2 ≤ 2) poissonWitnessF hx₀
          (by norm_num) ⟨le_rfl, le_rfl⟩ 1 ω k
      hsampling := samplingSecondMoment_general (L1Space 2) (by norm_num) le_rfl
      hrel_smooth := hrel_sm
      hrel_weak := hrel_wk
      hcomp_lip := fun i x hx y hy ↦ by
        simpa only [poissonWitnessF, hM_eq] using
          hlip i x (simplexPosSet_subset_simplexSet 2 hx) y
            (simplexPosSet_subset_simplexSet 2 hy) }

/-- Concrete `IsAdaBpsgConvex` witness (`M = 4`, `xStar = simplexUniform 2`) for the 2D Poisson
simplex problem. -/
theorem poissonWitness_isAdaBpsgConvex :
    IsAdaBpsgConvex (simplexPosSet 2) poissonWitnessF (simplexIndicator 2) 4
      (simplexUniform 2) := by
  have ha_pos : ∀ i j, 0 < poissonWitnessA i j :=
    fun i j ↦ lt_of_lt_of_le zero_lt_one (poissonWitnessA_ge_one i j)
  have hD_sub_cone : simplexPosSet 2 ⊆ poissonOpenCone poissonWitnessA :=
    (simplexPosSet_subset_simplexSet 2).trans (simplexSet_subset_poissonOpenCone ha_pos)
  have hsb := poissonComp_self_bound (hpMin := zero_lt_one) poissonWitnessA_ge_one
    poissonWitnessB_nonneg poissonWitnessB_le_one poissonWitnessA_norm_le_two
  have hM_eq : (1 / (1 : ℝ) ^ 2) * (2 : ℝ) ^ 2 = 4 := by norm_num
  refine
    { hxStar_mem_D := simplexUniform_mem_simplexPosSet (by norm_num)
      hxStar_min := poissonWitness_isMinOn
      hf_conv := fun i ↦
        (convexOn_poissonComp (poissonWitnessA i) (poissonWitnessB_nonneg i)).subset
          (fun x hx ↦ mem_poissonOpenCone_iff.mp (hD_sub_cone hx) i) (convex_simplexPosSet 2)
      hf_self_bound := fun i x hx y hy ↦ by
        simpa only [poissonWitnessF, hM_eq] using
          hsb i x (simplexPosSet_subset_simplexSet 2 hx) y
            (simplexPosSet_subset_simplexSet 2 hy) }

/-- **Non-Euclidean Theorem 1 witness (`theorem_1_ergodic_rate`)** on `L1Space 2`:
verifies every hypothesis of Theorem 1 from `x₀ = poissonWitnessStart ≠ x*` (with `σb = 2`,
`M = 4`, `Lbar = 4`, `ηMax = 1 / 132 = (Lbar + 32 * σb * M / b)⁻¹`) in a non-Hilbert geometry. -/
theorem poisson_witness_theorem_1 :
    (∫ ω, compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
        (ergodicAvgIterate (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
          poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 1 ω)
        ∂(batchSeqMeasure 1 2 2)) -
      compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2) (simplexUniform 2) ≤
      (2 / (1 : ℝ)) *
        (((2 : ℝ) / (4 * (2 : ℝ)) + 1 / 2) *
            (compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
                poissonWitnessStart -
              compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
                (simplexUniform 2)) +
          (1 / 132 : ℝ)⁻¹ *
            bregmanDivergence negEntropy (simplexUniform 2) poissonWitnessStart) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    theorem_1_ergodic_rate (poissonWitness_isAdaBpsgCommon poissonWitnessStart_props.1)
      poissonWitness_isAdaBpsgConvex zero_lt_one (by norm_num)

/-- **Non-Euclidean Theorem 3 witness (`theorem_3_nonconvex_residual`)** on `L1Space 2`:
verifies every hypothesis of Theorem 3 from `x₀ = poissonWitnessStart ≠ x*`, including
`gammaB 2 4 2 2 * (1 / 132) + 4 ≤ (1 / 132)⁻¹`. -/
theorem poisson_witness_theorem_3 :
    let F_inf : ℝ :=
      compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2) (simplexUniform 2)
    ∫ p : BatchSeq 1 2 2 × Fin 1,
        ‖bregmanProxResidual (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
            poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 p.1 p.2‖ ^ 2
        ∂((batchSeqMeasure 1 2 2).prod (uniformFinMeasure 1)) ≤
      2 * (compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          poissonWitnessStart -
        F_inf) / ((1 : ℝ) * (1 / 132)) := by
  dsimp only
  have hF_inf : ∀ x : L1Space 2,
      (compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          (simplexUniform 2) : EReal) ≤
        compositeObj (finiteSumObj poissonWitnessF) (simplexIndicator 2) x := by
    intro x
    have hxStar_mem : simplexUniform 2 ∈ simplexSet 2 :=
      simplexPosSet_subset_simplexSet 2 (simplexUniform_mem_simplexPosSet (by norm_num))
    have hbot : simplexIndicator 2 (simplexUniform 2) ≠ ⊥ := by
      simp
    rw [coe_compositeObjReal (by simp [hxStar_mem]) hbot]
    exact isMinOn_univ_iff.mp poissonWitness_isMinOn x
  have hstab : gammaB 2 4 2 2 * (1 / 132 : ℝ) + 4 ≤ (1 / 132 : ℝ)⁻¹ := by
    rw [gammaB_def]
    norm_num
  simpa only [Nat.cast_one] using
    theorem_3_nonconvex_residual (poissonWitness_isAdaBpsgCommon poissonWitnessStart_props.1)
      zero_lt_one hF_inf hstab

/-- **Joint non-Euclidean non-vacuity certificate (`L1Space 2`)**: certifies simultaneously that
`L1Space 2` admits no compatible inner product space structure, `x₀ ≠ x*` with strictly positive
initial gap and Bregman distance, Theorem 1 (`theorem_1_ergodic_rate`), Theorem 3
(`theorem_3_nonconvex_residual`), and Algorithm 2 (`adaBpsgScalarRun`) equivalence all hold on
the concrete Poisson simplex instance. -/
theorem poisson_witness_joint :
    (∀ _inst : InnerProductSpace ℝ (L1Space 2), False) ∧
      poissonWitnessStart ≠ simplexUniform 2 ∧
      0 < compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          poissonWitnessStart -
        compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          (simplexUniform 2) ∧
      0 < bregmanDivergence negEntropy (simplexUniform 2) poissonWitnessStart ∧
      ((∫ ω, compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
          (ergodicAvgIterate (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
            poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 1 ω)
          ∂(batchSeqMeasure 1 2 2)) -
        compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2) (simplexUniform 2) ≤
        (2 / (1 : ℝ)) *
          (((2 : ℝ) / (4 * (2 : ℝ)) + 1 / 2) *
              (compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
                  poissonWitnessStart -
                compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
                  (simplexUniform 2)) +
            (1 / 132 : ℝ)⁻¹ *
              bregmanDivergence negEntropy (simplexUniform 2) poissonWitnessStart)) ∧
      (∫ p : BatchSeq 1 2 2 × Fin 1,
          ‖bregmanProxResidual (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
              poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 p.1 p.2‖ ^ 2
          ∂((batchSeqMeasure 1 2 2).prod (uniformFinMeasure 1)) ≤
        2 *
          (compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
              poissonWitnessStart -
            compositeObjReal (finiteSumObj poissonWitnessF) (simplexIndicator 2)
              (simplexUniform 2)) / ((1 : ℝ) * (1 / 132))) ∧
      (∀ ω : BatchSeq 1 2 2,
        let aDual : Fin 2 → StrongDual ℝ (L1Space 2) := fun i ↦ poissonAtomDual (poissonWitnessA i)
        let Ψ : Fin 2 → ℝ → ℝ := fun i ↦ poissonScalarSmoothExt 1 (poissonWitnessB i)
        (∀ k : ℕ,
          let s1 := adaBpsgRun (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
            poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 ω k
          let s2 := adaBpsgScalarRun (le_rfl : 2 ≤ 2) aDual Ψ (simplexIndicator 2) negEntropy
            poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 ω k
          s2.x = s1.x ∧ s2.eta = s1.eta ∧ s2.xi = s1.xi ∧ s2.delta = s1.delta ∧
            s2.mu = s1.mu ∧ (∀ i : Fin 2, s2.phiScalar i = aDual i (s1.phi i))) ∧
          (∀ k : Fin 1,
            adaBpsgScalarGradEstRun (le_rfl : 2 ≤ 2) aDual Ψ (simplexIndicator 2) negEntropy
                poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 ω k =
              adaBpsgGradEstRun (le_rfl : 2 ≤ 2) poissonWitnessF (simplexIndicator 2) negEntropy
                poissonWitnessStart (1 / 132) (1 / 132) (1 / 132) 1 1 1 ω k)) :=
  ⟨fun inst ↦ not_innerProductSpace_l1Space (by norm_num) inst,
    poissonWitnessStart_props.2.1,
    poissonWitnessStart_props.2.2.1,
    poissonWitnessStart_props.2.2.2,
    poisson_witness_theorem_1,
    poisson_witness_theorem_3,
    fun ω ↦ poisson_scalar_equiv_smoothExt (le_rfl : 2 ≤ 2) poissonWitnessA poissonWitnessB
      zero_lt_one poissonWitnessA_ge_one poissonWitnessStart_props.1
      (by norm_num) ⟨le_rfl, le_rfl⟩ 1 ω⟩

end PoissonWitness

end Papers.arxiv_2608_12009
