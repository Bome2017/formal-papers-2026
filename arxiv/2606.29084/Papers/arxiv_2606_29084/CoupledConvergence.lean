module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki, Zohre
   Aminifard, "An Approximate Conjugate Subgradient Algorithm with Matrix Parameter for
   Derivative-Free Nonsmooth Optimization Problems", arXiv:2606.29084,
   https://arxiv.org/abs/2606.29084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29084.ClarkeConvergence
public import Papers.arxiv_2606_29084.DiscreteGradient
public import Papers.arxiv_2606_29084.MatrixDirection
public import Papers.arxiv_2606_29084.OuterStationarity
public import Papers.arxiv_2606_29084.TwoPointLineSearch

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coupled Three-Layer Convergence and Nonsmooth Two-Dimensional Benchmark

Formalization under standard Lean axioms of the end-to-end composition of the two-point
discrete-gradient line search (`DG-TPLiS`), the matrix conjugate subgradient Goldstein solver
(`DG-MatCSG`), and the outer Clarke-stationarity loop (`DG-Clarke`), together with a genuinely
nonsmooth intended-domain benchmark on `EuclideanSpace ℝ (Fin 2)` from Morteza Kimiaei, Saman
Babaie-Kafaki, and Zohre Aminifard, *"An Approximate Conjugate Subgradient Algorithm with Matrix
Parameter for Derivative-Free Nonsmooth Optimization Problems"*, `arXiv:2606.29084v1`.

## Main declarations

- **Recursive coupled `DG-TPLiS` -> `DG-MatCSG` execution & finite termination**:
  `dgMatCSGCoupledPoint`, `dgMatCSGCoupledSample`, `dgMatCSGCoupledBase`,
  `dgMatCSGCoupledRawDir`, `dgMatCSGCoupledDir`, `dgMatCSGCoupledStep`,
  `dgMatCSGCoupledIsSerious`, `nonempty_dgMatCSGCoupledSample`,
  `dgMatCSGCoupledBase_mem_sample`, `exists_coupled_dgMatCSG_termination`.
- **Coupled `DG-MatCSG` -> `DG-Clarke` outer convergence**:
  `dgClarke_convergence_of_dgMatCSG_runs`.
- **Nonsmooth `Fin 2` objective and end-to-end `MatCSG` benchmark**:
  `l1Norm2`, `locallyLipschitz_l1Norm2`, `isBounded_initialLevelSet_l1Norm2`,
  `not_differentiableAt_l1Norm2_zero`, `nontrivial_clarkeGradSet_l1Norm2_zero`,
  `isClarkeStationary_l1Norm2_iff`, `exists_nonsmooth_fin2_dgMatCSG_clarke_benchmark`.

## Source correspondence

Anchored to `MatrixCG.tex` (`arXiv:2606.29084v1`):

- Sections 4.2 & 5 coupled inner-outer loop (`\label{AlgTPLSDG}`,
  `\label{thm_dgtpls_final_clean}`, `\label{alg:DG-MatCSG}`,
  `\label{thm:finite_termination_matcsg_final}`): `dgMatCSGCoupledPoint`,
  `dgMatCSGCoupledSample`, `dgMatCSGCoupledBase`, `dgMatCSGCoupledRawDir`,
  `dgMatCSGCoupledDir`, `dgMatCSGCoupledIsSerious`, `exists_coupled_dgMatCSG_termination`.
- Sections 5 & 6 outer stationarity composition (`\label{alg:DG-MatCSG}`, `\label{alg:clarke}`,
  `\label{thm:clarke_convergence}`): `dgClarke_convergence_of_dgMatCSG_runs`.
- Intended-domain nonsmooth verification across Sections 2–6: `l1Norm2`,
  `not_differentiableAt_l1Norm2_zero`, `nontrivial_clarkeGradSet_l1Norm2_zero`,
  `isClarkeStationary_l1Norm2_iff`, `exists_nonsmooth_fin2_dgMatCSG_clarke_benchmark`.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2606_29084

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)

/-! ### Recursive Coupled `DG-TPLiS` -> `DG-MatCSG` Trajectory and Finite Termination -/

section CoupledDGMatCSG

private noncomputable def dgMatCSGLineSearchCall {n : ℕ} (f : Euc n → ℝ) (x vHat d : Euc n)
    (t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (g : ℕ → Euc n) : Euc n × Bool × ℝ :=
  @dite _ (∃ i, DGTPLiSTerminatesAt f x vHat d t₀ tLow μ₁ μ₂ p g i) (Classical.propDecidable _)
    (fun hTerm ↦
      let out := dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm
      let i := dgTplisFirstStep f x vHat d t₀ tLow μ₁ μ₂ p g hTerm
      (out.1, out.2, dgTplisAuxStep t₀ p i))
    (fun _ ↦ (x, false, 0))

private lemma dgMatCSGLineSearchCall_of_terminates {n : ℕ} {f : Euc n → ℝ} {x vHat d : Euc n}
    {t₀ tLow μ₁ μ₂ : ℝ} {p : ℕ} {g : ℕ → Euc n}
    (hTerm : ∃ i, DGTPLiSTerminatesAt f x vHat d t₀ tLow μ₁ μ₂ p g i) :
    dgMatCSGLineSearchCall f x vHat d t₀ tLow μ₁ μ₂ p g =
      ((dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm).1,
        (dgTplisOutput f x vHat d t₀ tLow μ₁ μ₂ p g hTerm).2,
        dgTplisAuxStep t₀ p (dgTplisFirstStep f x vHat d t₀ tLow μ₁ μ₂ p g hTerm)) := by
  unfold dgMatCSGLineSearchCall
  split_ifs
  rfl

private noncomputable def dgMatCSGCoupledState {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    ℕ → Euc n × {S : Finset (Euc n) // S.Nonempty} × Euc n × Euc n × Euc n
  | 0 =>
    (x₀, ⟨{vHat₀}, Finset.singleton_nonempty vHat₀⟩, vHat₀, -vHat₀,
      dgMatCSGStepDir ϱ vHat₀ (-vHat₀) 0 true)
  | k + 1 =>
    let st := dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
    let xk := st.1
    let Vk := st.2.1.1
    let vHatk := st.2.2.1
    let dRawk := st.2.2.2.1
    let dk := st.2.2.2.2
    let ls := dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)
    let xNext := dgMatCSGNextPoint xk ls.1 ls.2.1
    let fresh := vHatFresh k xNext
    let VNext := dgMatCSGNextSample Vk ls.1 fresh ls.2.1
    let hVNext := nonempty_dgMatCSGNextSample Vk ls.1 fresh ls.2.1
    let vHatNext := dgMatCSGNextBase ls.1 fresh ls.2.1
    let vNext := minNormElem VNext hVNext
    let dRawNext := if ls.2.1 then -vNext + Matrix.toEuclideanLin (B k) dRawk else dRawk
    let dNext := dgMatCSGStepDir ϱ vHatNext dRawNext dk ls.2.1
    (xNext, ⟨VNext, hVNext⟩, vHatNext, dRawNext, dNext)

/-- Iterate sequence `x_k` generated by coupling `DG-MatCSG` with `DG-TPLiS`. -/
noncomputable def dgMatCSGCoupledPoint {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Euc n :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).1

/-- Sampled discrete-gradient set sequence `V(x_k)` generated by the coupled `DG-MatCSG` loop. -/
noncomputable def dgMatCSGCoupledSample {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Finset (Euc n) :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).2.1.1

/-- Base discrete-gradient sequence `vHat_k` generated by the coupled `DG-MatCSG` loop. -/
noncomputable def dgMatCSGCoupledBase {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Euc n :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).2.2.1

/-- Raw `MatCSG` direction sequence `d_k^{MatCSG}` generated by the coupled `DG-MatCSG` loop. -/
noncomputable def dgMatCSGCoupledRawDir {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Euc n :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).2.2.2.1

/-- Safeguarded unit search-direction sequence `d_k` generated by the coupled `DG-MatCSG` loop. -/
noncomputable def dgMatCSGCoupledDir {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Euc n :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).2.2.2.2

/-- Serious-step indicator `I_k` returned by `DG-TPLiS` at iteration `k` of the coupled loop. -/
noncomputable def dgMatCSGCoupledIsSerious {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : Bool :=
  let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).2.1

/-- Auxiliary step size `t_k` selected by `DG-TPLiS` at iteration `k` of the coupled loop. -/
noncomputable def dgMatCSGCoupledStep {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) : ℝ :=
  let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).2.2

/-- Initial iterate `dgMatCSGCoupledPoint ... 0 = x₀`. -/
@[simp, grind =] theorem dgMatCSGCoupledPoint_zero {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 = x₀ := by rfl

/-- Initial sample set `dgMatCSGCoupledSample ... 0 = {vHat₀}`. -/
@[simp, grind =] theorem dgMatCSGCoupledSample_zero {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 = {vHat₀} := by rfl

/-- Initial base discrete gradient `dgMatCSGCoupledBase ... 0 = vHat₀`. -/
@[simp, grind =] theorem dgMatCSGCoupledBase_zero {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 = vHat₀ := by rfl

/-- Initial raw direction `dgMatCSGCoupledRawDir ... 0 = -vHat₀`. -/
@[simp, grind =] theorem dgMatCSGCoupledRawDir_zero {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 = -vHat₀ := by rfl

/-- Every sampled discrete-gradient set `dgMatCSGCoupledSample ... k` is nonempty. -/
theorem nonempty_dgMatCSGCoupledSample {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).Nonempty :=
  (dgMatCSGCoupledState f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k).2.1.2

private lemma dgMatCSGCoupledIsSerious_def {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k =
      let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).2.1 := rfl

private lemma dgMatCSGCoupledPoint_succ {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) =
      let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      dgMatCSGNextPoint xk
        (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).1
        (dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k) := rfl

private lemma dgMatCSGCoupledSample_succ {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) =
      let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      dgMatCSGNextSample
        (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k)
        (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).1
        (vHatFresh k (dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1)))
        (dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k) := rfl

private lemma dgMatCSGCoupledBase_succ {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) =
      let xk := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let vHatk := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      let dk := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
      dgMatCSGNextBase
        (dgMatCSGLineSearchCall f xk vHatk dk t₀ tLow μ₁ μ₂ p (gInner k xk vHatk dk)).1
        (vHatFresh k (dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1)))
        (dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k) := rfl

private lemma dgMatCSGCoupledRawDir_succ {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) =
      if dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k then
        -minNormElem
          (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))
          (nonempty_dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1)) +
          Matrix.toEuclideanLin (B k)
            (dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k)
      else dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k := rfl

private lemma dgMatCSGCoupledDir_succ {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) (k : ℕ) :
    dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) =
      dgMatCSGStepDir ϱ
        (dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))
        (dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))
        (dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k)
        (dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k) := rfl

/-- At every iteration `k`, `dgMatCSGCoupledBase ... k` belongs to `dgMatCSGCoupledSample ... k`. -/
theorem dgMatCSGCoupledBase_mem_sample {n : ℕ} (f : Euc n → ℝ) (x₀ vHat₀ : Euc n)
    (ϱ t₀ tLow μ₁ μ₂ : ℝ) (p : ℕ) (B : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (vHatFresh : ℕ → Euc n → Euc n)
    (gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n) :
    ∀ k : ℕ, dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k ∈
      dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k
  | 0 => Finset.mem_singleton_self vHat₀
  | _ + 1 => dgMatCSGNextBase_mem_dgMatCSGNextSample _ _ _ _

private lemma minNormElem_singleton_eq {n : ℕ} (g : Euc n) :
    minNormElem {g} (Finset.singleton_nonempty g) = g := by
  have hmem := minNormElem_mem {g} (Finset.singleton_nonempty g)
  rwa [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hmem

/-- End-to-end finite termination of the coupled `DG-TPLiS` -> `DG-MatCSG` procedure: under local
Lipschitz continuity of `f`, boundedness of `initialLevelSet f x₀`, vanishing-step directional
consistency `IsVanishingDGDirConsistent f zInf ω` with inner discretization steps
`lamInner k i → 0`, nonzero raw `MatCSG` directions at non-stopping serious recomputations, and
preservation of the bounded-angle inequality across enrichment steps, the coupled trajectory
terminates in finitely many outer iterations `k` with `‖minNormElem (V k) (hV k)‖ ≤ δ`. -/
theorem exists_coupled_dgMatCSG_termination {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {zInf : ℝ → ℝ} {ω : ℝ} (hCons : IsVanishingDGDirConsistent f zInf ω)
    {x₀ vHat₀ : Euc n} (hbd : Bornology.IsBounded (initialLevelSet f x₀))
    {δ ϱ ε tLow μ₁ μ₂ ζ t₀ : ℝ} {p : ℕ}
    (hδ : 0 < δ) (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1)
    (htLow : tLow ∈ Set.Ioo (0 : ℝ) ε) (hp : 0 < p)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ < μ₂) (hμ₂ : μ₂ < 1)
    (hζ : ζ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ht₀ : t₀ ∈ Set.Ioo tLow ε)
    {B : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {vHatFresh : ℕ → Euc n → Euc n}
    {lamInner : ℕ → ℕ → ℝ}
    {gInner : ℕ → Euc n → Euc n → Euc n → ℕ → Euc n}
    (hlam_pos : ∀ k i, 0 < lamInner k i)
    (hlam_lim : ∀ k, Filter.Tendsto (lamInner k) Filter.atTop (nhds 0))
    (hg_mem : ∀ k x v d i, gInner k x v d i ∈
      discreteGradientSetParam f zInf ω
        (x + dgTplisTrial f x v d ε μ₁ ζ t₀ i • d) (lamInner k i))
    (hdRaw_ne : ∀ k,
      dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k = true →
      δ < ‖minNormElem
        (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))
        (nonempty_dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))‖ →
      dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1) ≠ 0)
    (henr_angle : ∀ k,
      dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k = false →
      δ < ‖minNormElem
        (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))
        (nonempty_dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1))‖ →
      ⟪dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1),
        dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k⟫_ℝ ≤
        -ϱ * ‖dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner (k + 1)‖) :
    ∃ k : ℕ, ‖minNormElem
      (dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k)
      (nonempty_dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner k)‖ ≤ δ := by
  set x := dgMatCSGCoupledPoint f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set V := dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set hV := nonempty_dgMatCSGCoupledSample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set vHat := dgMatCSGCoupledBase f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set dRaw := dgMatCSGCoupledRawDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set d := dgMatCSGCoupledDir f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set isSer := dgMatCSGCoupledIsSerious f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  set t := dgMatCSGCoupledStep f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  have hBase : ∀ k, vHat k ∈ V k :=
    dgMatCSGCoupledBase_mem_sample f x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
  by_contra hno
  push Not at hno
  have hdir_inv : ∀ k : ℕ, ‖d k‖ = 1 ∧ ⟪vHat k, d k⟫_ℝ ≤ -ϱ * ‖vHat k‖ := by
    intro k
    induction k with
    | zero =>
      have hv0 : vHat₀ ≠ 0 :=
        (lt_norm_base_of_gt_minNormElem (hV 0) (hBase 0) hδ.le (hno 0)).2
      exact norm_and_inner_dgMatCSGStepDir_true hϱ hv0 (neg_ne_zero.2 hv0) 0
    | succ k ih =>
      cases hs : isSer k
      · have hd_eq : d (k + 1) = d k := by
          change dgMatCSGStepDir ϱ (vHat (k + 1)) (dRaw (k + 1)) (d k) (isSer k) = d k
          rw [hs, dgMatCSGStepDir_false]
        rw [hd_eq]
        exact ⟨ih.1, henr_angle k hs (hno (k + 1))⟩
      · have hv_ne : vHat (k + 1) ≠ 0 :=
          (lt_norm_base_of_gt_minNormElem (hV (k + 1)) (hBase (k + 1)) hδ.le (hno (k + 1))).2
        have hdRaw := hdRaw_ne k hs (hno (k + 1))
        change ‖dgMatCSGStepDir ϱ (vHat (k + 1)) (dRaw (k + 1)) (d k) (isSer k)‖ = 1 ∧
          ⟪vHat (k + 1), dgMatCSGStepDir ϱ (vHat (k + 1)) (dRaw (k + 1)) (d k) (isSer k)⟫_ℝ ≤
            -ϱ * ‖vHat (k + 1)‖
        rw [hs]
        exact norm_and_inner_dgMatCSGStepDir_true hϱ hv_ne hdRaw (d k)
  have hTerm_inner : ∀ k : ℕ,
      ∃ i, DGTPLiSTerminatesAt f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
        (gInner k (x k) (vHat k) (d k)) i := fun k ↦ by
    have hv_gt : δ < ‖vHat k‖ :=
      (lt_norm_base_of_gt_minNormElem (hV k) (hBase k) hδ.le (hno k)).1
    have hq : ⟪vHat k, d k⟫_ℝ < 0 := by
      have hpos : 0 < ϱ * ‖vHat k‖ := mul_pos hϱ.1 (hδ.trans hv_gt)
      linarith [(hdir_inv k).2]
    exact exists_dgTplis_termination_of_vanishing_lambda hf hCons htLow hp hμ₁₂ hζ ht₀ hq
      (hlam_pos k) (hlam_lim k) (hg_mem k (x k) (vHat k) (d k))
  have hstep_props : ∀ k : ℕ,
      (isSer k = true → tLow ≤ t k ∧ f (x (k + 1)) - f (x k) ≤ μ₁ * t k * ⟪vHat k, d k⟫_ℝ) ∧
      (isSer k = false → x (k + 1) = x k ∧ d (k + 1) = d k ∧
        μ₂ * ⟪vHat k, d k⟫_ℝ ≤ ⟪vHat (k + 1), d k⟫_ℝ) := fun k ↦ by
    have hTk := hTerm_inner k
    have hls := dgMatCSGLineSearchCall_of_terminates hTk
    set out := dgTplisOutput f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
      (gInner k (x k) (vHat k) (d k)) hTk
    set idx := dgTplisFirstStep f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
      (gInner k (x k) (vHat k) (d k)) hTk
    have his : isSer k = out.2 := by
      change (dgMatCSGLineSearchCall f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
        (gInner k (x k) (vHat k) (d k))).2.1 = out.2
      rw [hls]
    have ht_eq : t k = dgTplisAuxStep t₀ p idx := by
      change (dgMatCSGLineSearchCall f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
        (gInner k (x k) (vHat k) (d k))).2.2 = dgTplisAuxStep t₀ p idx
      rw [hls]
    have hx_next : x (k + 1) = dgMatCSGNextPoint (x k) out.1 out.2 := by
      change dgMatCSGNextPoint (x k) (dgMatCSGLineSearchCall f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
        (gInner k (x k) (vHat k) (d k))).1 (isSer k) = _
      rw [hls, his]
    have hvHat_next : vHat (k + 1) =
        dgMatCSGNextBase out.1 (vHatFresh k (x (k + 1))) out.2 := by
      change dgMatCSGNextBase (dgMatCSGLineSearchCall f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
        (gInner k (x k) (vHat k) (d k))).1 (vHatFresh k (x (k + 1))) (isSer k) = _
      rw [hls, his]
    have hd_next : d (k + 1) = dgMatCSGStepDir ϱ (vHat (k + 1)) (dRaw (k + 1)) (d k) out.2 := by
      change dgMatCSGStepDir ϱ (vHat (k + 1)) (dRaw (k + 1)) (d k) (isSer k) = _
      rw [his]
    rcases dgTplisOutput_spec f (x k) (vHat k) (d k) t₀ tLow μ₁ μ₂ p
      (gInner k (x k) (vHat k) (d k)) hTk with
      ⟨hout2, hout1, hdec, ht_ge⟩ | ⟨hout2, _, henr_in⟩
    · refine ⟨fun _ ↦ ?_, fun hf_ser ↦ Bool.noConfusion ((his.symm.trans hf_ser).symm.trans hout2)⟩
      rw [ht_eq, hx_next, hout2, dgMatCSGNextPoint_true]
      exact ⟨ht_ge, hdec⟩
    · refine ⟨fun ht_ser ↦ Bool.noConfusion ((his.symm.trans ht_ser).symm.trans hout2), fun _ ↦ ?_⟩
      rw [hx_next, hd_next, hvHat_next, hout2, dgMatCSGNextPoint_false, dgMatCSGStepDir_false,
        dgMatCSGNextBase_false]
      exact ⟨rfl, rfl, henr_in⟩
  have hμ₂_mem : μ₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ₁.trans hμ₁₂, hμ₂⟩
  have hTerm_outer : ∃ k : ℕ, ‖minNormElem (V k) (hV k)‖ ≤ δ :=
    exists_dgMatCSG_termination hf hV (by simpa [x] using hbd) hBase hδ hϱ.1 hμ₁ hμ₂_mem htLow.1
      (fun k ↦ (hdir_inv k).1)
      (fun k hk ↦ ((hstep_props k).1 hk).1)
      (fun k _ ↦ by rw [(hdir_inv k).1, mul_one]; exact (hdir_inv k).2)
      (fun k hk ↦ ((hstep_props k).1 hk).2)
      (fun k hk ↦ ((hstep_props k).2 hk).1)
      (fun k hk ↦ ((hstep_props k).2 hk).2.1)
      (fun k hk ↦ ((hstep_props k).2 hk).2.2)
      (fun kBar htail k hk ↦ by
        have hd_eq : d k = d kBar := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
          clear hk
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [← Nat.add_assoc, ((hstep_props (kBar + m)).2
              (htail (kBar + m) (Nat.le_add_right kBar m))).2.1, ih]
        rw [← hd_eq, (hdir_inv k).1, mul_one]
        exact (hdir_inv k).2)
  rcases hTerm_outer with ⟨k, hk⟩
  exact not_lt_of_ge hk (hno k)

end CoupledDGMatCSG

/-! ### Coupled `DG-MatCSG` -> `DG-Clarke` Outer Convergence -/

section CoupledDGClarke

/-- Composition of finite-termination inner `DG-MatCSG` runs with the outer `DG-Clarke` loop: if at
every outer stage `ν`, `xOuter (ν + 1)` is returned by `dgMatCSGReturn` from `xInner ν 0 = xOuter ν`
with monotone serious steps and stationary enrichment points prior to `dgMatCSGStopIndex`, and if
the stopped sample sets satisfy Goldstein covering consistency with `δSeq → 0`, `εSeq → 0`, and
`δBar → 0`, then `f ∘ xOuter` is antitone, every outer iterate remains in
`initialLevelSet f (xOuter 0)`, accumulation points exist, and every accumulation point of
`ν ↦ xOuter (ν + 1)` or `xOuter` is Clarke stationary. -/
theorem dgClarke_convergence_of_dgMatCSG_runs {n : ℕ} {f : Euc n → ℝ} (hf : LocallyLipschitz f)
    {xOuter : ℕ → Euc n} {xInner : ℕ → ℕ → Euc n}
    {VInner : ℕ → ℕ → Finset (Euc n)} (hVInner : ∀ ν k, (VInner ν k).Nonempty)
    {isSerInner : ℕ → ℕ → Bool} {δSeq εSeq δBar : ℕ → ℝ}
    (hbd : Bornology.IsBounded (initialLevelSet f (xOuter 0)))
    (hTerm : ∀ ν, ∃ k, ‖minNormElem (VInner ν k) (hVInner ν k)‖ ≤ δSeq ν)
    (hx_init : ∀ ν, xInner ν 0 = xOuter ν)
    (hx_ret : ∀ ν, xOuter (ν + 1) =
      dgMatCSGReturn (xInner ν) (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν))
    (hser_le : ∀ ν k, k < dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν) →
      isSerInner ν k = true → f (xInner ν (k + 1)) ≤ f (xInner ν k))
    (henr_eq : ∀ ν k, k < dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν) →
      isSerInner ν k = false → xInner ν (k + 1) = xInner ν k)
    (hcov : ∀ ν,
      convexHull ℝ (VInner ν (dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν)) :
          Set (Euc n)) ⊆
        NonsmoothOptimization.goldsteinSubdiff f (εSeq ν) (xOuter (ν + 1)) +
          Metric.closedBall 0 (δBar ν))
    (hδ : Filter.Tendsto δSeq Filter.atTop (nhds 0))
    (hε : Filter.Tendsto εSeq Filter.atTop (nhds 0))
    (hδBar : Filter.Tendsto δBar Filter.atTop (nhds 0)) :
    Antitone (fun ν ↦ f (xOuter ν)) ∧
      (∀ ν, xOuter ν ∈ initialLevelSet f (xOuter 0)) ∧
      (∃ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ xOuter (ν + 1))) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop (fun ν ↦ xOuter (ν + 1)) →
        IsClarkeStationary f xStar) ∧
      (∀ xStar, MapClusterPt xStar Filter.atTop xOuter → IsClarkeStationary f xStar) := by
  have hstep_spec : ∀ ν,
      ‖minNormElem (VInner ν (dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν)))
        (hVInner ν (dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν)))‖ ≤ δSeq ν ∧
        f (xOuter (ν + 1)) ≤ f (xOuter ν) := fun ν ↦ by
    obtain ⟨hstop, _, hlev_step⟩ :=
      dgMatCSGReturn_spec (hVInner ν) (hTerm ν) (hser_le ν) (henr_eq ν)
    rw [← hx_ret ν, hx_init ν, mem_initialLevelSet_iff] at hlev_step
    exact ⟨hstop, hlev_step⟩
  have hanti : Antitone (fun ν ↦ f (xOuter ν)) :=
    antitone_nat_of_succ_le fun ν ↦ (hstep_spec ν).2
  have hlev : ∀ ν, f (xOuter ν) ≤ f (xOuter 0) := fun ν ↦ hanti (Nat.zero_le ν)
  let VOuter : ℕ → Finset (Euc n)
    | 0 => VInner 0 0
    | ν + 1 => VInner ν (dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν))
  have hVOuter : ∀ ν, (VOuter (ν + 1)).Nonempty := fun ν ↦
    hVInner ν (dgMatCSGStopIndex (VInner ν) (hVInner ν) (δSeq ν) (hTerm ν))
  have hconv := dgClarke_convergence hf hbd hlev hVOuter hcov
    (fun ν ↦ (hstep_spec ν).1) hδ hε hδBar
  exact ⟨hanti, fun ν ↦ mem_initialLevelSet_iff.2 (hlev ν), hconv⟩

end CoupledDGClarke

/-! ### Nonsmooth Two-Dimensional Objective and End-to-End `MatCSG` Benchmark -/

section NonsmoothFin2Benchmark

private def vec2 (a b : ℝ) : Euc 2 := WithLp.toLp 2 ![a, b]

@[simp] private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma norm_sq_vec2 (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [vec2, Real.norm_eq_abs, sq_abs]

private lemma inner_vec2 (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪vec2 a₁ b₁, vec2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [vec2, mul_comm]

private lemma abs_sub_apply_le_norm {n : ℕ} (u v : Euc n) (j : Fin n) :
    |u j - v j| ≤ ‖u - v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) j

/-- Nonsmooth coercive `ℓ₁` objective `l1Norm2 x = |x 0| + |x 1|` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def l1Norm2 (x : Euc 2) : ℝ := |x 0| + |x 1|

/-- Definitional unfolding of `l1Norm2`. -/
theorem l1Norm2_def (x : Euc 2) : l1Norm2 x = |x 0| + |x 1| := rfl

/-- Evaluation formula for `l1Norm2`. -/
@[simp, grind =] theorem l1Norm2_apply (x : Euc 2) : l1Norm2 x = |x 0| + |x 1| := rfl

/-- `l1Norm2` is globally `2`-Lipschitz and hence locally Lipschitz everywhere. -/
theorem locallyLipschitz_l1Norm2 : LocallyLipschitz l1Norm2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ ?_).locallyLipschitz
  rw [NNReal.coe_ofNat, Real.dist_eq, dist_eq_norm, l1Norm2_apply, l1Norm2_apply]
  have h0 : |(|x 0| - |y 0|)| ≤ ‖x - y‖ :=
    (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans (abs_sub_apply_le_norm x y 0)
  have h1 : |(|x 1| - |y 1|)| ≤ ‖x - y‖ :=
    (abs_abs_sub_abs_le_abs_sub (x 1) (y 1)).trans (abs_sub_apply_le_norm x y 1)
  have htri : |(|x 0| + |x 1|) - (|y 0| + |y 1|)| ≤
      |(|x 0| - |y 0|)| + |(|x 1| - |y 1|)| := by
    rw [show (|x 0| + |x 1|) - (|y 0| + |y 1|) = (|x 0| - |y 0|) + (|x 1| - |y 1|) by ring]
    exact abs_add_le _ _
  linarith

/-- Every initial sublevel set `initialLevelSet l1Norm2 x₀` is bounded. -/
theorem isBounded_initialLevelSet_l1Norm2 (x₀ : Euc 2) :
    Bornology.IsBounded (initialLevelSet l1Norm2 x₀) := by
  have hr : 0 ≤ l1Norm2 x₀ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine (Metric.isBounded_closedBall (x := (0 : Euc 2)) (r := l1Norm2 x₀)).subset fun x hx ↦ ?_
  rw [mem_initialLevelSet_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (l1Norm2 x₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have hle : |x 0| ^ 2 + |x 1| ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
    exact hle.trans (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hx 2)
  exact (abs_le_of_sq_le_sq' hsq hr).2

/-- `l1Norm2` is not Fréchet differentiable at the origin `0`. -/
theorem not_differentiableAt_l1Norm2_zero : ¬ DifferentiableAt ℝ l1Norm2 0 := by
  intro hd
  have hline : HasDerivAt (fun t : ℝ ↦ t • vec2 1 0) (vec2 1 0) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (vec2 1 0)
  have hcomp : HasDerivAt (fun t : ℝ ↦ l1Norm2 (t • vec2 1 0))
      (fderiv ℝ l1Norm2 0 (vec2 1 0)) 0 := by
    have hf0 : HasFDerivAt l1Norm2 (fderiv ℝ l1Norm2 0) ((0 : ℝ) • vec2 1 0) := by
      simpa only [zero_smul] using hd.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  have habs : HasDerivAt (fun t : ℝ ↦ |t|) (fderiv ℝ l1Norm2 0 (vec2 1 0)) 0 := by
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    simp [l1Norm2_apply, vec2]
  set c := fderiv ℝ l1Norm2 0 (vec2 1 0)
  have hseq_pos : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop
      (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · exact Set.mem_compl_singleton_iff.2 (by positivity)
  have hseq_neg : Filter.Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) Filter.atTop
      (nhdsWithin 0 ({0}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ?_⟩
    · simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    · exact Set.mem_compl_singleton_iff.2 (neg_ne_zero.2 (by positivity))
  have hc1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds c) := by
    refine (habs.tendsto_slope_zero.comp hseq_pos).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rw [zero_add, abs_zero, sub_zero, abs_of_pos hk, smul_eq_mul, inv_mul_cancel₀ hk.ne']
  have hcm1 : Filter.Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) Filter.atTop (nhds c) := by
    refine (habs.tendsto_slope_zero.comp hseq_neg).congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rw [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos hk, smul_eq_mul, inv_neg, neg_mul,
      inv_mul_cancel₀ hk.ne']
  have hc_eq1 : c = 1 := tendsto_nhds_unique hc1 tendsto_const_nhds
  have hc_eqm1 : c = -1 := tendsto_nhds_unique hcm1 tendsto_const_nhds
  linarith

private lemma hasStrictFDerivAt_l1Norm2_pos (w : Euc 2) (hw0 : 0 < w 0) (hw1 : 0 < w 1) :
    HasStrictFDerivAt l1Norm2 (InnerProductSpace.toDual ℝ (Euc 2) (vec2 1 1)) w := by
  let L : Euc 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 2) (vec2 1 1)
  refine L.hasStrictFDerivAt.congr_of_eventuallyEq ?_
  set r : ℝ := min (w 0) (w 1)
  have hr : 0 < r := lt_min hw0 hw1
  filter_upwards [Metric.ball_mem_nhds w hr] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hd0 : |y 0 - w 0| < r := (abs_sub_apply_le_norm y w 0).trans_lt hy
  have hd1 : |y 1 - w 1| < r := (abs_sub_apply_le_norm y w 1).trans_lt hy
  have hy0 : 0 < y 0 := by linarith [(abs_lt.1 hd0).1, min_le_left (w 0) (w 1)]
  have hy1 : 0 < y 1 := by linarith [(abs_lt.1 hd1).1, min_le_right (w 0) (w 1)]
  simp only [l1Norm2_apply, abs_of_pos hy0, abs_of_pos hy1, L,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    vec2_zero, vec2_one, RCLike.inner_apply, conj_trivial, mul_one]

private lemma hasStrictFDerivAt_l1Norm2_neg (w : Euc 2) (hw0 : w 0 < 0) (hw1 : w 1 < 0) :
    HasStrictFDerivAt l1Norm2 (InnerProductSpace.toDual ℝ (Euc 2) (vec2 (-1) (-1))) w := by
  let L : Euc 2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 2) (vec2 (-1) (-1))
  refine L.hasStrictFDerivAt.congr_of_eventuallyEq ?_
  set r : ℝ := min (-w 0) (-w 1)
  have hr : 0 < r := lt_min (neg_pos.2 hw0) (neg_pos.2 hw1)
  filter_upwards [Metric.ball_mem_nhds w hr] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hd0 : |y 0 - w 0| < r := (abs_sub_apply_le_norm y w 0).trans_lt hy
  have hd1 : |y 1 - w 1| < r := (abs_sub_apply_le_norm y w 1).trans_lt hy
  have hy0 : y 0 < 0 := by linarith [(abs_lt.1 hd0).2, min_le_left (-w 0) (-w 1)]
  have hy1 : y 1 < 0 := by linarith [(abs_lt.1 hd1).2, min_le_right (-w 0) (-w 1)]
  simp only [l1Norm2_apply, abs_of_neg hy0, abs_of_neg hy1, L,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
    vec2_zero, vec2_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma ones_mem_clarkeGradSet_l1Norm2_zero :
    vec2 1 1 ∈ NonsmoothOptimization.clarkeGradSet l1Norm2 0 := by
  let u : ℕ → Euc 2 := fun k ↦ ((k : ℝ) + 1)⁻¹ • vec2 1 1
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (vec2 1 1)
  refine mem_clarkeGradSet_of_tendsto locallyLipschitz_l1Norm2 hu (fun k ↦ ?_) tendsto_const_nhds
  have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  have hstrict := hasStrictFDerivAt_l1Norm2_pos (u k) (by simp [u, hk]) (by simp [u, hk])
  rw [hstrict.clarkeGradSet_eq_singleton]
  exact Set.mem_singleton _

private lemma neg_ones_mem_clarkeGradSet_l1Norm2_zero :
    vec2 (-1) (-1) ∈ NonsmoothOptimization.clarkeGradSet l1Norm2 0 := by
  let u : ℕ → Euc 2 := fun k ↦ ((k : ℝ) + 1)⁻¹ • vec2 (-1) (-1)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    simpa [u, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (vec2 (-1) (-1))
  refine mem_clarkeGradSet_of_tendsto locallyLipschitz_l1Norm2 hu (fun k ↦ ?_) tendsto_const_nhds
  have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  have hstrict := hasStrictFDerivAt_l1Norm2_neg (u k)
    (by simp [u]; linarith) (by simp [u]; linarith)
  rw [hstrict.clarkeGradSet_eq_singleton]
  exact Set.mem_singleton _

/-- The Clarke subdifferential `clarkeGradSet l1Norm2 0` at the nonsmooth minimizer `0` is
nontrivial. -/
theorem nontrivial_clarkeGradSet_l1Norm2_zero :
    (NonsmoothOptimization.clarkeGradSet l1Norm2 0).Nontrivial := by
  refine ⟨vec2 1 1, ones_mem_clarkeGradSet_l1Norm2_zero,
    vec2 (-1) (-1), neg_ones_mem_clarkeGradSet_l1Norm2_zero, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : Euc 2 ↦ v 0) h
  norm_num [vec2] at h0

/-- Exact characterization of Clarke stationary points of `l1Norm2`: `IsClarkeStationary l1Norm2 x`
holds if and only if `x = 0`. -/
theorem isClarkeStationary_l1Norm2_iff (x : Euc 2) :
    IsClarkeStationary l1Norm2 x ↔ x = 0 := by
  refine ⟨fun hstat ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hx_ne
    have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hx_ne
      ext j; fin_cases j <;> simp [hboth.1, hboth.2]
    obtain ⟨j, hj, hj_cases⟩ : ∃ j : Fin 2, x j ≠ 0 ∧ (j = 0 ∨ j = 1) := by
      rcases hcoord with h0 | h1
      · exact ⟨0, h0, Or.inl rfl⟩
      · exact ⟨1, h1, Or.inr rfl⟩
    let sgn : ℝ := if 0 < x j then -1 else 1
    let d : Euc 2 := if j = 0 then vec2 sgn 0 else vec2 0 sgn
    have hr : 0 < |x j| / 2 := half_pos (abs_pos.2 hj)
    have hslope : ∀ᶠ p : Euc 2 × ℝ in nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0),
        (((l1Norm2 (p.1 + p.2 • d) - l1Norm2 p.1) / p.2 : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by
      have hmem : Metric.ball x (|x j| / 2) ×ˢ Set.Ioo (0 : ℝ) (|x j| / 4) ∈
          nhds x ×ˢ nhdsWithin 0 (Set.Ioi 0) :=
        Filter.prod_mem_prod (Metric.ball_mem_nhds x hr)
          (Ioo_mem_nhdsGT (by positivity : 0 < |x j| / 4))
      filter_upwards [hmem] with ⟨y, t⟩ ⟨hy, ht0, ht_lt⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hyj_diff : |y j - x j| < |x j| / 2 := (abs_sub_apply_le_norm y x j).trans_lt hy
      have hdiff_eq : l1Norm2 (y + t • d) - l1Norm2 y = -t := by
        have coord_eq : |y j + t * sgn| - |y j| = -t := by
          rcases lt_or_gt_of_ne hj with hneg | hpos
          · have hsgn : sgn = 1 := by simp [sgn, not_lt_of_gt hneg]
            rw [hsgn, mul_one]
            have hxj_abs : |x j| = -x j := abs_of_neg hneg
            have hyj_neg : y j < x j / 2 := by linarith [(abs_lt.1 hyj_diff).2, hxj_abs]
            have hsum_neg : y j + t < 0 := by linarith
            rw [abs_of_neg hsum_neg, abs_of_neg (by linarith : y j < 0)]
            ring
          · have hsgn : sgn = -1 := by simp [sgn, hpos]
            rw [hsgn, mul_neg_one]
            have hxj_abs : |x j| = x j := abs_of_pos hpos
            have hyj_pos : x j / 2 < y j := by linarith [(abs_lt.1 hyj_diff).1, hxj_abs]
            have hsum_pos : 0 < y j - t := by linarith
            rw [sub_eq_add_neg, ← sub_eq_add_neg (y j) t, abs_of_pos hsum_pos,
              abs_of_pos (by linarith : 0 < y j)]
            ring
        rcases hj_cases with rfl | rfl
        · have hd0 : d = vec2 sgn 0 := rfl
          simp only [l1Norm2_apply, hd0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_zero, vec2_one, mul_zero, add_zero]
          linarith [coord_eq]
        · have hd1 : d = vec2 0 sgn := rfl
          simp only [l1Norm2_apply, hd1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            vec2_zero, vec2_one, mul_zero, add_zero]
          linarith [coord_eq]
      dsimp only
      rw [hdiff_eq, neg_div, div_self ht0.ne']
    have hneBot : (nhds x ×ˢ nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
      Filter.prod_neBot.2 ⟨inferInstance, nhdsWithin_Ioi_neBot le_rfl⟩
    have hdir_eq : VariationalAnalysis.clarkeDirDeriv l1Norm2 x d = ((-1 : ℝ) : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_congr hslope, Filter.limsup_const]
    have hnonneg := (isClarkeStationary_iff_forall_clarkeDirDeriv_nonneg.1 hstat) d
    rw [hdir_eq, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hnonneg
    norm_num at hnonneg
  · subst hx
    refine isClarkeStationary_of_isLocalMin (Filter.Eventually.of_forall fun y ↦ ?_)
    change l1Norm2 0 ≤ l1Norm2 y
    simp only [l1Norm2_apply, PiLp.zero_apply, abs_zero, add_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

private lemma discreteGradient_l1Norm2_nonneg_quadrant {x : Euc 2} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1)
    {lam : ℝ} (hlam : 0 < lam) :
    discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 = vec2 1 1 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hg1 : discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 1 = 1 := by
    rw [discreteGradient_apply_of_ne l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 h10]
    have hp1 : dgEvalPoint x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 (1 : Fin 2).castSucc =
        vec2 (x 0 + lam + lam ^ 2) (x 1) := by
      ext m; fin_cases m <;> simp [dgEvalPoint_def, dgOffsetVec_apply, vec2]
    have hp2 : dgEvalPoint x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 (1 : Fin 2).succ =
        vec2 (x 0 + lam + lam ^ 2) (x 1 + lam ^ 2) := by
      ext m; fin_cases m <;> simp [dgEvalPoint_def, dgOffsetVec_apply, vec2]
    have ha : 0 ≤ x 0 + lam + lam ^ 2 := by positivity
    have hb : 0 ≤ x 1 + lam ^ 2 := by positivity
    rw [hp1, hp2]
    simp only [l1Norm2_apply, vec2_zero, vec2_one, abs_of_nonneg ha, abs_of_nonneg hx1,
      abs_of_nonneg hb, one_pow, mul_one]
    have hlam2 : lam ^ 2 ≠ 0 := (sq_pos_of_pos hlam).ne'
    field_simp
    ring
  have hg0 : discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 0 = 1 := by
    rw [discreteGradient_apply_self]
    have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 m *
          vec2 1 0 m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      fin_cases m
      · exact (hm0 rfl).elim
      · simp [vec2]
    have hx_add : x + lam • vec2 1 0 = vec2 (x 0 + lam) (x 1) := by
      ext m; fin_cases m <;> simp [vec2]
    have ha : 0 ≤ x 0 + lam := by positivity
    rw [hsum, mul_zero, sub_zero, hx_add]
    simp only [l1Norm2_apply, vec2_zero, vec2_one, abs_of_nonneg ha, abs_of_nonneg hx0,
      abs_of_nonneg hx1, mul_one]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  ext m; fin_cases m
  · exact hg0
  · exact hg1

private lemma discreteGradient_l1Norm2_neg_quadrant {x : Euc 2} {lam : ℝ} (hlam : 0 < lam)
    (hx0 : x 0 + lam + lam ^ 2 < 0) (hx1 : x 1 + lam ^ 2 < 0) :
    discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 =
      vec2 (-1) (-1) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hg1 : discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 1 = -1 := by
    rw [discreteGradient_apply_of_ne l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 h10]
    have hp1 : dgEvalPoint x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 (1 : Fin 2).castSucc =
        vec2 (x 0 + lam + lam ^ 2) (x 1) := by
      ext m; fin_cases m <;> simp [dgEvalPoint_def, dgOffsetVec_apply, vec2]
    have hp2 : dgEvalPoint x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 (1 : Fin 2).succ =
        vec2 (x 0 + lam + lam ^ 2) (x 1 + lam ^ 2) := by
      ext m; fin_cases m <;> simp [dgEvalPoint_def, dgOffsetVec_apply, vec2]
    have hx1_neg : x 1 < 0 := by linarith
    rw [hp1, hp2]
    simp only [l1Norm2_apply, vec2_zero, vec2_one, abs_of_neg hx0, abs_of_neg hx1_neg,
      abs_of_neg hx1, one_pow, mul_one]
    have hlam2 : lam ^ 2 ≠ 0 := hlam2_pos.ne'
    field_simp
    ring
  have hg0 : discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 0 = -1 := by
    rw [discreteGradient_apply_self]
    have hsum : ∑ m ∈ Finset.univ.erase (0 : Fin 2),
        discreteGradient l1Norm2 x (vec2 1 0) (vec2 1 1) (fun t ↦ t ^ 2) lam 1 0 m *
          vec2 1 0 m = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.ne_of_mem_erase hm
      fin_cases m
      · exact (hm0 rfl).elim
      · simp [vec2]
    have hx_add : x + lam • vec2 1 0 = vec2 (x 0 + lam) (x 1) := by
      ext m; fin_cases m <;> simp [vec2]
    have hx0_neg : x 0 < 0 := by linarith
    have hx0_lam_neg : x 0 + lam < 0 := by linarith
    have hx1_neg : x 1 < 0 := by linarith
    rw [hsum, mul_zero, sub_zero, hx_add]
    simp only [l1Norm2_apply, vec2_zero, vec2_one, abs_of_neg hx0_lam_neg, abs_of_neg hx0_neg,
      abs_of_neg hx1_neg, mul_one]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
    ring
  ext m; fin_cases m
  · exact hg0
  · exact hg1

/-- End-to-end intended-domain nonsmooth `Fin 2` benchmark for the coupled `DG-TPLiS` ->
`DG-MatCSG` -> `DG-Clarke` hierarchy on `l1Norm2`: starting from a non-stationary initial iterate
`x₀ ≠ 0` with a non-scalar sparse matrix parameter `B 0` (`B 0 ≠ 0` and `∀ c, B 0 ≠ c • 1`) and
genuine discrete-gradient evaluations via `discreteGradient l1Norm2` and `dgTplisInnerGrad l1Norm2`,
each coupled `DG-MatCSG` run executes a serious step (`k = 0`) followed by a matrix-conjugate
direction recomputation and enrichment step (`k = 1`) and stops finitely at `dgMatCSGStopIndex = 2`
with zero minimal-norm residual, while the induced `DG-Clarke` outer sequence strictly improves
`f (xOuter 0)` and converges to the unique Clarke stationary point `0`. -/
theorem exists_nonsmooth_fin2_dgMatCSG_clarke_benchmark :
    LocallyLipschitz l1Norm2 ∧
    (∀ u : Euc 2, Bornology.IsBounded (initialLevelSet l1Norm2 u)) ∧
    ¬ DifferentiableAt ℝ l1Norm2 0 ∧
    (NonsmoothOptimization.clarkeGradSet l1Norm2 0).Nontrivial ∧
    (∀ u : Euc 2, IsClarkeStationary l1Norm2 u ↔ u = 0) ∧
    ∃ (x₀ d₀ e₀ : Euc 2) (i₀ : Fin 2) (ϱ ε tLow μ₁ μ₂ ζ t₀ : ℝ) (p : ℕ)
      (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (δSeq εSeq lamOuter : ℕ → ℝ) (lamInner : ℕ → ℕ → ℝ)
      (xOuter : ℕ → Euc 2),
      ¬ IsClarkeStationary l1Norm2 x₀ ∧
      d₀ ∈ unitDirections 2 ∧ IsMaxAbsCoord d₀ i₀ ∧ e₀ ∈ hypercubeVertices 2 ∧
      B 0 ≠ 0 ∧ (∀ c : ℝ, B 0 ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ϱ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ tLow ∈ Set.Ioo (0 : ℝ) ε ∧
      0 < μ₁ ∧ μ₁ < μ₂ ∧ μ₂ < 1 ∧ ζ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < p ∧
      t₀ ∈ Set.Ioo tLow ε ∧
      (∀ ν, 0 < δSeq ν ∧ 0 < εSeq ν ∧ 0 < lamOuter ν) ∧
      Filter.Tendsto δSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto εSeq Filter.atTop (nhds 0) ∧
      Filter.Tendsto lamOuter Filter.atTop (nhds 0) ∧
      (∀ k i, 0 < lamInner k i) ∧
      (∀ k, Filter.Tendsto (lamInner k) Filter.atTop (nhds 0)) ∧
      xOuter 0 = x₀ ∧
      (∀ ν,
        let vHat₀ := discreteGradient l1Norm2 (xOuter ν) d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
        let vHatFresh : ℕ → Euc 2 → Euc 2 := fun _ y ↦
          discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
        let gInner : ℕ → Euc 2 → Euc 2 → Euc 2 → ℕ → Euc 2 := fun k x v d ↦
          dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
            (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)
        let xIn := dgMatCSGCoupledPoint l1Norm2 (xOuter ν) vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
          vHatFresh gInner
        let VIn := dgMatCSGCoupledSample l1Norm2 (xOuter ν) vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
          vHatFresh gInner
        let hVIn := nonempty_dgMatCSGCoupledSample l1Norm2 (xOuter ν) vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
          vHatFresh gInner
        ∃ hTerm : ∃ k, ‖minNormElem (VIn k) (hVIn k)‖ ≤ δSeq ν,
          xOuter (ν + 1) = dgMatCSGReturn xIn VIn hVIn (δSeq ν) hTerm ∧
          convexHull ℝ (VIn (dgMatCSGStopIndex VIn hVIn (δSeq ν) hTerm) : Set (Euc 2)) ⊆
            NonsmoothOptimization.goldsteinSubdiff l1Norm2 (εSeq ν) (xOuter (ν + 1)) +
              Metric.closedBall 0 0) ∧
      dgMatCSGCoupledIsSerious l1Norm2 x₀
        (discreteGradient l1Norm2 x₀ d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀)
        ϱ t₀ tLow μ₁ μ₂ p B
        (fun _ y ↦ discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀)
        (fun k x v d ↦ dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
          (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)) 0 = true ∧
      dgMatCSGCoupledIsSerious l1Norm2 x₀
        (discreteGradient l1Norm2 x₀ d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀)
        ϱ t₀ tLow μ₁ μ₂ p B
        (fun _ y ↦ discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀)
        (fun k x v d ↦ dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
          (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)) 1 = false ∧
      l1Norm2 (xOuter 1) < l1Norm2 (xOuter 0) ∧
      Filter.Tendsto xOuter Filter.atTop (nhds 0) ∧
      IsClarkeStationary l1Norm2 0 := by
  refine ⟨locallyLipschitz_l1Norm2, isBounded_initialLevelSet_l1Norm2,
    not_differentiableAt_l1Norm2_zero, nontrivial_clarkeGradSet_l1Norm2_zero,
    isClarkeStationary_l1Norm2_iff, ?_⟩
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.2 zero_lt_two
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let x₀ : Euc 2 := vec2 s2⁻¹ s2⁻¹
  let d₀ : Euc 2 := vec2 1 0
  let e₀ : Euc 2 := vec2 1 1
  let i₀ : Fin 2 := 0
  let ϱ : ℝ := 1 / 2; let ε : ℝ := 1 / 2; let tLow : ℝ := 1 / 8
  let μ₁ : ℝ := 1 / 4; let μ₂ : ℝ := 1 / 2; let ζ : ℝ := 1 / 4; let t₀ : ℝ := 1 / 4
  let p : ℕ := 1
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagScaleMatrix ![1 / 2, 0]
  let δSeq : ℕ → ℝ := fun ν ↦ ((ν : ℝ) + 1)⁻¹
  let εSeq : ℕ → ℝ := fun ν ↦ ((ν : ℝ) + 1)⁻¹
  let lamOuter : ℕ → ℝ := fun ν ↦ ((ν : ℝ) + 16)⁻¹
  let lamInner : ℕ → ℕ → ℝ := fun _ i ↦ ((i : ℝ) + 16)⁻¹
  let xOuter : ℕ → Euc 2
    | 0 => x₀
    | _ + 1 => 0
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : Euc 2 ↦ u 0) h
    simp only [x₀, vec2_zero, PiLp.zero_apply] at h0
    exact (inv_pos.2 hs2_pos).ne' h0
  have hx₀_not_stat : ¬ IsClarkeStationary l1Norm2 x₀ :=
    fun hs ↦ hx₀_ne ((isClarkeStationary_l1Norm2_iff x₀).1 hs)
  have hd₀_unit : d₀ ∈ unitDirections 2 := by
    rw [mem_unitDirections_iff, ← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
  have hi₀_max : IsMaxAbsCoord d₀ i₀ := isMaxAbsCoord_iff.2 fun j ↦ by
    fin_cases j <;> simp [d₀, i₀, vec2]
  have he₀_vert : e₀ ∈ hypercubeVertices 2 := mem_hypercubeVertices_iff.2 fun j ↦ by
    fin_cases j <;> simp [e₀, vec2]
  have hB0_ne : B 0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [B, diagScaleMatrix_def] at h00
  have hB0_not_scalar : ∀ c : ℝ, B 0 ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun c h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    norm_num [B, diagScaleMatrix_def] at h00 h11
    linarith
  have hinv_tendsto : Filter.Tendsto δSeq Filter.atTop (nhds 0) := by
    simpa [δSeq, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlam16_tendsto : Filter.Tendsto lamOuter Filter.atTop (nhds 0) := by
    have hshift := (Filter.tendsto_add_atTop_iff_nat 15).2 hinv_tendsto
    refine hshift.congr fun ν ↦ ?_
    dsimp [δSeq, lamOuter]; push_cast; ring_nf
  have hxOuter_tendsto : Filter.Tendsto xOuter Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    exact tendsto_const_nhds
  -- Key shared facts for the `DG-MatCSG` direction from `e₀ = (1, 1)`
  have he₀_norm : ‖e₀‖ = s2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num [s2]
  have he₀_ne : e₀ ≠ 0 := by rw [← norm_ne_zero_iff, he₀_norm]; exact hs2_pos.ne'
  have hfb_init : fallbackMatCSGDir ϱ e₀ (-e₀) = -e₀ := by
    have hle_true : ⟪e₀, -e₀⟫_ℝ ≤ -ϱ * Real.sqrt (‖e₀‖ ^ 2 * ‖-e₀‖ ^ 2) := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg, he₀_norm, hs2_sq,
        show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      norm_num [ϱ]
    rw [fallbackMatCSGDir_def]
    split_ifs
    rfl
  have hd_init_eq : dgMatCSGStepDir ϱ e₀ (-e₀) 0 true = -x₀ := by
    rw [dgMatCSGStepDir_true, hfb_init, normalizeDir_def, norm_neg, he₀_norm]
    ext j; fin_cases j <;> simp [x₀, e₀, vec2]
  -- Evaluate the `B 0`-updated direction at `0`: `dRaw1 = (-3/2, -1)`
  let dRaw1 : Euc 2 := vec2 (-3 / 2) (-1)
  have hdRaw1_eq : -e₀ + Matrix.toEuclideanLin (B 0) (-e₀) = dRaw1 := by
    ext j
    simp only [B, PiLp.add_apply, PiLp.neg_apply, map_neg, toEuclideanLin_diagScaleMatrix_apply]
    fin_cases j <;> norm_num [e₀, dRaw1, vec2]
  have hdRaw1_norm : ‖dRaw1‖ = Real.sqrt (13 / 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vec2]; norm_num
  have hfb_dRaw1 : fallbackMatCSGDir ϱ e₀ dRaw1 = dRaw1 := by
    have hin : ⟪e₀, dRaw1⟫_ℝ = -5 / 2 := by
      change ⟪vec2 1 1, vec2 (-3 / 2) (-1)⟫_ℝ = -5 / 2; rw [inner_vec2]; norm_num
    have hle_true : ⟪e₀, dRaw1⟫_ℝ ≤ -ϱ * Real.sqrt (‖e₀‖ ^ 2 * ‖dRaw1‖ ^ 2) := by
      rw [hin, he₀_norm, hs2_sq, hdRaw1_norm, Real.sq_sqrt (by norm_num)]
      have hrt : Real.sqrt (2 * (13 / 4 : ℝ)) < 5 :=
        (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      dsimp [ϱ]; linarith
    rw [fallbackMatCSGDir_def]
    split_ifs
    rfl
  let d1 : Euc 2 := normalizeDir dRaw1
  have hd1_coord0 : d1 0 < -1 / 2 := by
    rw [show d1 = ‖dRaw1‖⁻¹ • dRaw1 from rfl, PiLp.smul_apply, smul_eq_mul, hdRaw1_norm]
    change (Real.sqrt (13 / 4))⁻¹ * (-3 / 2) < -1 / 2
    have hrt_pos : 0 < Real.sqrt (13 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hrt_lt : Real.sqrt (13 / 4 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [inv_mul_eq_div, div_lt_iff₀ hrt_pos]; linarith
  have hd1_coord1 : d1 1 < -1 / 2 := by
    rw [show d1 = ‖dRaw1‖⁻¹ • dRaw1 from rfl, PiLp.smul_apply, smul_eq_mul, hdRaw1_norm]
    change (Real.sqrt (13 / 4))⁻¹ * (-1) < -1 / 2
    have hrt_pos : 0 < Real.sqrt (13 / 4 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    have hrt_lt : Real.sqrt (13 / 4 : ℝ) < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [inv_mul_eq_div, div_lt_iff₀ hrt_pos]; linarith
  have hd1_inner_neg : ⟪e₀, d1⟫_ℝ < 0 := by
    have hin : ⟪e₀, d1⟫_ℝ = d1 0 + d1 1 := by
      change ⟪vec2 1 1, d1⟫_ℝ = d1 0 + d1 1
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [vec2]
    linarith
  have hd1_l1_pos : 0 < l1Norm2 d1 := by
    rw [l1Norm2_apply]
    have h0 : 1 / 2 < |d1 0| := by rw [abs_of_neg (by linarith)]; linarith
    have h1 : 1 / 2 < |d1 1| := by rw [abs_of_neg (by linarith)]; linarith
    linarith
  -- Helper evaluating an enrichment step from `0` along any direction `u` with `u 0, u 1 < -1/2`
  have hzero_enrichment : ∀ (u : Euc 2) (lam : ℝ), 0 < lam →
      u 0 < -1 / 2 → u 1 < -1 / 2 → ⟪e₀, u⟫_ℝ < 0 → 0 < l1Norm2 u →
      let gSeq := dgTplisInnerGrad l1Norm2 0 e₀ u ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
        (fun _ t ↦ t ^ 2) (lamInner 1) (fun _ ↦ 1) (fun _ ↦ i₀)
      ∃ hT : ∃ i, DGTPLiSTerminatesAt l1Norm2 0 e₀ u t₀ tLow μ₁ μ₂ p gSeq i,
        dgTplisOutput l1Norm2 0 e₀ u t₀ tLow μ₁ μ₂ p gSeq hT = (vec2 (-1) (-1), false) := by
    intro u lam _ hu0 hu1 hu_in hu_l1 gSeq
    have hg0_eq : gSeq 0 = vec2 (-1) (-1) := by
      dsimp only [gSeq]
      rw [dgTplisInnerGrad_apply, dgTplisTrial_zero, zero_add]
      have hlam0_eq : lamInner 1 0 = 1 / 16 := by norm_num [lamInner]
      rw [hlam0_eq]
      refine discreteGradient_l1Norm2_neg_quadrant (by norm_num) ?_ ?_
      · simp only [PiLp.smul_apply, smul_eq_mul, t₀]; linarith
      · simp only [PiLp.smul_apply, smul_eq_mul, t₀]; linarith
    have henr0 : IsEnrichmentAt e₀ u μ₂ gSeq 0 := by
      rw [isEnrichmentAt_iff, hg0_eq]
      have hneg_eq : vec2 (-1) (-1) = -e₀ := by ext j; fin_cases j <;> simp [e₀, vec2]
      rw [hneg_eq, inner_neg_left]
      dsimp [μ₂]; linarith
    have hnot_ser0 : ¬ IsSeriousStepAt l1Norm2 0 e₀ u t₀ tLow μ₁ p 0 := by
      rw [isSeriousStepAt_iff, dgTplisAuxStep_zero, one_smul, zero_add]
      have hl0 : l1Norm2 0 = 0 := by simp [l1Norm2_apply]
      rw [hl0, sub_zero, mul_one]
      rintro ⟨hbad, _⟩
      have hrhs : μ₁ * ⟪e₀, u⟫_ℝ < 0 := mul_neg_of_pos_of_neg (by norm_num [μ₁]) hu_in
      linarith
    have hT : ∃ i, DGTPLiSTerminatesAt l1Norm2 0 e₀ u t₀ tLow μ₁ μ₂ p gSeq i :=
      ⟨0, Or.inr henr0⟩
    refine ⟨hT, ?_⟩
    have hfirst0 : dgTplisFirstStep l1Norm2 0 e₀ u t₀ tLow μ₁ μ₂ p gSeq hT = 0 := by
      by_contra hne
      exact not_dgTplisTerminatesAt_of_lt_dgTplisFirstStep l1Norm2 0 e₀ u t₀ tLow μ₁ μ₂ p gSeq hT
        (Nat.pos_of_ne_zero hne) (Or.inr henr0)
    rw [dgTplisOutput_def]
    dsimp only
    rw [hfirst0]
    split_ifs
    rw [hg0_eq]
  -- Evaluate `minNormElem {vec2 (-1) (-1), e₀} = 0`
  have hmin_pair_zero : ∀ hne : ({vec2 (-1) (-1), e₀} : Finset (Euc 2)).Nonempty,
      minNormElem ({vec2 (-1) (-1), e₀} : Finset (Euc 2)) hne = 0 := fun hne ↦ by
    symm
    refine minNormElem_unique _ hne 0 ?_ fun w _ ↦ by simp
    have hmid : (1 / 2 : ℝ) • vec2 (-1) (-1) + (1 / 2 : ℝ) • e₀ = 0 := by
      ext j; fin_cases j <;> norm_num [e₀, vec2]
    rw [← hmid]
    exact (convex_convexHull ℝ _ )
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  -- Check `ν = 0` explicitly (starting at `x₀`) and `ν + 1` (starting at `0`)
  have hStage0 :
      let vHat₀ := discreteGradient l1Norm2 x₀ d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀
      let vHatFresh : ℕ → Euc 2 → Euc 2 := fun _ y ↦
        discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀
      let gInner : ℕ → Euc 2 → Euc 2 → Euc 2 → ℕ → Euc 2 := fun k x v d ↦
        dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
          (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)
      let xIn := dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
      let VIn := dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
      let hVIn := nonempty_dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
        vHatFresh gInner
      let isSer := dgMatCSGCoupledIsSerious l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
      isSer 0 = true ∧ isSer 1 = false ∧
      (∃ hTerm : ∃ k, ‖minNormElem (VIn k) (hVIn k)‖ ≤ δSeq 0,
        dgMatCSGReturn xIn VIn hVIn (δSeq 0) hTerm = 0 ∧
        convexHull ℝ (VIn (dgMatCSGStopIndex VIn hVIn (δSeq 0) hTerm) : Set (Euc 2)) ⊆
          NonsmoothOptimization.goldsteinSubdiff l1Norm2 (εSeq 0) 0 + Metric.closedBall 0 0) := by
    dsimp only
    have hlam0_pos : 0 < lamOuter 0 := by norm_num [lamOuter]
    have hvHat₀_eq :
        discreteGradient l1Norm2 x₀ d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀ = e₀ :=
      discreteGradient_l1Norm2_nonneg_quadrant (inv_pos.2 hs2_pos).le (inv_pos.2 hs2_pos).le
        hlam0_pos
    set vHat₀ := discreteGradient l1Norm2 x₀ d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀
    set vHatFresh : ℕ → Euc 2 → Euc 2 := fun _ y ↦
      discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter 0) 1 i₀
    set gInner : ℕ → Euc 2 → Euc 2 → Euc 2 → ℕ → Euc 2 := fun k x v d ↦
      dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
        (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)
    -- Step `k = 0`: serious step at `i = 0` moving `x₀` to `0`
    have hd0_eq : dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 =
        -x₀ := by
      change dgMatCSGStepDir ϱ vHat₀ (-vHat₀) 0 true = -x₀
      rw [hvHat₀_eq, hd_init_eq]
    have hser0 : IsSeriousStepAt l1Norm2 x₀ vHat₀ (-x₀) t₀ tLow μ₁ p 0 := by
      rw [isSeriousStepAt_iff, dgTplisAuxStep_zero, one_smul, add_neg_cancel, hvHat₀_eq]
      refine ⟨?_, by norm_num [tLow]⟩
      have hlx₀ : l1Norm2 x₀ = 2 * s2⁻¹ := by
        simp only [l1Norm2_apply, x₀, vec2_zero, vec2_one, abs_of_pos (inv_pos.2 hs2_pos)]
        ring
      have hin : ⟪e₀, -x₀⟫_ℝ = -2 * s2⁻¹ := by
        change ⟪vec2 1 1, -vec2 s2⁻¹ s2⁻¹⟫_ℝ = -2 * s2⁻¹
        rw [inner_neg_right, inner_vec2]; ring
      have hl0 : l1Norm2 0 = 0 := by simp [l1Norm2_apply]
      rw [hl0, hlx₀, hin]
      have hpos : 0 < s2⁻¹ := inv_pos.2 hs2_pos
      dsimp [μ₁]; linarith
    have hT0 : ∃ i, DGTPLiSTerminatesAt l1Norm2 x₀ vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
        (gInner 0 x₀ vHat₀ (-x₀)) i := ⟨0, Or.inl hser0⟩
    have hfirst0 : dgTplisFirstStep l1Norm2 x₀ vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
        (gInner 0 x₀ vHat₀ (-x₀)) hT0 = 0 := by
      by_contra hne
      exact not_dgTplisTerminatesAt_of_lt_dgTplisFirstStep l1Norm2 x₀ vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
        (gInner 0 x₀ vHat₀ (-x₀)) hT0 (Nat.pos_of_ne_zero hne) (Or.inl hser0)
    have hout0 : dgTplisOutput l1Norm2 x₀ vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
        (gInner 0 x₀ vHat₀ (-x₀)) hT0 = (0, true) := by
      rw [dgTplisOutput_def]; dsimp only
      rw [hfirst0]
      split_ifs
      rw [dgTplisAuxStep_zero, one_smul, add_neg_cancel]
    have hls0 : dgMatCSGLineSearchCall l1Norm2 x₀ vHat₀
        (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0)
        t₀ tLow μ₁ μ₂ p
        (gInner 0 x₀ vHat₀
          (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0)) =
        (0, true, 1) := by
      rw [hd0_eq, dgMatCSGLineSearchCall_of_terminates hT0, hout0, hfirst0, dgTplisAuxStep_zero]
    have his0 : dgMatCSGCoupledIsSerious l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 =
        true := by
      rw [dgMatCSGCoupledIsSerious_def]; dsimp only
      rw [dgMatCSGCoupledPoint_zero, dgMatCSGCoupledBase_zero, hls0]
    have hx1 : dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        0 := by
      rw [dgMatCSGCoupledPoint_succ]; dsimp only
      rw [dgMatCSGCoupledPoint_zero, dgMatCSGCoupledBase_zero, his0, dgMatCSGNextPoint_true, hls0]
    have hfresh0 : vHatFresh 0 0 = e₀ :=
      discreteGradient_l1Norm2_nonneg_quadrant le_rfl le_rfl hlam0_pos
    have hV1 : dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        {e₀} := by
      rw [dgMatCSGCoupledSample_succ]; dsimp only
      rw [hx1, his0, dgMatCSGNextSample_true, hfresh0]
    have hvHat1 : dgMatCSGCoupledBase l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        e₀ := by
      rw [dgMatCSGCoupledBase_succ]; dsimp only
      rw [hx1, his0, dgMatCSGNextBase_true, hfresh0]
    have hd1_eq : dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        d1 := by
      have hv1_min : minNormElem
          (dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          (nonempty_dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
            1) = e₀ := by
        generalize_proofs hne1
        revert hne1
        rw [hV1]
        intro hne1
        exact minNormElem_singleton_eq e₀
      have hdRaw1_step :
          dgMatCSGCoupledRawDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
            dRaw1 := by
        rw [dgMatCSGCoupledRawDir_succ]
        split_ifs
        rw [hv1_min, dgMatCSGCoupledRawDir_zero, hvHat₀_eq, hdRaw1_eq]
      rw [dgMatCSGCoupledDir_succ, his0, hvHat1, hdRaw1_step, dgMatCSGStepDir_true, hfb_dRaw1]
    -- Step `k = 1`: enrichment step at `0` along `d1`
    obtain ⟨hT1, hout1⟩ := hzero_enrichment d1 (lamOuter 0) hlam0_pos hd1_coord0 hd1_coord1
      hd1_inner_neg hd1_l1_pos
    have hls1_fst_snd :
        (dgMatCSGLineSearchCall l1Norm2
          (dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          (dgMatCSGCoupledBase l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          t₀ tLow μ₁ μ₂ p
          (gInner 1
            (dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
            (dgMatCSGCoupledBase l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
            (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1))).1 =
          vec2 (-1) (-1) ∧
        (dgMatCSGLineSearchCall l1Norm2
          (dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          (dgMatCSGCoupledBase l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
          t₀ tLow μ₁ μ₂ p
          (gInner 1
            (dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
            (dgMatCSGCoupledBase l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1)
            (dgMatCSGCoupledDir l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1))).2.1 =
          false := by
      rw [hx1, hvHat1, hd1_eq, dgMatCSGLineSearchCall_of_terminates hT1, hout1]
      exact ⟨rfl, rfl⟩
    have his1 : dgMatCSGCoupledIsSerious l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        false := by
      rw [dgMatCSGCoupledIsSerious_def]; exact hls1_fst_snd.2
    have hx2 : dgMatCSGCoupledPoint l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 2 =
        0 := by
      rw [dgMatCSGCoupledPoint_succ]; dsimp only
      rw [his1, dgMatCSGNextPoint_false, hx1]
    have hV2 : dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 2 =
        {vec2 (-1) (-1), e₀} := by
      rw [dgMatCSGCoupledSample_succ]; dsimp only
      rw [his1, hls1_fst_snd.1, hV1, dgMatCSGNextSample_false]
    set VIn := dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
    set hVIn := nonempty_dgMatCSGCoupledSample l1Norm2 x₀ vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
      vHatFresh gInner
    have hmin0 : ‖minNormElem (VIn 0) (hVIn 0)‖ = s2 := by
      have h0eq : VIn 0 = {e₀} := by
        dsimp only [VIn]; rw [dgMatCSGCoupledSample_zero, hvHat₀_eq]
      generalize_proofs hne0; revert hne0; rw [h0eq]; intro hne0
      rw [minNormElem_singleton_eq, he₀_norm]
    have hmin1 : ‖minNormElem (VIn 1) (hVIn 1)‖ = s2 := by
      generalize_proofs hne1; revert hne1; rw [hV1]; intro hne1
      rw [minNormElem_singleton_eq, he₀_norm]
    have hmin2 : ‖minNormElem (VIn 2) (hVIn 2)‖ = 0 := by
      generalize_proofs hne2; revert hne2; rw [hV2]; intro hne2
      rw [hmin_pair_zero, norm_zero]
    have hs2_gt : δSeq 0 < s2 := by
      have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
      simpa [δSeq, s2] using h1
    have hTerm0 : ∃ k, ‖minNormElem (VIn k) (hVIn k)‖ ≤ δSeq 0 :=
      ⟨2, by rw [hmin2]; dsimp [δSeq]; positivity⟩
    have hStop2 : dgMatCSGStopIndex VIn hVIn (δSeq 0) hTerm0 = 2 := by
      refine le_antisymm (dgMatCSGStopIndex_le VIn hVIn (δSeq 0) hTerm0
        (by rw [hmin2]; dsimp [δSeq]; positivity)) ?_
      by_contra hlt2
      have hcases : dgMatCSGStopIndex VIn hVIn (δSeq 0) hTerm0 = 0 ∨
          dgMatCSGStopIndex VIn hVIn (δSeq 0) hTerm0 = 1 := by omega
      have hspec := dgMatCSGStopIndex_spec VIn hVIn (δSeq 0) hTerm0
      rcases hcases with h0 | h1
      · rw [h0, hmin0] at hspec; linarith
      · rw [h1, hmin1] at hspec; linarith
    refine ⟨his0, his1, hTerm0, ?_, ?_⟩
    · rw [dgMatCSGReturn_def, hStop2, hx2]
    · rw [hStop2]
      change convexHull ℝ (VIn 2 : Set (Euc 2)) ⊆ _
      rw [hV2]
      refine (convexHull_min ?_ (convex_goldsteinSubdiff l1Norm2 (εSeq 0) 0)).trans fun w hw ↦
        ⟨w, hw, 0, by simp, add_zero w⟩
      intro g hg
      have hε0_nn : 0 ≤ εSeq 0 := by dsimp [εSeq]; positivity
      refine clarkeGradSet_subset_goldsteinSubdiff l1Norm2 hε0_nn 0 ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact neg_ones_mem_clarkeGradSet_l1Norm2_zero
      · exact ones_mem_clarkeGradSet_l1Norm2_zero
  -- Check `ν = m + 1` (starting at `0`, enriches at `k = 0` and stops at `k = 1`)
  have hStageSucc : ∀ m : ℕ,
      let ν := m + 1
      let vHat₀ := discreteGradient l1Norm2 0 d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
      let vHatFresh : ℕ → Euc 2 → Euc 2 := fun _ y ↦
        discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
      let gInner : ℕ → Euc 2 → Euc 2 → Euc 2 → ℕ → Euc 2 := fun k x v d ↦
        dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
          (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)
      let xIn := dgMatCSGCoupledPoint l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
      let VIn := dgMatCSGCoupledSample l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
      let hVIn := nonempty_dgMatCSGCoupledSample l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
        vHatFresh gInner
      ∃ hTerm : ∃ k, ‖minNormElem (VIn k) (hVIn k)‖ ≤ δSeq ν,
        dgMatCSGReturn xIn VIn hVIn (δSeq ν) hTerm = 0 ∧
        convexHull ℝ (VIn (dgMatCSGStopIndex VIn hVIn (δSeq ν) hTerm) : Set (Euc 2)) ⊆
          NonsmoothOptimization.goldsteinSubdiff l1Norm2 (εSeq ν) 0 + Metric.closedBall 0 0 := by
    intro m
    dsimp only
    set ν := m + 1
    have hlam_pos : 0 < lamOuter ν := by dsimp [lamOuter]; positivity
    have hvHat₀_eq :
        discreteGradient l1Norm2 0 d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀ = e₀ :=
      discreteGradient_l1Norm2_nonneg_quadrant le_rfl le_rfl hlam_pos
    set vHat₀ := discreteGradient l1Norm2 0 d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
    set vHatFresh : ℕ → Euc 2 → Euc 2 := fun _ y ↦
      discreteGradient l1Norm2 y d₀ e₀ (fun t ↦ t ^ 2) (lamOuter ν) 1 i₀
    set gInner : ℕ → Euc 2 → Euc 2 → Euc 2 → ℕ → Euc 2 := fun k x v d ↦
      dgTplisInnerGrad l1Norm2 x v d ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
        (fun _ t ↦ t ^ 2) (lamInner k) (fun _ ↦ 1) (fun _ ↦ i₀)
    have hd0_eq : dgMatCSGCoupledDir l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 =
        -x₀ := by
      change dgMatCSGStepDir ϱ vHat₀ (-vHat₀) 0 true = -x₀
      rw [hvHat₀_eq, hd_init_eq]
    have hnx₀_coord : -x₀ 0 < -1 / 2 := by
      simp only [x₀, vec2_zero]
      have hrt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      have hinv : (1 / 2 : ℝ) < s2⁻¹ := by
        rw [one_div]; exact inv_strictAnti₀ hs2_pos hrt
      linarith
    have hnx₀_in : ⟪e₀, -x₀⟫_ℝ < 0 := by
      change ⟪vec2 1 1, -vec2 s2⁻¹ s2⁻¹⟫_ℝ < 0
      rw [inner_neg_right, inner_vec2]
      have hpos : 0 < s2⁻¹ := inv_pos.2 hs2_pos
      linarith
    have hnx₀_l1 : 0 < l1Norm2 (-x₀) := by
      rw [l1Norm2_apply]; simp only [PiLp.neg_apply, abs_neg, x₀, vec2_zero, vec2_one]
      have hpos : 0 < s2⁻¹ := inv_pos.2 hs2_pos
      positivity
    -- Note `lamInner 0 = lamInner 1` definitionally
    obtain ⟨hT0, hout0⟩ := hzero_enrichment (-x₀) (lamOuter ν) hlam_pos
      (by simpa using hnx₀_coord) (by simpa [x₀] using hnx₀_coord) hnx₀_in hnx₀_l1
    have hls0_pair :
        (dgMatCSGLineSearchCall l1Norm2 0 vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
          (gInner 0 0 vHat₀ (-x₀))).1 = vec2 (-1) (-1) ∧
        (dgMatCSGLineSearchCall l1Norm2 0 vHat₀ (-x₀) t₀ tLow μ₁ μ₂ p
          (gInner 0 0 vHat₀ (-x₀))).2.1 = false := by
      have hg_eq : gInner 0 0 vHat₀ (-x₀) =
          dgTplisInnerGrad l1Norm2 0 e₀ (-x₀) ε μ₁ ζ t₀ (fun _ ↦ d₀) (fun _ ↦ e₀)
            (fun _ t ↦ t ^ 2) (lamInner 1) (fun _ ↦ 1) (fun _ ↦ i₀) := by
        ext i j; rw [hvHat₀_eq]
      rw [hg_eq, hvHat₀_eq, dgMatCSGLineSearchCall_of_terminates hT0, hout0]
      exact ⟨rfl, rfl⟩
    have his0 : dgMatCSGCoupledIsSerious l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 0 =
        false := by
      rw [dgMatCSGCoupledIsSerious_def]; dsimp only
      rw [dgMatCSGCoupledPoint_zero, dgMatCSGCoupledBase_zero, hd0_eq, hls0_pair.2]
    have hx1 : dgMatCSGCoupledPoint l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        0 := by
      rw [dgMatCSGCoupledPoint_succ]; dsimp only
      rw [dgMatCSGCoupledPoint_zero, his0, dgMatCSGNextPoint_false]
    have hV1 : dgMatCSGCoupledSample l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner 1 =
        {vec2 (-1) (-1), e₀} := by
      rw [dgMatCSGCoupledSample_succ]; dsimp only
      rw [dgMatCSGCoupledPoint_zero, dgMatCSGCoupledBase_zero, dgMatCSGCoupledSample_zero,
        hd0_eq, his0, hls0_pair.1, hvHat₀_eq, dgMatCSGNextSample_false]
    set VIn := dgMatCSGCoupledSample l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B vHatFresh gInner
    set hVIn := nonempty_dgMatCSGCoupledSample l1Norm2 0 vHat₀ ϱ t₀ tLow μ₁ μ₂ p B
      vHatFresh gInner
    have hmin0 : ‖minNormElem (VIn 0) (hVIn 0)‖ = s2 := by
      have h0eq : VIn 0 = {e₀} := by
        dsimp only [VIn]; rw [dgMatCSGCoupledSample_zero, hvHat₀_eq]
      generalize_proofs hne0; revert hne0; rw [h0eq]; intro hne0
      rw [minNormElem_singleton_eq, he₀_norm]
    have hmin1 : ‖minNormElem (VIn 1) (hVIn 1)‖ = 0 := by
      generalize_proofs hne1; revert hne1; rw [hV1]; intro hne1
      rw [hmin_pair_zero, norm_zero]
    have hδ_lt_s2 : δSeq ν < s2 := by
      have hle1 : δSeq ν ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [ν]; linarith)
      have h1lt : (1 : ℝ) < s2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
      exact hle1.trans_lt h1lt
    have hTerm1 : ∃ k, ‖minNormElem (VIn k) (hVIn k)‖ ≤ δSeq ν :=
      ⟨1, by rw [hmin1]; dsimp [δSeq]; positivity⟩
    have hStop1 : dgMatCSGStopIndex VIn hVIn (δSeq ν) hTerm1 = 1 := by
      refine le_antisymm (dgMatCSGStopIndex_le VIn hVIn (δSeq ν) hTerm1
        (by rw [hmin1]; dsimp [δSeq]; positivity)) ?_
      by_contra hlt1
      have h0 : dgMatCSGStopIndex VIn hVIn (δSeq ν) hTerm1 = 0 := by omega
      have hspec := dgMatCSGStopIndex_spec VIn hVIn (δSeq ν) hTerm1
      rw [h0, hmin0] at hspec; linarith
    refine ⟨hTerm1, ?_, ?_⟩
    · rw [dgMatCSGReturn_def, hStop1, hx1]
    · rw [hStop1]
      change convexHull ℝ (VIn 1 : Set (Euc 2)) ⊆ _
      rw [hV1]
      refine (convexHull_min ?_ (convex_goldsteinSubdiff l1Norm2 (εSeq ν) 0)).trans fun w hw ↦
        ⟨w, hw, 0, by simp, add_zero w⟩
      intro g hg
      have hε_nn : 0 ≤ εSeq ν := by dsimp [εSeq]; positivity
      refine clarkeGradSet_subset_goldsteinSubdiff l1Norm2 hε_nn 0 ?_
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact neg_ones_mem_clarkeGradSet_l1Norm2_zero
      · exact ones_mem_clarkeGradSet_l1Norm2_zero
  obtain ⟨his0, his1, hT0, hret0, hcov0⟩ := hStage0
  refine ⟨x₀, d₀, e₀, i₀, ϱ, ε, tLow, μ₁, μ₂, ζ, t₀, p, B, δSeq, εSeq, lamOuter, lamInner, xOuter,
    hx₀_not_stat, hd₀_unit, hi₀_max, he₀_vert, hB0_ne, hB0_not_scalar,
    by norm_num [ϱ], by norm_num [ε], by norm_num [tLow, ε],
    by norm_num [μ₁], by norm_num [μ₁, μ₂], by norm_num [μ₂],
    by norm_num [ζ], Nat.one_pos, by norm_num [t₀, tLow, ε],
    (fun ν ↦ ⟨by dsimp [δSeq]; positivity, by dsimp [εSeq]; positivity,
      by dsimp [lamOuter]; positivity⟩),
    hinv_tendsto, hinv_tendsto, hlam16_tendsto,
    (fun _ _ ↦ by dsimp [lamInner]; positivity),
    (fun _ ↦ hlam16_tendsto), rfl, ?_, his0, his1, ?_, hxOuter_tendsto,
    (isClarkeStationary_l1Norm2_iff 0).2 rfl⟩
  · intro ν
    cases ν with
    | zero => exact ⟨hT0, hret0.symm, hcov0⟩
    | succ m =>
      obtain ⟨hTm, hretm, hcovm⟩ := hStageSucc m
      exact ⟨hTm, hretm.symm, hcovm⟩
  · change l1Norm2 0 < l1Norm2 x₀
    simp only [l1Norm2_apply, PiLp.zero_apply, abs_zero, add_zero, x₀, vec2_zero, vec2_one,
      abs_of_pos (inv_pos.2 hs2_pos)]
    have hpos : 0 < s2⁻¹ := inv_pos.2 hs2_pos
    positivity

end NonsmoothFin2Benchmark

end Papers.arxiv_2606_29084
