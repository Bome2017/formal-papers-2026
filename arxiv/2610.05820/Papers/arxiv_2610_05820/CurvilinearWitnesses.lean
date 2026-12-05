module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Kieran Ricardo, Oswald
   Knoth, Peter Spichtinger, Hendrik Ranocha, "Entropy-Stable and Well-Balanced Discontinuous
   Galerkin Methods for the Compressible Euler Equations in Vector-Invariant Form",
   arXiv:2610.05820, https://arxiv.org/abs/2610.05820. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.NonconservativeFlux
public import Papers.arxiv_2610_05820.CurvilinearDGSEM
public import Papers.arxiv_2610_05820.DGSEMOperators
public import Papers.arxiv_2610_05820.Defs
public import Papers.arxiv_2610_05820.HydrostaticBalance
public import Papers.arxiv_2610_05820.RiemannSolvers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_05820.ConservativeAndStableFluxes

/-!
# Concrete Non-Vacuous Kopriva Curvilinear Mesh Witnesses

Instantiates Theorem 7.1 (`thm_dgsem_curvilinear`), periodic ETEC dual conservation
(Subsection 8.1), and Section 8.2 curvilinear hydrostatic well-balancedness on concrete
non-degenerate `P = 2` and `P = 3` Kopriva curvilinear GLL meshes (`arXiv:2610.05820`,
`2_vector_invariant_form.tex`, Section 7, and `3_numerical_examples.tex`, Subsections 8.1–8.2),
under standard Lean axioms.

## Formalization Notes
None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2610_05820

open NumericalAnalysis.SummationByParts
open NumericalAnalysis.DiscontinuousGalerkin (gllRefWeights gllRefWeights_pos)
open Polynomial

private lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma etecNonconsMat_comm (cp : ℝ) (l : Fin 2) (uL uR : Fin 5 → ℝ) :
    etecNonconsMat cp l uR uL = etecNonconsMat cp l uL uR := by
  rw [etecNonconsMat_apply, etecNonconsMat_apply, tecNonconsMat_apply, tecNonconsMat_apply,
    densityWeightedVel_comm 0, densityWeightedVel_comm 1, etecThetaFlux_comm]

private lemma tensorDiff_gll2_line {P : ℕ} (hP : 2 ≤ P) (a b c : ℝ) (α : Fin 2)
    (F : (Fin 2 → Fin (P + 1)) → ℝ) (idx : Fin 2 → Fin (P + 1))
    (hF : ∀ r : Fin (P + 1), F (Function.update idx α r) =
      a + b * gllRefNodes P r + c * (gllRefNodes P r) ^ 2) :
    tensorDiff (gllDiffMatrix P) α F idx = b + 2 * c * gllRefNodes P (idx α) := by
  let p : ℝ[X] := C a + C b * X + C c * X ^ 2
  have hp_deg : p.natDegree ≤ P := by
    have h1 : (C a + C b * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_C a).le.trans (by omega))
        ((natDegree_mul_le.trans (add_le_add (natDegree_C b).le natDegree_X_le)).trans
          (by norm_num)))
    have h2 : (C c * X ^ 2).natDegree ≤ 2 := natDegree_mul_le.trans (by simp)
    exact ((natDegree_add_le _ _).trans (max_le (h1.trans (by norm_num)) h2)).trans hP
  have hmul := congrFun (gllDiffMatrix_mulVec_eval_poly hp_deg) (idx α)
  have heval : ∀ r, p.eval (gllRefNodes P r) = F (Function.update idx α r) := fun r ↦ by
    simp only [p, eval_add, eval_C, eval_mul, eval_X, eval_pow]; exact (hF r).symm
  rw [Matrix.mulVec, dotProduct] at hmul
  simp_rw [heval] at hmul
  rw [← tensorDiff_apply] at hmul
  rw [hmul]
  simp only [p, derivative_add, derivative_C, derivative_mul, derivative_X, derivative_pow,
    Nat.cast_ofNat, eval_add, eval_C, eval_mul, eval_X, eval_pow, eval_zero, eval_one]
  ring

/-! ### 1. Two-Element Curved Kopriva Mesh Witness (Theorem 7.1) -/

/-- `x`-coordinate map of a 2-element curved `P = 2` Kopriva mesh with an oblique shared interior
interface (`e = 0` on the left, `e = 1` on the right). -/
noncomputable def twoElemMapX (e : Fin 2) (idx : Fin 2 → Fin 3) : ℝ :=
  let ξ := gllRefNodes 2 (idx 0); let η := gllRefNodes 2 (idx 1)
  if e = 0 then 500 * (1 + ξ) + 50 * (1 + ξ) * η else 500 * (3 + ξ) + 50 * (1 - ξ) * η

/-- `y`-coordinate map of the 2-element curved `P = 2` Kopriva mesh. -/
noncomputable def twoElemMapY (_ : Fin 2) (idx : Fin 2 → Fin 3) : ℝ :=
  let ξ := gllRefNodes 2 (idx 0); let η := gllRefNodes 2 (idx 1)
  500 * (1 + η) + 50 * η ^ 2 + 50 * (1 - ξ ^ 2)

private lemma twoElemMap_interface_eq (j : Fin 3) :
    twoElemMapX 0 (faceNode2D 2 0 1 j) = twoElemMapX 1 (faceNode2D 2 0 0 j) ∧
    twoElemMapY 0 (faceNode2D 2 0 1 j) = twoElemMapY 1 (faceNode2D 2 0 0 j) := by
  have hL : gllRefNodes 2 (Fin.last 2) = 1 := gllRefNodes_last (by omega)
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [twoElemMapX, twoElemMapY, faceNode2D_self, faceNode2D_other 2 h01, ↓reduceIte,
    one_ne_zero, gllRefNodes_zero, hL]
  constructor <;> ring

private lemma twoElemJa_interface_eq (l : Fin 2) (j : Fin 3) :
    koprivaMetric2D (gllDiffMatrix 2) (twoElemMapX 0) (twoElemMapY 0) 0 l (faceNode2D 2 0 1 j) =
    koprivaMetric2D (gllDiffMatrix 2) (twoElemMapX 1) (twoElemMapY 1) 0 l
      (faceNode2D 2 0 0 j) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hupd (s : Fin 2) (r : Fin 3) :
      Function.update (faceNode2D 2 0 s j) 1 r = faceNode2D 2 0 s r := by
    ext α; fin_cases α
    · simp [faceNode2D_self]
    · simp
  have htX : tensorDiff (gllDiffMatrix 2) 1 (twoElemMapX 0) (faceNode2D 2 0 1 j) =
      tensorDiff (gllDiffMatrix 2) 1 (twoElemMapX 1) (faceNode2D 2 0 0 j) := by
    simp only [tensorDiff_apply, faceNode2D_other 2 h01]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hupd 1 r, hupd 0 r, (twoElemMap_interface_eq r).1]
  have htY : tensorDiff (gllDiffMatrix 2) 1 (twoElemMapY 0) (faceNode2D 2 0 1 j) =
      tensorDiff (gllDiffMatrix 2) 1 (twoElemMapY 1) (faceNode2D 2 0 0 j) := by
    simp only [tensorDiff_apply, faceNode2D_other 2 h01]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hupd 1 r, hupd 0 r, (twoElemMap_interface_eq r).2]
  rcases fin2_cases l with rfl | rfl <;>
    rw [koprivaMetric2D_apply, koprivaMetric2D_apply] <;>
    simp only [↓reduceIte, one_ne_zero]
  · exact htY
  · exact neg_inj.mpr htX

private lemma twoElemMap_derivs (e : Fin 2) (idx : Fin 2 → Fin 3) :
    tensorDiff (gllDiffMatrix 2) 0 (twoElemMapX e) idx =
      (if e = 0 then 500 + 50 * gllRefNodes 2 (idx 1) else 500 - 50 * gllRefNodes 2 (idx 1)) ∧
    tensorDiff (gllDiffMatrix 2) 1 (twoElemMapX e) idx =
      (if e = 0 then 50 * (1 + gllRefNodes 2 (idx 0)) else 50 * (1 - gllRefNodes 2 (idx 0))) ∧
    tensorDiff (gllDiffMatrix 2) 0 (twoElemMapY e) idx = -100 * gllRefNodes 2 (idx 0) ∧
    tensorDiff (gllDiffMatrix 2) 1 (twoElemMapY e) idx = 500 + 100 * gllRefNodes 2 (idx 1) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases fin2_cases e with rfl | rfl
    · simpa using tensorDiff_gll2_line le_rfl (500 + 50 * gllRefNodes 2 (idx 1))
        (500 + 50 * gllRefNodes 2 (idx 1)) 0 0 (twoElemMapX 0) idx fun r ↦ by
        simp only [twoElemMapX, ↓reduceIte, Function.update_self, Function.update_of_ne h01.symm]
        ring
    · simpa using tensorDiff_gll2_line le_rfl (1500 + 50 * gllRefNodes 2 (idx 1))
        (500 - 50 * gllRefNodes 2 (idx 1)) 0 0 (twoElemMapX 1) idx fun r ↦ by
        simp only [twoElemMapX, one_ne_zero, ↓reduceIte, Function.update_self,
          Function.update_of_ne h01.symm]
        ring
  · rcases fin2_cases e with rfl | rfl
    · simpa using tensorDiff_gll2_line le_rfl (500 * (1 + gllRefNodes 2 (idx 0)))
        (50 * (1 + gllRefNodes 2 (idx 0))) 0 1 (twoElemMapX 0) idx fun r ↦ by
        simp only [twoElemMapX, ↓reduceIte, Function.update_self, Function.update_of_ne h01]
        ring
    · simpa using tensorDiff_gll2_line le_rfl (500 * (3 + gllRefNodes 2 (idx 0)))
        (50 * (1 - gllRefNodes 2 (idx 0))) 0 1 (twoElemMapX 1) idx fun r ↦ by
        simp only [twoElemMapX, one_ne_zero, ↓reduceIte, Function.update_self,
          Function.update_of_ne h01]
        ring
  · simpa [show (2 : ℝ) * (-50) = -100 by norm_num] using tensorDiff_gll2_line le_rfl
      (500 * (1 + gllRefNodes 2 (idx 1)) + 50 * gllRefNodes 2 (idx 1) ^ 2 + 50) 0 (-50) 0
      (twoElemMapY e) idx fun r ↦ by
      simp only [twoElemMapY, Function.update_self, Function.update_of_ne h01.symm]; ring
  · simpa [show (2 : ℝ) * 50 = 100 by norm_num] using tensorDiff_gll2_line le_rfl
      (500 + 50 * (1 - gllRefNodes 2 (idx 0) ^ 2)) 500 50 1 (twoElemMapY e) idx fun r ↦ by
      simp only [twoElemMapY, Function.update_self, Function.update_of_ne h01]; ring

private lemma twoElemMap_jacobian_pos (e : Fin 2) (idx : Fin 2 → Fin 3) :
    let Ja := koprivaMetric2D (gllDiffMatrix 2) (twoElemMapX e) (twoElemMapY e)
    0 < Ja 0 0 idx * Ja 1 1 idx - Ja 0 1 idx * Ja 1 0 idx := by
  intro Ja
  simp only [Ja, koprivaMetric2D_apply, ↓reduceIte, one_ne_zero]
  have ⟨hX0, hX1, hY0, hY1⟩ := twoElemMap_derivs e idx
  have hξ := gllRefNodes_mem_Icc 2 (idx 0)
  have hη := gllRefNodes_mem_Icc 2 (idx 1)
  have h1 : 400 ≤ 500 + 100 * gllRefNodes 2 (idx 1) := by linarith [hη.1]
  have h2 : 450 ≤ 500 + 50 * gllRefNodes 2 (idx 1) := by linarith [hη.1]
  have h3 : 450 ≤ 500 - 50 * gllRefNodes 2 (idx 1) := by linarith [hη.2]
  rcases fin2_cases e with rfl | rfl <;> simp only [↓reduceIte, one_ne_zero] at hX0 hX1 <;>
    rw [hY1, hX0, hX1, hY0]
  · have h18 : 180000 ≤ (500 + 100 * gllRefNodes 2 (idx 1)) * (500 + 50 * gllRefNodes 2 (idx 1)) :=
      by nlinarith
    have hx0 : -(50 * (1 + gllRefNodes 2 (idx 0))) * -(-100 * gllRefNodes 2 (idx 0)) ≤ 10000 := by
      nlinarith [hξ.1, hξ.2]
    linarith
  · have h18 : 180000 ≤ (500 + 100 * gllRefNodes 2 (idx 1)) * (500 - 50 * gllRefNodes 2 (idx 1)) :=
      by nlinarith
    have hx1 : -(50 * (1 - gllRefNodes 2 (idx 0))) * -(-100 * gllRefNodes 2 (idx 0)) ≤ 10000 := by
      nlinarith [hξ.1, hξ.2]
    linarith

/-- Non-vacuous 2-element curved Kopriva mesh witness at `P = 2` with an oblique shared interior
interface (`e = 0, α = 0, side = 1` paired with `e = 1, α = 0, side = 0`) and slip-wall outer
boundaries:
1. Both elements satisfy `SatisfiesMetricIdentities`, have strictly positive Jacobians `J e idx > 0`
   and genuinely non-constant oblique metric terms (`Ja 0 0 0 ![0, 0] ≠ Ja 0 0 0 ![0, 2]`,
   `Ja 0 0 1 ![2, 0] ≠ 0`);
2. A non-rest admissible solution (`u₀ = ![1, 10, 1, 300, 0]`, `u₁ = ![2, 10, 1, 300, 0]`) realizes
   Theorem 7.1 with strictly negative thermodynamic entropy dissipation rate (`rate < 0`); and
3. On the same curved mesh with non-constant geopotentials `φ = 9.81 * Y`, both isothermal and
   isentropic hydrostatic rest states have `dgsemVolTerm = 0`, `dgsemSurfTerm = 0`, and `dut = 0`.
-/
theorem curvilinearMesh_twoElem_witness :
    let Ja := fun e : Fin 2 ↦ koprivaMetric2D (gllDiffMatrix 2) (twoElemMapX e) (twoElemMapY e)
    let J := fun e idx ↦ Ja e 0 0 idx * Ja e 1 1 idx - Ja e 0 1 idx * Ja e 1 0 idx
    let isBdry : Fin 2 × Fin 2 × Fin 2 → Bool := fun f ↦
      !((f.1 = 0 ∧ f.2.1 = 0 ∧ f.2.2 = 1) ∨ (f.1 = 1 ∧ f.2.1 = 0 ∧ f.2.2 = 0))
    let mate : Fin 2 × Fin 2 × Fin 2 × Fin 3 → Fin 2 × Fin 2 × Fin 2 × Fin 3 := fun x ↦
      if x.1 = 0 then (1, 0, 0, x.2.2.2) else (0, 0, 1, x.2.2.2)
    (∀ e, SatisfiesMetricIdentities (gllDiffMatrix 2) (Ja e)) ∧
    (∀ e idx, 0 < J e idx) ∧
    Ja 0 0 0 ![0, 0] ≠ Ja 0 0 0 ![0, 2] ∧
    Ja 0 0 1 ![2, 0] ≠ 0 ∧
    (∃ (u : Fin 2 → ℝ → (Fin 2 → Fin 3) → Fin 5 → ℝ)
       (dut : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ)
       (qExt : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ),
       (∀ e idx, u e 0 idx ∈ admissibleAugSet2D) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = false →
         qExt x.1 x.2.1 x.2.2.1 x.2.2.2 =
           u (mate x).1 0 (faceNode2D 2 (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = true →
         qExt x.1 x.2.1 x.2.2.1 x.2.2.2 = mirroredWallState
           (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
           (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))) ∧
       (∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) 0) ∧
       (∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000)
           etecFlux (etecNonconsMat 1004) (u e 0) idx + dgsemSurfTerm (Ja e) viPhysFlux
             (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
             (etecNonconsMat 1004) (gllRefWeights 2) (u e 0) (qExt e) idx = 0) ∧
       let rate := ∑ e : Fin 2, tensorInner (gllRefWeights 2)
         (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx)) (fun idx ↦ J e idx • dut e idx)
       HasDerivAt (fun τ ↦ ∑ e : Fin 2, tensorScalarInner (gllRefWeights 2) (J e)
         (fun idx ↦ thermoEntropy2D 1004 717 100000 (u e τ idx))) rate 0 ∧ rate < 0) ∧
    (∃ (C0 : ℝ) (qI qS : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ)
       (qExtI qExtS : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ),
       twoElemMapY 0 ![0, 0] ≠ twoElemMapY 0 ![0, 2] ∧
       (∀ e idx, qI e idx ∈ isothermalRestSet2D 1004 717 100000 250 C0) ∧
       (∀ e idx, qS e idx ∈ isentropicRestSet2D 1004 717 100000 300 1) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = false →
         qExtI x.1 x.2.1 x.2.2.1 x.2.2.2 =
           qI (mate x).1 (faceNode2D 2 (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = true →
         qExtI x.1 x.2.1 x.2.2.1 x.2.2.2 = mirroredWallState
           (qI x.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
           (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = false →
         qExtS x.1 x.2.1 x.2.2.1 x.2.2.2 =
           qS (mate x).1 (faceNode2D 2 (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2)) ∧
       (∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, isBdry (x.1, x.2.1, x.2.2.1) = true →
         qExtS x.1 x.2.1 x.2.2.1 x.2.2.2 = mirroredWallState
           (qS x.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
           (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))) ∧
       (∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux
           (etecNonconsMat 1004) (qI e) = 0 ∧
         dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec 1004 717 100000)
           (esNormalFlux 1004 717 100000) (etecNonconsMat 1004) (gllRefWeights 2)
           (qI e) (qExtI e) = 0) ∧
       (∀ e, dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux
           (etecNonconsMat 1004) (qS e) = 0 ∧
         dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec 1004 717 100000)
           (esNormalFlux 1004 717 100000) (etecNonconsMat 1004) (gllRefWeights 2)
           (qS e) (qExtS e) = 0)) := by
  intro Ja J isBdry mate
  have ⟨hcv, hcp, hp0, hT0, hθ0⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 ∧ (0 : ℝ) < 100000 ∧
      (0 : ℝ) < 250 ∧ (0 : ℝ) < 300 := by norm_num
  have hP : 1 ≤ 2 := by omega
  have hmetric : ∀ e, SatisfiesMetricIdentities (gllDiffMatrix 2) (Ja e) :=
    fun e ↦ satisfiesMetricIdentities_kopriva2D (gllDiffMatrix 2) (twoElemMapX e) (twoElemMapY e)
  have hJpos : ∀ e idx, 0 < J e idx := twoElemMap_jacobian_pos
  have hJa_nonconst : Ja 0 0 0 ![0, 0] ≠ Ja 0 0 0 ![0, 2] := by
    have ha := (twoElemMap_derivs 0 ![0, 0]).2.2.2
    have hb := (twoElemMap_derivs 0 ![0, 2]).2.2.2
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [Ja, koprivaMetric2D_apply, ↓reduceIte]
    rw [ha, hb]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, gllRefNodes_zero]
    rw [hlast, gllRefNodes_last hP]
    norm_num
  have hJa_oblique : Ja 0 0 1 ![2, 0] ≠ 0 := by
    have h := (twoElemMap_derivs 0 ![2, 0]).2.1
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [Ja, koprivaMetric2D_apply, ↓reduceIte, one_ne_zero]
    rw [h, Matrix.cons_val_zero, hlast, gllRefNodes_last hP]
    norm_num
  have hmate_mem : ∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3,
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      isBdry ((mate x).1, (mate x).2.1, (mate x).2.2.1) = false := fun x hx ↦ by
    rcases x with ⟨e, α, s, j⟩
    fin_cases e <;> fin_cases α <;> fin_cases s <;> simp [isBdry, mate] at hx ⊢
  have hmate_invol : ∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3,
      isBdry (x.1, x.2.1, x.2.2.1) = false → mate (mate x) = x := fun x hx ↦ by
    rcases x with ⟨e, α, s, j⟩
    fin_cases e <;> fin_cases α <;> fin_cases s <;> simp [isBdry, mate] at hx ⊢
  have hmate_wt : ∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3,
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      gllRefWeights 2 (mate x).2.2.2 = gllRefWeights 2 x.2.2.2 := fun x hx ↦ by
    rcases x with ⟨e, α, s, j⟩; fin_cases e <;> simp [mate]
  have hmate_norm : ∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 3,
      isBdry (x.1, x.2.1, x.2.2.1) = false →
      outwardNormal2D (Ja (mate x).1) (mate x).2.1 (mate x).2.2.1 (faceNode2D 2 (mate x).2.1
        (mate x).2.2.1 (mate x).2.2.2) = -outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
          (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2) := fun x hx ↦ by
    rcases x with ⟨e, α, s, j⟩
    rcases fin2_cases e with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;>
      rcases fin2_cases s with rfl | rfl <;>
      first
      | (simp [isBdry] at hx; done)
      | (ext l; simp only [mate, Ja, Pi.neg_apply, outwardNormal2D_apply, ↓reduceIte, one_ne_zero]
         rw [twoElemJa_interface_eq l j]; ring)
  have hthm := thm_dgsem_curvilinear hP hcv hcp hp0 isBdry mate Ja hmetric hmate_mem hmate_invol
    hmate_wt hmate_norm
  let u0 : Fin 5 → ℝ := ![1, 10, 1, 300, 0]
  let u1 : Fin 5 → ℝ := ![2, 10, 1, 300, 0]
  have hu0_adm : u0 ∈ admissibleAugSet2D :=
    mem_admissibleAugSet2D_iff.mpr ⟨by norm_num [u0], by norm_num [u0]⟩
  have hu1_adm : u1 ∈ admissibleAugSet2D :=
    mem_admissibleAugSet2D_iff.mpr ⟨by norm_num [u1], by norm_num [u1]⟩
  let uBase : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e _ ↦ if e = 0 then u0 else u1
  let qExt0 : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ := fun e α side j ↦
    if isBdry (e, α, side) = false then
      uBase (mate (e, α, side, j)).1 (faceNode2D 2 (mate (e, α, side, j)).2.1
        (mate (e, α, side, j)).2.2.1 (mate (e, α, side, j)).2.2.2)
    else
      mirroredWallState (uBase e (faceNode2D 2 α side j))
        (outwardNormal2D (Ja e) α side (faceNode2D 2 α side j))
  let dut : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e idx ↦ -(J e idx)⁻¹ •
    (dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux (etecNonconsMat 1004)
      (uBase e) idx + dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec 1004 717 100000)
      (esNormalFlux 1004 717 100000) (etecNonconsMat 1004) (gllRefWeights 2) (uBase e)
      (qExt0 e) idx)
  let u : Fin 2 → ℝ → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e τ idx ↦ uBase e idx + τ • dut e idx
  have hu_eq0 : ∀ e idx, u e 0 idx = uBase e idx := fun e idx ↦ by simp [u]
  have hu_fun : ∀ e, u e 0 = uBase e := fun e ↦ funext (hu_eq0 e)
  have hu_adm_0 : ∀ e idx, u e 0 idx ∈ admissibleAugSet2D := fun e idx ↦ by
    rw [hu_eq0]; rcases fin2_cases e with rfl | rfl <;> simp [uBase, hu0_adm, hu1_adm]
  have hdu : ∀ e idx, HasDerivAt (fun τ ↦ u e τ idx) (dut e idx) 0 := fun e idx ↦ by
    simpa [u] using ((hasDerivAt_id (0 : ℝ)).smul_const (dut e idx)).const_add (uBase e idx)
  have hsde : ∀ e idx, J e idx • dut e idx + dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000)
      etecFlux (etecNonconsMat 1004) (u e 0) idx + dgsemSurfTerm (Ja e) viPhysFlux
        (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000) (etecNonconsMat 1004)
        (gllRefWeights 2) (u e 0) (qExt0 e) idx = 0 := fun e idx ↦ by
    rw [hu_fun e]; dsimp only [dut]
    rw [smul_smul, mul_neg, mul_inv_cancel₀ (hJpos e idx).ne', neg_one_smul, add_assoc,
      neg_add_cancel]
  have hstab := hthm.1 J u dut qExt0 0 (fun x hx ↦ by simp [qExt0, hx, hu_eq0])
    (fun x hx ↦ by simp [qExt0, hx, hu_eq0]) hu_adm_0 hdu hsde
  have hrate_lt : (∑ e : Fin 2, tensorInner (gllRefWeights 2)
      (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx)) (fun idx ↦ J e idx • dut e idx))
      < 0 := by
    have hrate_decomp : (∑ e : Fin 2, tensorInner (gllRefWeights 2)
        (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx)) (fun idx ↦ J e idx • dut e idx))
        = (2⁻¹ : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 3 ↦
            isBdry (x.1, x.2.1, x.2.2.1) = false), gllRefWeights 2 x.2.2.2 *
            ((thermoEntropyVars 1004 717 100000 (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2) -
                thermoEntropyVars 1004 717 100000
                  (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
              esNormalFlux 1004 717 100000 (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
                (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2)
                (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)) -
              ((2⁻¹ : ℝ) • (thermoEntropyVars 1004 717 100000
                  (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)) +
                thermoEntropyVars 1004 717 100000 (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2))) ⬝ᵥ
                (∑ l : Fin 2, outwardNormal2D (Ja x.1) x.2.1 x.2.2.1
                  (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2) l • (etecNonconsMat 1004 l
                    (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
                    (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2) *ᵥ (viPhysNonconsVec 1004 717 100000 l
                      (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2) - viPhysNonconsVec 1004 717 100000 l
                        (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)))))) := by
      have hrate_sde : (∑ e : Fin 2, tensorInner (gllRefWeights 2)
          (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx))
          (fun idx ↦ J e idx • dut e idx)) = -∑ e : Fin 2, tensorInner (gllRefWeights 2)
            (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx))
            (dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux
              (etecNonconsMat 1004) (u e 0) + dgsemSurfTerm (Ja e) viPhysFlux
              (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
              (etecNonconsMat 1004) (gllRefWeights 2) (u e 0) (qExt0 e)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hsde' : (fun idx ↦ J e idx • dut e idx) = -(dgsemVolTerm (Ja e)
            (viPhysNonconsVec 1004 717 100000) etecFlux (etecNonconsMat 1004) (u e 0) +
            dgsemSurfTerm (Ja e) viPhysFlux (viPhysNonconsVec 1004 717 100000)
              (esNormalFlux 1004 717 100000) (etecNonconsMat 1004) (gllRefWeights 2) (u e 0)
              (qExt0 e)) := by
          funext idx; exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (hsde e idx))
        rw [hsde', ← neg_one_smul ℝ, tensorInner_smul_right, neg_one_mul]
      rw [hrate_sde]
      have hvol_surf : (∑ e : Fin 2, tensorInner (gllRefWeights 2)
          (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx))
          (dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux
            (etecNonconsMat 1004) (u e 0) + dgsemSurfTerm (Ja e) viPhysFlux
            (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
            (etecNonconsMat 1004) (gllRefWeights 2) (u e 0) (qExt0 e))) =
          ∑ x : Fin 2 × Fin 2 × Fin 2 × Fin 3, gllRefWeights 2 x.2.2.2 *
            nonconsOneSidedFaceTerm (thermoEntropyVars 1004 717 100000) (fun _ _ ↦ 0)
              (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
              (etecNonconsMat 1004) (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
              (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2)
              (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)) := by
        have hstep : ∀ e : Fin 2, tensorInner (gllRefWeights 2)
            (fun idx ↦ thermoEntropyVars 1004 717 100000 (u e 0 idx))
            (dgsemVolTerm (Ja e) (viPhysNonconsVec 1004 717 100000) etecFlux
              (etecNonconsMat 1004) (u e 0) + dgsemSurfTerm (Ja e) viPhysFlux
              (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
              (etecNonconsMat 1004) (gllRefWeights 2) (u e 0) (qExt0 e)) =
            ∑ α : Fin 2, ∑ s : Fin 2, ∑ j : Fin 3, gllRefWeights 2 j *
              nonconsOneSidedFaceTerm (thermoEntropyVars 1004 717 100000) (fun _ _ ↦ 0)
                (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
                (etecNonconsMat 1004) (u e 0 (faceNode2D 2 α s j)) (qExt0 e α s j)
                (outwardNormal2D (Ja e) α s (faceNode2D 2 α s j)) := fun e ↦ by
          rw [tensorInner_dgsemVolTerm_add_surfTerm hP (esNormalFlux 1004 717 100000)
            (etecNonconsMat 1004) (qExt0 e) (hmetric e)
            (fun l ↦ isNonconsEntropyConservative_etecFlux_thermoEntropy hcp hp0 l) (hu_adm_0 e)]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun s _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [nonconsOneSidedFaceTerm_apply]
          congr 1; refine congrArg (_ - ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
          rw [fluxPotential_thermoEntropy2D 1004 717 100000 l (hu_adm_0 e _)]
        simp_rw [hstep]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Fintype.sum_prod_type]
      rw [hvol_surf]
      have hsplit := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2 × Fin 3))
        (fun x ↦ isBdry (x.1, x.2.1, x.2.2.1) = false)
        (fun x ↦ gllRefWeights 2 x.2.2.2 *
          nonconsOneSidedFaceTerm (thermoEntropyVars 1004 717 100000) (fun _ _ ↦ 0)
            (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
            (etecNonconsMat 1004) (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
            (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2)
            (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)))).symm
      simp only [Bool.not_eq_false] at hsplit
      have hbdry0 : (∑ x ∈ Finset.univ.filter (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 3 ↦
            isBdry (x.1, x.2.1, x.2.2.1) = true), gllRefWeights 2 x.2.2.2 *
            nonconsOneSidedFaceTerm (thermoEntropyVars 1004 717 100000) (fun _ _ ↦ 0)
              (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
              (etecNonconsMat 1004) (u x.1 0 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))
              (qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2)
              (outwardNormal2D (Ja x.1) x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2))) =
          0 := Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [qExt0, hx, ↓reduceIte, Bool.true_eq_false, hu_eq0,
          wall_boundary_term_mirroredWallState, mul_zero]
      have hpair := sum_interior_face_pairing isBdry mate Ja (thermoEntropyVars 1004 717 100000)
        (fun _ _ ↦ 0) (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
        (etecNonconsMat 1004) (fun e idx ↦ u e 0 idx) qExt0 hmate_mem hmate_invol hmate_wt
        hmate_norm (fun x hx ↦ by simp [qExt0, hx, hu_eq0]) (esNormalFlux_swap_neg 1004 717 100000)
        (fun l a b ↦ etecNonconsMat_comm 1004 l a b)
      simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero] at hpair
      rw [hsplit, hbdry0, add_zero]; linarith
    rw [hrate_decomp]
    refine mul_neg_of_pos_of_neg (by norm_num) ?_
    have hx0_mem : ((0 : Fin 2), (0 : Fin 2), (1 : Fin 2), (0 : Fin 3)) ∈
        Finset.univ.filter (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 3 ↦
          isBdry (x.1, x.2.1, x.2.2.1) = false) := by simp [isBdry]
    have hsum0 : ∑ _x ∈ Finset.univ.filter (fun x : Fin 2 × Fin 2 × Fin 2 × Fin 3 ↦
        isBdry (x.1, x.2.1, x.2.2.1) = false), (0 : ℝ) = 0 := by simp
    conv_rhs => rw [← hsum0]
    refine Finset.sum_lt_sum ?_ ⟨(0, 0, 1, 0), hx0_mem, ?_⟩
    · intro x hx
      have hx_adm := hu_adm_0 x.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2)
      have hxext_adm : qExt0 x.1 x.2.1 x.2.2.1 x.2.2.2 ∈ admissibleAugSet2D := by
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [qExt0, hx', ↓reduceIte]
        rcases fin2_cases (mate x).1 with h0 | h1
        · simp [uBase, h0, hu0_adm]
        · simp [uBase, h1, hu1_adm]
      exact mul_nonpos_of_nonneg_of_nonpos (gllRefWeights_pos hP _).le
        (esNormalFlux_tadmor_thermoEntropy hcv hcp hp0 hx_adm hxext_adm _).2
    · have htad := (esNormalFlux_tadmor_thermoEntropy hcv hcp hp0 hu0_adm hu1_adm
        (outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0))).1
      have h0ext : qExt0 0 0 1 0 = u1 := by simp [qExt0, isBdry, mate, uBase]
      have h0int : u 0 0 (faceNode2D 2 0 1 0) = u0 := by rw [hu_eq0]; simp [uBase]
      rw [h0ext, h0int]
      have hval : (thermoEntropyVars 1004 717 100000 u1 - thermoEntropyVars 1004 717 100000 u0) ⬝ᵥ
          esNormalFlux 1004 717 100000 u0 u1 (outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0)) -
          ((2⁻¹ : ℝ) • (thermoEntropyVars 1004 717 100000 u0 +
            thermoEntropyVars 1004 717 100000 u1)) ⬝ᵥ (∑ l : Fin 2, outwardNormal2D (Ja 0) 0 1
              (faceNode2D 2 0 1 0) l • (etecNonconsMat 1004 l u0 u1 *ᵥ
                (viPhysNonconsVec 1004 717 100000 l u1 -
                  viPhysNonconsVec 1004 717 100000 l u0))) < 0 := by
        rw [htad]
        have hn0 : outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0) 0 = 400 := by
          simp only [outwardNormal2D_apply, one_ne_zero, ↓reduceIte, one_mul, Ja,
            koprivaMetric2D_apply]
          rw [(twoElemMap_derivs 0 (faceNode2D 2 0 1 0)).2.2.2,
            faceNode2D_other 2 (by decide), gllRefNodes_zero]
          norm_num
        have hn1 : outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0) 1 = -100 := by
          simp only [outwardNormal2D_apply, one_ne_zero, ↓reduceIte, one_mul, Ja,
            koprivaMetric2D_apply]
          rw [(twoElemMap_derivs 0 (faceNode2D 2 0 1 0)).2.1, faceNode2D_self]
          simp only [one_ne_zero, ↓reduceIte]
          rw [gllRefNodes_last hP]
          norm_num
        have hv : esNormalInterfaceVel 1004 717 100000 u0 u1
            (outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0)) = 3900 := by
          rw [esNormalInterfaceVel_apply, hn0, hn1]
          have hPi : exnerPressure 1004 717 100000 (u0 3) =
              exnerPressure 1004 717 100000 (u1 3) := by norm_num [u0, u1]
          rw [hPi, twoPointJump_self]
          norm_num [u0, u1, twoPointMean_apply, twoPointJump_apply]
        have hf0 : |esNormalFlux 1004 717 100000 u0 u1
            (outwardNormal2D (Ja 0) 0 1 (faceNode2D 2 0 1 0)) 0| = 3900 := by
          rw [esNormalFlux_zero, hv, upwindDensityFlux_eq_max_min]
          norm_num [u0, u1]
        have hθ0_val : potentialTemp (u0 0) (u0 3) = 300 := by norm_num [u0, potentialTemp_apply]
        have hθ1_val : potentialTemp (u1 0) (u1 3) = 150 := by norm_num [u1, potentialTemp_apply]
        rw [hf0, hθ0_val, hθ1_val, heatRatio_apply, twoPointMean_apply, twoPointJump_apply]
        norm_num
      exact mul_neg_of_pos_of_neg (gllRefWeights_pos hP _) hval
  let C0 : ℝ := 1004 * 250 * Real.log 300
  let qI : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e idx ↦
    mkIsothermalRestState 1004 717 100000 250 300 0 (9.81 * twoElemMapY e idx)
  let qS : Fin 2 → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e idx ↦
    mkIsentropicRestState 1004 717 100000 300 1 (9.81 * twoElemMapY e idx)
  have hY_le : ∀ e idx, twoElemMapY e idx ≤ 1100 := fun e idx ↦ by
    have hξ := gllRefNodes_mem_Icc 2 (idx 0); have hη := gllRefNodes_mem_Icc 2 (idx 1)
    have h1 : gllRefNodes 2 (idx 1) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    have h3 : 0 ≤ gllRefNodes 2 (idx 0) ^ 2 := sq_nonneg _
    dsimp only [twoElemMapY]; nlinarith [hη.2]
  have hqI_mem : ∀ e idx, qI e idx ∈ isothermalRestSet2D 1004 717 100000 250 C0 := fun e idx ↦ by
    have hm := mkIsothermalRestState_mem (φ0 := 0) hcv hcp hp0 hT0 hθ0 (9.81 * twoElemMapY e idx)
    rwa [show (1004 : ℝ) * 250 * Real.log 300 - 0 = C0 by simp [C0]] at hm
  have hqS_mem : ∀ e idx, qS e idx ∈ isentropicRestSet2D 1004 717 100000 300 1 := fun e idx ↦
    mkIsentropicRestState_mem hcv hcp hp0 hθ0 (by linarith [hY_le e idx])
  let qExtI : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ := fun e α side j ↦
    if isBdry (e, α, side) = false then
      qI (mate (e, α, side, j)).1 (faceNode2D 2 (mate (e, α, side, j)).2.1
        (mate (e, α, side, j)).2.2.1 (mate (e, α, side, j)).2.2.2)
    else
      mirroredWallState (qI e (faceNode2D 2 α side j))
        (outwardNormal2D (Ja e) α side (faceNode2D 2 α side j))
  let qExtS : Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ := fun e α side j ↦
    if isBdry (e, α, side) = false then
      qS (mate (e, α, side, j)).1 (faceNode2D 2 (mate (e, α, side, j)).2.1
        (mate (e, α, side, j)).2.2.1 (mate (e, α, side, j)).2.2.2)
    else
      mirroredWallState (qS e (faceNode2D 2 α side j))
        (outwardNormal2D (Ja e) α side (faceNode2D 2 α side j))
  have hY_ne : twoElemMapY 0 ![0, 0] ≠ twoElemMapY 0 ![0, 2] := by
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [twoElemMapY, Matrix.cons_val_zero, Matrix.cons_val_one, gllRefNodes_zero]
    rw [hlast, gllRefNodes_last hP]; norm_num
  refine ⟨hmetric, hJpos, hJa_nonconst, hJa_oblique,
    ⟨u, dut, qExt0, hu_adm_0, fun x hx ↦ by simp [qExt0, hx, hu_eq0],
      fun x hx ↦ by simp [qExt0, hx, hu_eq0], hdu, hsde, hstab.1, hrate_lt⟩,
    ⟨C0, qI, qS, qExtI, qExtS, hY_ne, hqI_mem, hqS_mem,
      fun x hx ↦ by simp [qExtI, hx], fun x hx ↦ by simp [qExtI, hx],
      fun x hx ↦ by simp [qExtS, hx], fun x hx ↦ by simp [qExtS, hx],
      (hthm.2.1 250 C0 J qI dut qExtI hqI_mem (fun x hx ↦ by simp [qExtI, hx])
        (fun x hx ↦ by simp [qExtI, hx])).1,
      (hthm.2.2 300 1 J qS dut qExtS hqS_mem (fun x hx ↦ by simp [qExtS, hx])
        (fun x hx ↦ by simp [qExtS, hx])).1⟩⟩

/-! ### 2. Periodic Non-Orthogonal Dual Conservation Witness (Subsection 8.1) -/

/-- `x`-coordinate map of a 1-element periodic quadratic non-orthogonal `P = 2` Kopriva mesh. -/
noncomputable def periodicMapX (idx : Fin 2 → Fin 3) : ℝ :=
  500 * gllRefNodes 2 (idx 0) + 50 * gllRefNodes 2 (idx 1) ^ 2

/-- `y`-coordinate map of the 1-element periodic quadratic non-orthogonal `P = 2` Kopriva mesh. -/
noncomputable def periodicMapY (idx : Fin 2 → Fin 3) : ℝ :=
  500 * gllRefNodes 2 (idx 1) + 50 * gllRefNodes 2 (idx 0) ^ 2

private lemma periodicMap_derivs (idx : Fin 2 → Fin 3) :
    tensorDiff (gllDiffMatrix 2) 0 periodicMapX idx = 500 ∧
    tensorDiff (gllDiffMatrix 2) 1 periodicMapX idx = 100 * gllRefNodes 2 (idx 1) ∧
    tensorDiff (gllDiffMatrix 2) 0 periodicMapY idx = 100 * gllRefNodes 2 (idx 0) ∧
    tensorDiff (gllDiffMatrix 2) 1 periodicMapY idx = 500 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using tensorDiff_gll2_line le_rfl (50 * gllRefNodes 2 (idx 1) ^ 2) 500 0 0 periodicMapX
      idx fun r ↦ by
      simp only [periodicMapX, Function.update_self, Function.update_of_ne h01.symm]; ring
  · simpa [show (2 : ℝ) * 50 = 100 by norm_num] using tensorDiff_gll2_line le_rfl
      (500 * gllRefNodes 2 (idx 0)) 0 50 1 periodicMapX idx fun r ↦ by
      simp only [periodicMapX, Function.update_self, Function.update_of_ne h01]; ring
  · simpa [show (2 : ℝ) * 50 = 100 by norm_num] using tensorDiff_gll2_line le_rfl
      (500 * gllRefNodes 2 (idx 1)) 0 50 0 periodicMapY idx fun r ↦ by
      simp only [periodicMapY, Function.update_self, Function.update_of_ne h01.symm]; ring
  · simpa using tensorDiff_gll2_line le_rfl (50 * gllRefNodes 2 (idx 0) ^ 2) 500 0 1 periodicMapY
      idx fun r ↦ by
      simp only [periodicMapY, Function.update_self, Function.update_of_ne h01]; ring

/-- Non-vacuous 1-element periodic curved non-orthogonal mesh witness at `P = 2` for exact
simultaneous conservation of BOTH thermodynamic entropy `thermoEntropy2D` and total energy
`totalEnergy2D` using `etecNormalFlux` (Subsection 8.1) on non-constant states. -/
theorem curvilinearPeriodic_etec_dual_witness :
    let Ja := koprivaMetric2D (gllDiffMatrix 2) periodicMapX periodicMapY
    let J := fun idx ↦ Ja 0 0 idx * Ja 1 1 idx - Ja 0 1 idx * Ja 1 0 idx
    SatisfiesMetricIdentities (gllDiffMatrix 2) Ja ∧
    (∀ idx, 0 < J idx) ∧
    Ja 0 1 ![0, 0] ≠ Ja 0 1 ![0, 2] ∧
    ∃ (u : Fin 1 → ℝ → (Fin 2 → Fin 3) → Fin 5 → ℝ),
      u 0 0 ![0, 0] ≠ u 0 0 ![0, 2] ∧
      (∀ idx, u 0 0 idx ∈ admissibleAugSet2D) ∧
      HasDerivAt (fun τ ↦ ∑ e : Fin 1, tensorScalarInner (gllRefWeights 2) J
        (fun idx ↦ thermoEntropy2D 1004 717 100000 (u e τ idx))) 0 0 ∧
      HasDerivAt (fun τ ↦ ∑ e : Fin 1, tensorScalarInner (gllRefWeights 2) J
        (fun idx ↦ totalEnergy2D 1004 717 100000 (u e τ idx))) 0 0 := by
  intro Ja J
  have ⟨hcv, hcp, hp0⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 ∧ (0 : ℝ) < 100000 := by norm_num
  have hP : 1 ≤ 2 := by omega
  have hmetric := satisfiesMetricIdentities_kopriva2D (gllDiffMatrix 2) periodicMapX periodicMapY
  have hJpos : ∀ idx, 0 < J idx := fun idx ↦ by
    have ⟨hX0, hX1, hY0, hY1⟩ := periodicMap_derivs idx
    have hξ := gllRefNodes_mem_Icc 2 (idx 0); have hη := gllRefNodes_mem_Icc 2 (idx 1)
    simp only [J, Ja, koprivaMetric2D_apply, ↓reduceIte, one_ne_zero]
    rw [hY1, hX0, hX1, hY0]
    have hprod : -(100 * gllRefNodes 2 (idx 1)) * -(100 * gllRefNodes 2 (idx 0)) ≤ 10000 := by
      have hξsq : gllRefNodes 2 (idx 0) ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
      have hηsq : gllRefNodes 2 (idx 1) ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
      nlinarith [sq_nonneg (gllRefNodes 2 (idx 0) - gllRefNodes 2 (idx 1))]
    linarith
  have hJa_nonconst : Ja 0 1 ![0, 0] ≠ Ja 0 1 ![0, 2] := by
    have ha := (periodicMap_derivs ![0, 0]).2.1
    have hb := (periodicMap_derivs ![0, 2]).2.1
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [Ja, koprivaMetric2D_apply, ↓reduceIte, one_ne_zero]
    rw [ha, hb]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, gllRefNodes_zero]
    rw [hlast, gllRefNodes_last hP]
    norm_num
  let mate : Fin 1 × Fin 2 × Fin 2 × Fin 3 → Fin 1 × Fin 2 × Fin 2 × Fin 3 := fun x ↦
    (x.1, x.2.1, (if x.2.2.1 = 0 then 1 else 0), x.2.2.2)
  have hmate_invol : ∀ x : Fin 1 × Fin 2 × Fin 2 × Fin 3, mate (mate x) = x := fun ⟨e, α, s, j⟩ ↦ by
    fin_cases s <;> rfl
  have hmate_wt : ∀ x : Fin 1 × Fin 2 × Fin 2 × Fin 3,
      gllRefWeights 2 (mate x).2.2.2 = gllRefWeights 2 x.2.2.2 := fun _ ↦ rfl
  have hmatch (α s : Fin 2) (j : Fin 3) (k : Fin 2) :
      Ja α k (faceNode2D 2 α (if s = 0 then 1 else 0) j) = Ja α k (faceNode2D 2 α s j) := by
    rcases fin2_cases α with rfl | rfl <;> rcases fin2_cases k with rfl | rfl <;>
      simp only [Ja, koprivaMetric2D_apply, ↓reduceIte, one_ne_zero]
    · rw [(periodicMap_derivs _).2.2.2, (periodicMap_derivs _).2.2.2]
    · rw [(periodicMap_derivs _).2.1, (periodicMap_derivs _).2.1,
        faceNode2D_other 2 (by decide), faceNode2D_other 2 (by decide)]
    · rw [(periodicMap_derivs _).2.2.1, (periodicMap_derivs _).2.2.1,
        faceNode2D_other 2 (by decide), faceNode2D_other 2 (by decide)]
    · rw [(periodicMap_derivs _).1, (periodicMap_derivs _).1]
  have hmate_norm : ∀ x : Fin 1 × Fin 2 × Fin 2 × Fin 3,
      outwardNormal2D Ja (mate x).2.1 (mate x).2.2.1
        (faceNode2D 2 (mate x).2.1 (mate x).2.2.1 (mate x).2.2.2) =
      -outwardNormal2D Ja x.2.1 x.2.2.1 (faceNode2D 2 x.2.1 x.2.2.1 x.2.2.2) := by
    rintro ⟨e, α, s, j⟩; ext l
    simp only [mate, Pi.neg_apply, outwardNormal2D_apply, hmatch α s j l]
    fin_cases s <;> simp
  let uBase : (Fin 2 → Fin 3) → Fin 5 → ℝ := fun idx ↦
    ![1 + 0.1 * gllRefNodes 2 (idx 1), 10, 5, 300 + 20 * gllRefNodes 2 (idx 0), 0]
  have hu_adm : ∀ idx, uBase idx ∈ admissibleAugSet2D := fun idx ↦ by
    have hξ := gllRefNodes_mem_Icc 2 (idx 0); have hη := gllRefNodes_mem_Icc 2 (idx 1)
    exact mem_admissibleAugSet2D_iff.mpr ⟨by dsimp [uBase]; linarith [hη.1],
      by dsimp [uBase]; linarith [hξ.1]⟩
  let qExt : Fin 1 → Fin 2 → Fin 2 → Fin 3 → Fin 5 → ℝ := fun e α side j ↦
    uBase (faceNode2D 2 (mate (e, α, side, j)).2.1 (mate (e, α, side, j)).2.2.1
      (mate (e, α, side, j)).2.2.2)
  let dut : Fin 1 → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e idx ↦ -(J idx)⁻¹ •
    (dgsemVolTerm Ja (viPhysNonconsVec 1004 717 100000) etecFlux (etecNonconsMat 1004) uBase idx +
      dgsemSurfTerm Ja viPhysFlux (viPhysNonconsVec 1004 717 100000) etecNormalFlux
        (etecNonconsMat 1004) (gllRefWeights 2) uBase (qExt e) idx)
  let u : Fin 1 → ℝ → (Fin 2 → Fin 3) → Fin 5 → ℝ := fun e τ idx ↦ uBase idx + τ • dut e idx
  have hu_eq0 : ∀ e idx, u e 0 idx = uBase idx := fun e idx ↦ by simp [u]
  have hu_fun : ∀ e, u e 0 = uBase := fun e ↦ funext (hu_eq0 e)
  have hu_ne : u 0 0 ![0, 0] ≠ u 0 0 ![0, 2] := fun heq ↦ by
    have h0 := congr_fun heq 0
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [u, zero_smul, add_zero, uBase, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    rw [gllRefNodes_zero, hlast, gllRefNodes_last hP] at h0
    norm_num at h0
  have hcons := dgsem_curvilinear_periodic_etec_dual_conservation hP hcv hcp hp0 mate
    (fun _ ↦ J) (fun _ ↦ Ja) u dut qExt 0 (fun _ ↦ hmetric) hmate_invol hmate_wt hmate_norm
    (fun x ↦ by simp [u, qExt]) (fun _ idx ↦ by simpa [u] using hu_adm idx)
    (fun e idx ↦ by
      simpa [u] using ((hasDerivAt_id (0 : ℝ)).smul_const (dut e idx)).const_add (uBase idx))
    (fun e idx ↦ by
      rw [hu_fun e]; dsimp only [dut]
      rw [smul_smul, mul_neg, mul_inv_cancel₀ (hJpos idx).ne', neg_one_smul, add_assoc,
        neg_add_cancel])
  exact ⟨hmetric, hJpos, hJa_nonconst, u, hu_ne, fun idx ↦ by simpa [u] using hu_adm idx, hcons⟩

/-! ### 3. Section 8.2 Smooth Sine-Warped Mesh Well-Balancedness Witness -/

/-- `x`-coordinate map of the Section 8.2 (`P = 3`) smooth sine-warped Kopriva mesh. -/
noncomputable def sec82MapX (idx : Fin 2 → Fin 4) : ℝ :=
  let ξ := gllRefNodes 3 (idx 0); let η := gllRefNodes 3 (idx 1)
  500 * (1 + ξ + (1 / 10 : ℝ) * Real.sin (Real.pi * ξ) * Real.sin (Real.pi * η))

/-- `y`-coordinate map of the Section 8.2 (`P = 3`) smooth sine-warped Kopriva mesh. -/
noncomputable def sec82MapY (idx : Fin 2 → Fin 4) : ℝ :=
  let ξ := gllRefNodes 3 (idx 0); let η := gllRefNodes 3 (idx 1)
  500 * (1 + η + (1 / 10 : ℝ) * Real.sin (Real.pi * ξ) * Real.sin (Real.pi * η))

/-- Exact Section 8.2 (`P = 3`) smooth sine-warped Kopriva mesh well-balancedness witness
(`3_numerical_examples.tex`, L56–59) for both isothermal and isentropic atmospheres at rest. -/
theorem sec82_warped_mesh_wb_witness :
    let Ja := koprivaMetric2D (gllDiffMatrix 3) sec82MapX sec82MapY
    SatisfiesMetricIdentities (gllDiffMatrix 3) Ja ∧
    sec82MapY ![0, 0] ≠ sec82MapY ![0, 3] ∧
    ∃ (C0 : ℝ) (qI qS : (Fin 2 → Fin 4) → Fin 5 → ℝ)
      (qExtI qExtS : Fin 2 → Fin 2 → Fin 4 → Fin 5 → ℝ),
      (∀ idx, qI idx ∈ isothermalRestSet2D 1004 717 100000 250 C0) ∧
      (∀ idx, qS idx ∈ isentropicRestSet2D 1004 717 100000 300 1) ∧
      (∀ α side j, qExtI α side j = mirroredWallState (qI (faceNode2D 3 α side j))
        (outwardNormal2D Ja α side (faceNode2D 3 α side j))) ∧
      (∀ α side j, qExtS α side j = mirroredWallState (qS (faceNode2D 3 α side j))
        (outwardNormal2D Ja α side (faceNode2D 3 α side j))) ∧
      dgsemVolTerm Ja (viPhysNonconsVec 1004 717 100000) etecFlux (etecNonconsMat 1004) qI = 0 ∧
      dgsemSurfTerm Ja viPhysFlux (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
        (etecNonconsMat 1004) (gllRefWeights 3) qI qExtI = 0 ∧
      dgsemVolTerm Ja (viPhysNonconsVec 1004 717 100000) etecFlux (etecNonconsMat 1004) qS = 0 ∧
      dgsemSurfTerm Ja viPhysFlux (viPhysNonconsVec 1004 717 100000) (esNormalFlux 1004 717 100000)
        (etecNonconsMat 1004) (gllRefWeights 3) qS qExtS = 0 := by
  intro Ja
  have ⟨hcv, hcp, hp0, hT0, hθ0⟩ : (0 : ℝ) < 717 ∧ (717 : ℝ) < 1004 ∧ (0 : ℝ) < 100000 ∧
      (0 : ℝ) < 250 ∧ (0 : ℝ) < 300 := by norm_num
  have hP3 : 1 ≤ 3 := by omega
  have hmetric := satisfiesMetricIdentities_kopriva2D (gllDiffMatrix 3) sec82MapX sec82MapY
  let isBdry : Fin 1 × Fin 2 × Fin 2 → Bool := fun _ ↦ true
  let mate : Fin 1 × Fin 2 × Fin 2 × Fin 4 → Fin 1 × Fin 2 × Fin 2 × Fin 4 := id
  let C0 : ℝ := 1004 * 250 * Real.log 300
  let qI : (Fin 2 → Fin 4) → Fin 5 → ℝ := fun idx ↦
    mkIsothermalRestState 1004 717 100000 250 300 0 (9.81 * sec82MapY idx)
  let qS : (Fin 2 → Fin 4) → Fin 5 → ℝ := fun idx ↦
    mkIsentropicRestState 1004 717 100000 300 1 (9.81 * sec82MapY idx)
  have hY_le : ∀ idx, sec82MapY idx ≤ 1050 := fun idx ↦ by
    have hη := (gllRefNodes_mem_Icc 3 (idx 1)).2
    have hsin : |Real.sin (Real.pi * gllRefNodes 3 (idx 0)) *
        Real.sin (Real.pi * gllRefNodes 3 (idx 1))| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul 1)
    dsimp only [sec82MapY]; linarith [(abs_le.mp hsin).2]
  have hqI_mem : ∀ idx, qI idx ∈ isothermalRestSet2D 1004 717 100000 250 C0 := fun idx ↦ by
    have hm := mkIsothermalRestState_mem (φ0 := 0) hcv hcp hp0 hT0 hθ0 (9.81 * sec82MapY idx)
    rwa [show (1004 : ℝ) * 250 * Real.log 300 - 0 = C0 by simp [C0]] at hm
  have hqS_mem : ∀ idx, qS idx ∈ isentropicRestSet2D 1004 717 100000 300 1 := fun idx ↦
    mkIsentropicRestState_mem hcv hcp hp0 hθ0 (by linarith [hY_le idx])
  let qExtI : Fin 2 → Fin 2 → Fin 4 → Fin 5 → ℝ := fun α side j ↦
    mirroredWallState (qI (faceNode2D 3 α side j))
      (outwardNormal2D Ja α side (faceNode2D 3 α side j))
  let qExtS : Fin 2 → Fin 2 → Fin 4 → Fin 5 → ℝ := fun α side j ↦
    mirroredWallState (qS (faceNode2D 3 α side j))
      (outwardNormal2D Ja α side (faceNode2D 3 α side j))
  have hwI := dgsem_curvilinear_wellBalanced_isothermal hcv hcp hp0 isBdry mate (fun _ ↦ Ja)
    (fun _ ↦ qI) (fun _ ↦ qExtI) (fun _ ↦ hmetric) (fun _ ↦ hqI_mem)
    (fun x hx ↦ by simp [isBdry] at hx) (fun x _ ↦ rfl) 0
  have hwS := dgsem_curvilinear_wellBalanced_isentropic hcv hcp hp0 isBdry mate (fun _ ↦ Ja)
    (fun _ ↦ qS) (fun _ ↦ qExtS) (fun _ ↦ hmetric) (fun _ ↦ hqS_mem)
    (fun x hx ↦ by simp [isBdry] at hx) (fun x _ ↦ rfl) 0
  have hY_ne : sec82MapY ![0, 0] ≠ sec82MapY ![0, 3] := by
    have hlast : (3 : Fin 4) = Fin.last 3 := rfl
    simp only [sec82MapY, Matrix.cons_val_zero, Matrix.cons_val_one, gllRefNodes_zero]
    rw [hlast, gllRefNodes_last hP3, mul_neg_one, Real.sin_neg, Real.sin_pi, neg_zero]
    norm_num
  exact ⟨hmetric, hY_ne, C0, qI, qS, qExtI, qExtS, hqI_mem, hqS_mem,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, hwI.1, hwI.2, hwS.1, hwS.2⟩

end Papers.arxiv_2610_05820
