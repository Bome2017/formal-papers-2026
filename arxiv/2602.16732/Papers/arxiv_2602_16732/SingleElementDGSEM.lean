module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16732.EulerEntropy
public import Papers.arxiv_2602_16732.ReferenceDG
public import Papers.arxiv_2602_16732.EulerFluxes
public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Element Curvilinear DGSEM and Entropy-Stable Analysis

Formalization of Sections 3.1–3.2 and the Appendix of Jielin Yang and Guosheng Fu
(`arXiv:2602.16732v1`), using only standard Lean axioms.

## Source correspondence
* Weak/strong/collocation DGSEM and Nanson boundary pairing: `main_V2.tex` `\eqref{eq_weak_form}`,
  `\eqref{eq_strong_form}`, `\eqref{eq_dgsem}`, `\eqref{phy}`, `\eqref{eq_dgsem1}`.
* Entropy-stable split-form DGSEM, conservation, and entropy balance: `\eqref{eq_esdgsem}`,
  Lemma 1, `\eqref{eq_cc}`, repaired `\eqref{eq_ss}`, Appendix `\eqref{ecec}`,
  `\eqref{ii}`.

## Formalization Notes
* **Erratum 4**: Printed `\eqref{eq_ss}` places scalar potentials inside `∑ k : Fin 4`,
  scaling boundary potentials by `4` instead of `1` (`erratum4_printed_eq_ss_false`,
  `erratum4_witness_one`).
-/

public section
noncomputable section
namespace Papers.arxiv_2602_16732

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. Reference Boundary Traces, Weak/Strong/Collocation DGSEM, and Nanson Push-Forward -/

/-- Outward unit normals on faces of `[-1, 1]^2` (`0: ξ=-1`, `1: ξ=1`, `2: η=-1`, `3: η=1`). -/
def refFaceNormal (f : Fin 4) : Fin 2 → ℝ :=
  match f with | 0 => ![-1, 0] | 1 => ![1, 0] | 2 => ![0, -1] | 3 => ![0, 1]
theorem refFaceNormal_def : refFaceNormal = fun f : Fin 4 ↦
    match f with | 0 => ![-1, 0] | 1 => ![1, 0] | 2 => ![0, -1] | 3 => ![0, 1] := by rfl
@[simp, grind =] theorem refFaceNormal_zero : refFaceNormal 0 = ![-1, 0] := by rfl
@[simp, grind =] theorem refFaceNormal_one : refFaceNormal 1 = ![1, 0] := by rfl
@[simp, grind =] theorem refFaceNormal_two : refFaceNormal 2 = ![0, -1] := by rfl
@[simp, grind =] theorem refFaceNormal_three : refFaceNormal 3 = ![0, 1] := by rfl

/-- Outward normal trace `(a, b) · n̂` on the four faces of the reference LGL grid. -/
def contraNormalTrace (N : ℕ) (a b : Fin (N + 1) → Fin (N + 1) → ℝ) (f : Fin 4)
    (q : Fin (N + 1)) : ℝ :=
  match f with | 0 => -a 0 q | 1 => a (Fin.last N) q | 2 => -b q 0 | 3 => b q (Fin.last N)
theorem contraNormalTrace_def (N : ℕ) (a b : Fin (N + 1) → Fin (N + 1) → ℝ) :
    contraNormalTrace N a b = fun f q ↦ match f with
      | 0 => -a 0 q | 1 => a (Fin.last N) q | 2 => -b q 0 | 3 => b q (Fin.last N) := by rfl
section
variable (N : ℕ) (a b : Fin (N + 1) → Fin (N + 1) → ℝ) (q : Fin (N + 1))
@[simp, grind =] theorem contraNormalTrace_zero : contraNormalTrace N a b 0 q = -a 0 q := by rfl
@[simp, grind =] theorem contraNormalTrace_one :
    contraNormalTrace N a b 1 q = a (Fin.last N) q := by rfl
@[simp, grind =] theorem contraNormalTrace_two : contraNormalTrace N a b 2 q = -b q 0 := by rfl
@[simp, grind =] theorem contraNormalTrace_three :
    contraNormalTrace N a b 3 q = b q (Fin.last N) := by rfl
end
theorem contraNormalTrace_eq_dot_refFaceNormal (N : ℕ) (a b : Fin (N + 1) → Fin (N + 1) → ℝ)
    (f : Fin 4) (q : Fin (N + 1)) : contraNormalTrace N a b f q =
      ![gridBdryTrace N a f q, gridBdryTrace N b f q] ⬝ᵥ refFaceNormal f := by
  fin_cases f <;> simp [dotProduct, Fin.sum_univ_two]

/-- Contravariant boundary pairing equals the physical Nanson push-forward pairing. -/
theorem refBdryInner_contraNumFlux_eq_nanson (N : ℕ) (xξ xη yξ yη fkStar gkStar φ :
    Fin (N + 1) → Fin (N + 1) → ℝ) : refBdryInner N (contraNormalTrace N (fun i j ↦
    contravariantNumFluxX (fkStar i j) (gkStar i j) (yη i j) (xη i j)) (fun i j ↦
    contravariantNumFluxY (fkStar i j) (gkStar i j) (yξ i j) (xξ i j))) (gridBdryTrace N φ) =
    refBdryInner N (fun f q ↦ ![gridBdryTrace N fkStar f q, gridBdryTrace N gkStar f q] ⬝ᵥ
    nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q) (gridBdryTrace N yξ f q)
    (gridBdryTrace N yη f q) (refFaceNormal f)) (gridBdryTrace N φ) := by
  rw [refBdryInner_apply, refBdryInner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [contraNormalTrace_eq_dot_refFaceNormal, pushforward_nanson_eq, gridBdryTrace_zero,
    gridBdryTrace_one, gridBdryTrace_two, gridBdryTrace_three]

/-- Nodal DGSEM boundary flux penalty at `(p1, p2)` for contravariant jump `(df, dg)`. -/
def dgsemBdryPenalty (N : ℕ) (df dg : Fin (N + 1) → Fin (N + 1) → ℝ) (p1 p2 : Fin (N + 1)) : ℝ :=
  gllWeights N p1 * (dg p1 0 * (if p2 = 0 then 1 else 0) - dg p1 (Fin.last N) * (if p2 =
  Fin.last N then 1 else 0)) + gllWeights N p2 * (df 0 p2 * (if p1 = 0 then 1 else 0) - df
  (Fin.last N) p2 * (if p1 = Fin.last N then 1 else 0))
theorem dgsemBdryPenalty_def (N : ℕ) (df dg : Fin (N + 1) → Fin (N + 1) → ℝ) :
    dgsemBdryPenalty N df dg = fun p1 p2 ↦ gllWeights N p1 * (dg p1 0 * (if p2 = 0 then 1 else 0)
      - dg p1 (Fin.last N) * (if p2 = Fin.last N then 1 else 0)) + gllWeights N p2 * (df 0 p2 *
      (if p1 = 0 then 1 else 0) - df (Fin.last N) p2 * (if p1 = Fin.last N then 1 else 0)) := by
  rfl
@[simp, grind =] theorem dgsemBdryPenalty_apply (N : ℕ) (df dg : Fin (N + 1) → Fin (N + 1) → ℝ)
    (p1 p2 : Fin (N + 1)) : dgsemBdryPenalty N df dg p1 p2 = gllWeights N p1 * (dg p1 0 * (if p2 =
    0 then 1 else 0) - dg p1 (Fin.last N) * (if p2 = Fin.last N then 1 else 0)) + gllWeights N p2
    * (df 0 p2 * (if p1 = 0 then 1 else 0) - df (Fin.last N) p2 * (if p1 = Fin.last N then 1 else
    0)) := by rfl

section WeakStrong
variable (N : ℕ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fTilde gTilde fStar gStar Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Discrete weak DGSEM pairing for component `k` tested against `φ`. -/
def dgsemWeakPairing (φ : ℝ → ℝ → ℝ) (k : Fin 4) : ℝ := refVolInner N (fun i j ↦ J i j *
  Ut i j k) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) - refVolInner N (fun i j ↦ fTilde i j k)
  (fun i j ↦ deriv (fun ξ ↦ φ ξ (gllNodes N j)) (gllNodes N i)) - refVolInner N (fun i j ↦
  gTilde i j k) (fun i j ↦ deriv (fun η ↦ φ (gllNodes N i) η) (gllNodes N j)) + refBdryInner N
  (contraNormalTrace N (fun i j ↦ fStar i j k) (fun i j ↦ gStar i j k)) (gridBdryTrace N fun i
  j ↦ φ (gllNodes N i) (gllNodes N j))
theorem dgsemWeakPairing_def : dgsemWeakPairing N J fTilde gTilde fStar gStar Ut = fun φ k ↦
    refVolInner N (fun i j ↦ J i j * Ut i j k) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) -
    refVolInner N (fun i j ↦ fTilde i j k) (fun i j ↦ deriv (fun ξ ↦ φ ξ (gllNodes N j))
    (gllNodes N i)) - refVolInner N (fun i j ↦ gTilde i j k) (fun i j ↦ deriv (fun η ↦ φ
    (gllNodes N i) η) (gllNodes N j)) + refBdryInner N (contraNormalTrace N (fun i j ↦ fStar i j k)
    (fun i j ↦ gStar i j k)) (gridBdryTrace N fun i j ↦ φ (gllNodes N i) (gllNodes N j)) := by rfl
@[simp, grind =] theorem dgsemWeakPairing_apply (φ : ℝ → ℝ → ℝ) (k : Fin 4) :
    dgsemWeakPairing N J fTilde gTilde fStar gStar Ut φ k = refVolInner N (fun i j ↦ J i j * Ut i j
      k) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) - refVolInner N (fun i j ↦ fTilde i j k)
      (fun i j ↦ deriv (fun ξ ↦ φ ξ (gllNodes N j)) (gllNodes N i)) - refVolInner N (fun i j ↦
      gTilde i j k) (fun i j ↦ deriv (fun η ↦ φ (gllNodes N i) η) (gllNodes N j)) + refBdryInner N
      (contraNormalTrace N (fun i j ↦ fStar i j k) (fun i j ↦ gStar i j k)) (gridBdryTrace N fun
      i j ↦ φ (gllNodes N i) (gllNodes N j)) := by rfl

/-- Discrete strong DGSEM pairing for component `k` tested against `φ`. -/
def dgsemStrongPairing (φ : ℝ → ℝ → ℝ) (k : Fin 4) : ℝ := refVolInner N (fun i j ↦ J i j *
  Ut i j k + nodalPartialXi N (fun a b ↦ fTilde a b k) i j + nodalPartialEta N (fun a b ↦
  gTilde a b k) i j) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) - refBdryInner N
  (contraNormalTrace N (fun i j ↦ fTilde i j k - fStar i j k) (fun i j ↦ gTilde i j k -
  gStar i j k)) (gridBdryTrace N fun i j ↦ φ (gllNodes N i) (gllNodes N j))
theorem dgsemStrongPairing_def : dgsemStrongPairing N J fTilde gTilde fStar gStar Ut = fun φ k ↦
    refVolInner N (fun i j ↦ J i j * Ut i j k + nodalPartialXi N (fun a b ↦ fTilde a b k) i j +
    nodalPartialEta N (fun a b ↦ gTilde a b k) i j) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) -
    refBdryInner N (contraNormalTrace N (fun i j ↦ fTilde i j k - fStar i j k) (fun i j ↦ gTilde i
    j k - gStar i j k)) (gridBdryTrace N fun i j ↦ φ (gllNodes N i) (gllNodes N j)) := by rfl
@[simp, grind =] theorem dgsemStrongPairing_apply (φ : ℝ → ℝ → ℝ) (k : Fin 4) :
    dgsemStrongPairing N J fTilde gTilde fStar gStar Ut φ k = refVolInner N (fun i j ↦ J i j * Ut i
      j k + nodalPartialXi N (fun a b ↦ fTilde a b k) i j + nodalPartialEta N (fun a b ↦ gTilde a b
      k) i j) (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) - refBdryInner N (contraNormalTrace N
      (fun i j ↦ fTilde i j k - fStar i j k) (fun i j ↦ gTilde i j k - gStar i j k))
      (gridBdryTrace N fun i j ↦ φ (gllNodes N i) (gllNodes N j)) := by rfl

/-- Strong-form nodal collocation DGSEM residual at `(p1, p2, k)`. -/
def dgsemStrongResidual (p1 p2 : Fin (N + 1)) (k : Fin 4) : ℝ := gllWeights N p1 * gllWeights N p2
  * (J p1 p2 * Ut p1 p2 k + ∑ i, gllDiff N p1 i * fTilde i p2 k + ∑ j, gllDiff N p2 j *
  gTilde p1 j k) + dgsemBdryPenalty N (fun i j ↦ fTilde i j k - fStar i j k) (fun i j ↦
  gTilde i j k - gStar i j k) p1 p2
theorem dgsemStrongResidual_def : dgsemStrongResidual N J fTilde gTilde fStar gStar Ut =
    fun p1 p2 k ↦ gllWeights N p1 * gllWeights N p2 * (J p1 p2 * Ut p1 p2 k + ∑ i, gllDiff N p1 i
      * fTilde i p2 k + ∑ j, gllDiff N p2 j * gTilde p1 j k) + dgsemBdryPenalty N (fun i j ↦
      fTilde i j k - fStar i j k) (fun i j ↦ gTilde i j k - gStar i j k) p1 p2 := by rfl
@[simp, grind =] theorem dgsemStrongResidual_apply (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    dgsemStrongResidual N J fTilde gTilde fStar gStar Ut p1 p2 k = gllWeights N p1 * gllWeights N
      p2 * (J p1 p2 * Ut p1 p2 k + ∑ i, gllDiff N p1 i * fTilde i p2 k + ∑ j, gllDiff N p2 j *
      gTilde p1 j k) + dgsemBdryPenalty N (fun i j ↦ fTilde i j k - fStar i j k) (fun i j ↦
      gTilde i j k - gStar i j k) p1 p2 := by rfl
end WeakStrong

private lemma sum_sbp_1d {N : ℕ} (hN : 1 ≤ N) (a b : Fin (N + 1) → ℝ) : ∑ m, gllWeights N m *
    (∑ i, gllDiff N m i * a i) * b m + ∑ i, gllWeights N i * a i * (∑ m, gllDiff N i m * b m) =
    a (Fin.last N) * b (Fin.last N) - a 0 * b 0 := by
  have hd c : ∑ i, ∑ m, (if m = c ∧ i = c then a i * b m else 0) = a c * b c := by
    simp [ite_and, Finset.sum_ite_eq']
  have hpt i m : gllWeights N m * (gllDiff N m i * a i) * b m + gllWeights N i * a i *
      (gllDiff N i m * b m) = (gllWeights N m * gllDiff N m i + gllWeights N i * gllDiff N i m) *
      (a i * b m) := by ring
  simp_rw [Finset.mul_sum, Finset.sum_mul]; conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib, hpt, lemmaD_sbp hN, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, hd]

/-- Equivalence of weak and strong DGSEM pairings for `φ ∈ qnRefSubmodule N` (`1 ≤ N`). -/
theorem dgsemWeakPairing_eq_strongPairing {N : ℕ} (hN : 1 ≤ N) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    (fTilde gTilde fStar gStar Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) {φ : ℝ → ℝ → ℝ}
    (hφ : φ ∈ qnRefSubmodule N) (k : Fin 4) : dgsemWeakPairing N J fTilde gTilde fStar gStar Ut φ
    k = dgsemStrongPairing N J fTilde gTilde fStar gStar Ut φ k := by
  obtain ⟨c, hc⟩ := (mem_qnRefSubmodule_iff N φ).mp hφ
  have hφ_eq : φ = refPolyEval2D N c := funext fun _ ↦ funext fun _ ↦ hc _ _
  have hxi (f : Fin (N + 1) → Fin (N + 1) → ℝ) : refVolInner N f (nodalPartialXi N c) =
      -refVolInner N (nodalPartialXi N f) c + ∑ q, gllWeights N q * (f (Fin.last N) q * c
      (Fin.last N) q - f 0 q * c 0 q) := eq_neg_add_of_add_eq <| by
    simp only [refVolInner_apply, nodalPartialXi_apply]; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← sum_sbp_1d hN (fun i ↦ f i q) (fun i ↦ c i q), mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have heta (g : Fin (N + 1) → Fin (N + 1) → ℝ) : refVolInner N g (nodalPartialEta N c) =
      -refVolInner N (nodalPartialEta N g) c + ∑ p, gllWeights N p * (g p (Fin.last N) * c p
      (Fin.last N) - g p 0 * c p 0) := eq_neg_add_of_add_eq <| by
    simp only [refVolInner_apply, nodalPartialEta_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← sum_sbp_1d hN (fun j ↦ g p j) (fun j ↦ c p j),
      mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [dgsemWeakPairing_apply, dgsemStrongPairing_apply]
  simp_rw [hφ_eq, deriv_refPolyEval2D_xi, deriv_refPolyEval2D_eta, refPolyEval2D_node]
  rw [hxi, heta]; simp only [refVolInner_apply, refBdryInner_apply, Fin.sum_univ_four,
    contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two, contraNormalTrace_three,
    gridBdryTrace_zero, gridBdryTrace_one, gridBdryTrace_two, gridBdryTrace_three, mul_add,
    add_mul, sub_mul, mul_sub, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]; ring

/-- Equivalence between the discrete weak form and discrete strong form on `qnRefSubmodule N`. -/
theorem dgsemWeak_iff_dgsemStrong {N : ℕ} (hN : 1 ≤ N) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    (fTilde gTilde fStar gStar Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) (k : Fin 4) :
    (∀ φ ∈ qnRefSubmodule N, dgsemWeakPairing N J fTilde gTilde fStar gStar Ut φ k = 0) ↔
      (∀ φ ∈ qnRefSubmodule N, dgsemStrongPairing N J fTilde gTilde fStar gStar Ut φ k = 0) :=
  ⟨fun h _ hφ ↦ (dgsemWeakPairing_eq_strongPairing hN J _ _ _ _ _ hφ k).symm.trans (h _ hφ),
   fun h _ hφ ↦ (dgsemWeakPairing_eq_strongPairing hN J _ _ _ _ _ hφ k).trans (h _ hφ)⟩

private lemma sum_dgsemBdryPenalty {N : ℕ} (v df dg : Fin (N + 1) → Fin (N + 1) → ℝ) :
    ∑ p1, ∑ p2, v p1 p2 * dgsemBdryPenalty N df dg p1 p2 = ∑ p1, gllWeights N p1 * (dg p1 0 * v p1
      0 - dg p1 (Fin.last N) * v p1 (Fin.last N)) + ∑ p2, gllWeights N p2 * (df 0 p2 * v 0 p2 -
      df (Fin.last N) p2 * v (Fin.last N) p2) := by
  simp only [dgsemBdryPenalty_apply, mul_add, mul_sub, mul_ite, mul_one, mul_zero, Finset.mem_univ,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', ↓reduceIte]
  conv_lhs => rhs; lhs; rw [Finset.sum_comm]
  conv_lhs => rhs; rhs; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) ?_ ?_) <;>
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma neg_refBdryInner_contraNormalTrace (N : ℕ) (df dg v : Fin (N + 1) → Fin (N + 1) →
    ℝ) : -refBdryInner N (contraNormalTrace N df dg) (gridBdryTrace N v) = ∑ p1, gllWeights N p1 *
    (dg p1 0 * v p1 0 - dg p1 (Fin.last N) * v p1 (Fin.last N)) + ∑ p2, gllWeights N p2 * (df 0 p2
    * v 0 p2 - df (Fin.last N) p2 * v (Fin.last N) p2) := by
  simp only [refBdryInner_apply, Fin.sum_univ_four, contraNormalTrace_zero, contraNormalTrace_one,
    contraNormalTrace_two, contraNormalTrace_three, gridBdryTrace_zero, gridBdryTrace_one,
    gridBdryTrace_two, gridBdryTrace_three, mul_sub, mul_neg, neg_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]; ring

section WeakStrongProps
variable (N : ℕ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fTilde gTilde fStar gStar Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Expansion of `dgsemStrongPairing` in terms of the nodal collocation residual. -/
theorem dgsemStrongPairing_eq_sum_strongResidual (φ : ℝ → ℝ → ℝ) (k : Fin 4) :
    dgsemStrongPairing N J fTilde gTilde fStar gStar Ut φ k = ∑ p1, ∑ p2, φ (gllNodes N p1)
      (gllNodes N p2) * dgsemStrongResidual N J fTilde gTilde fStar gStar Ut p1 p2 k := by
  rw [dgsemStrongPairing_apply, sub_eq_add_neg, neg_refBdryInner_contraNormalTrace,
    ← sum_dgsemBdryPenalty (fun i j ↦ φ (gllNodes N i) (gllNodes N j)) (fun i j ↦ fTilde i j k -
    fStar i j k) (fun i j ↦ gTilde i j k - gStar i j k), refVolInner_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p1 _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p2 _ ↦ by
    simp only [dgsemStrongResidual_apply, nodalPartialXi_apply, nodalPartialEta_apply]; ring

/-- Testing `dgsemStrongPairing` against `refLagrange2D N (p1, p2)` yields `dgsemStrongResidual`.
-/
theorem dgsemStrongPairing_refLagrange2D_eq_strongResidual (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    dgsemStrongPairing N J fTilde gTilde fStar gStar Ut (refLagrange2D N (p1, p2)) k =
      dgsemStrongResidual N J fTilde gTilde fStar gStar Ut p1 p2 k := by
  rw [dgsemStrongPairing_eq_sum_strongResidual, Finset.sum_eq_single p1 (fun q1 _ hq1 ↦
      Finset.sum_eq_zero fun q2 _ ↦ by
        rw [refLagrange2D_node N (p1, p2) (q1, q2)]; simp [hq1.symm]) (by simp),
    Finset.sum_eq_single p2 (fun q2 _ hq2 ↦ by
      rw [refLagrange2D_node N (p1, p2) (p1, q2)]; simp [hq2.symm]) (by simp),
    refLagrange2D_node N (p1, p2) (p1, p2)]; simp

/-- Equivalence between the discrete strong form on `qnRefSubmodule N` and nodal collocation. -/
theorem dgsemStrong_iff_collocation (k : Fin 4) :
    (∀ φ ∈ qnRefSubmodule N, dgsemStrongPairing N J fTilde gTilde fStar gStar Ut φ k = 0) ↔
      ∀ p1 p2 : Fin (N + 1), dgsemStrongResidual N J fTilde gTilde fStar gStar Ut p1 p2 k = 0 := by
  refine ⟨fun h p1 p2 ↦ ?_, fun h φ _ ↦ ?_⟩
  · rw [← dgsemStrongPairing_refLagrange2D_eq_strongResidual]
    exact h _ (by rw [qnRefSubmodule_def]; exact Submodule.subset_span ⟨(p1, p2), rfl⟩)
  · rw [dgsemStrongPairing_eq_sum_strongResidual]
    exact Finset.sum_eq_zero fun p1 _ ↦ Finset.sum_eq_zero fun p2 _ ↦ by rw [h p1 p2, mul_zero]
end WeakStrongProps

/-! ### 2. Entropy-Stable Split-Form DGSEM and Curvilinear Tensor Bridge -/

/-- Nodal contravariant Euler `ξ`-flux `yη f(U) - xη g(U)`. -/
def eulerContraFluxX (γ yη xη : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  contravariantFluxX (eulerFlux2DX γ) (eulerFlux2DY γ) yη xη U
theorem eulerContraFluxX_def (γ yη xη : ℝ) : eulerContraFluxX γ yη xη =
    contravariantFluxX (eulerFlux2DX γ) (eulerFlux2DY γ) yη xη := by rfl
@[simp, grind =] theorem eulerContraFluxX_apply (γ yη xη : ℝ) (U : Fin 4 → ℝ) :
    eulerContraFluxX γ yη xη U = yη • eulerFlux2DX γ U - xη • eulerFlux2DY γ U := by
  rw [eulerContraFluxX_def, contravariantFluxX_apply]

/-- Nodal contravariant Euler `η`-flux `-yξ f(U) + xξ g(U)`. -/
def eulerContraFluxY (γ yξ xξ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  contravariantFluxY (eulerFlux2DX γ) (eulerFlux2DY γ) yξ xξ U
theorem eulerContraFluxY_def (γ yξ xξ : ℝ) : eulerContraFluxY γ yξ xξ =
    contravariantFluxY (eulerFlux2DX γ) (eulerFlux2DY γ) yξ xξ := by rfl
@[simp, grind =] theorem eulerContraFluxY_apply (γ yξ xξ : ℝ) (U : Fin 4 → ℝ) :
    eulerContraFluxY γ yξ xξ U = -yξ • eulerFlux2DX γ U + xξ • eulerFlux2DY γ U := by
  rw [eulerContraFluxY_def, contravariantFluxY_apply]

section ESDefs
variable (N : ℕ) (γ : ℝ) (xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Split-form entropy-conservative contravariant volume flux-differencing at `(p1, p2, k)`. -/
def esDgsemVolumeTerm (p1 p2 : Fin (N + 1)) (k : Fin 4) : ℝ := 2 * ∑ i, gllDiff N p1 i *
  ecContraFluxX γ (yη i p2) (yη p1 p2) (xη i p2) (xη p1 p2) (U i p2) (U p1 p2) k + 2 * ∑ j,
  gllDiff N p2 j * ecContraFluxY γ (yξ p1 j) (yξ p1 p2) (xξ p1 j) (xξ p1 p2) (U p1 j) (U p1 p2) k
theorem esDgsemVolumeTerm_def : esDgsemVolumeTerm N γ xξ xη yξ yη U = fun p1 p2 k ↦ 2 * ∑ i,
    gllDiff N p1 i * ecContraFluxX γ (yη i p2) (yη p1 p2) (xη i p2) (xη p1 p2) (U i p2) (U p1 p2)
    k + 2 * ∑ j, gllDiff N p2 j * ecContraFluxY γ (yξ p1 j) (yξ p1 p2) (xξ p1 j) (xξ p1 p2)
    (U p1 j) (U p1 p2) k := by rfl
@[simp, grind =] theorem esDgsemVolumeTerm_apply (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    esDgsemVolumeTerm N γ xξ xη yξ yη U p1 p2 k = 2 * ∑ i, gllDiff N p1 i * ecContraFluxX γ
      (yη i p2) (yη p1 p2) (xη i p2) (xη p1 p2) (U i p2) (U p1 p2) k + 2 * ∑ j, gllDiff N p2 j *
      ecContraFluxY γ (yξ p1 j) (yξ p1 p2) (xξ p1 j) (xξ p1 p2) (U p1 j) (U p1 p2) k := by rfl

/-- Exact equality between `esDgsemVolumeTerm` and `curvilinearFluxDiff`. -/
theorem esDgsemVolumeTerm_eq_curvilinearFluxDiff (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    esDgsemVolumeTerm N γ xξ xη yξ yη U p1 p2 k = curvilinearFluxDiff (gllDiff N)
      (contravariantMetric2D xξ xη yξ yη) ![chandrashekarFlux2DX γ, chandrashekarFlux2DY γ]
      (fun idx ↦ U (idx 0) (idx 1)) ![p1, p2] k := by
  have ⟨h01, h10⟩ : (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0 := by decide
  rw [curvilinearFluxDiff_apply, Fin.sum_univ_two, curvilinearFluxDiffDir_apply,
    curvilinearFluxDiffDir_apply, esDgsemVolumeTerm_apply]
  congr 1 <;> rw [Finset.mul_sum, Finset.mul_sum] <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · rw [Fin.sum_univ_two, ecContraFluxX_comm]; simp only [contravariantMetric2D_apply,
      ecContraFluxX_apply, metricAvg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      ↓reduceIte, Function.update_apply, h10, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [Fin.sum_univ_two, ecContraFluxY_comm]; simp only [contravariantMetric2D_apply,
      ecContraFluxY_apply, metricAvg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      ↓reduceIte, Function.update_apply, h01, h10, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]; ring

/-- Semidiscrete entropy-stable split-form DGSEM nodal residual. -/
def esDgsemSemidiscrete (p1 p2 : Fin (N + 1)) (k : Fin 4) : ℝ := gllWeights N p1 * gllWeights N
  p2 * (J p1 p2 * Ut p1 p2 k + esDgsemVolumeTerm N γ xξ xη yξ yη U p1 p2 k) + dgsemBdryPenalty N
  (fun i j ↦ eulerContraFluxX γ (yη i j) (xη i j) (U i j) k - fStar i j k) (fun i j ↦
  eulerContraFluxY γ (yξ i j) (xξ i j) (U i j) k - gStar i j k) p1 p2
theorem esDgsemSemidiscrete_def : esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut = fun
    p1 p2 k ↦ gllWeights N p1 * gllWeights N p2 * (J p1 p2 * Ut p1 p2 k + esDgsemVolumeTerm N γ xξ
    xη yξ yη U p1 p2 k) + dgsemBdryPenalty N (fun i j ↦ eulerContraFluxX γ (yη i j) (xη i j)
    (U i j) k - fStar i j k) (fun i j ↦ eulerContraFluxY γ (yξ i j) (xξ i j) (U i j) k -
    gStar i j k) p1 p2 := by rfl
@[simp, grind =] theorem esDgsemSemidiscrete_apply (p1 p2 : Fin (N + 1)) (k : Fin 4) :
    esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut p1 p2 k = gllWeights N p1 * gllWeights N
      p2 * (J p1 p2 * Ut p1 p2 k + esDgsemVolumeTerm N γ xξ xη yξ yη U p1 p2 k) + dgsemBdryPenalty
      N (fun i j ↦ eulerContraFluxX γ (yη i j) (xη i j) (U i j) k - fStar i j k) (fun i j ↦
      eulerContraFluxY γ (yξ i j) (xξ i j) (U i j) k - gStar i j k) p1 p2 := by rfl

/-- `(U, Ut)` satisfies the semidiscrete entropy-stable split-form DGSEM on one element. -/
def IsESDGSEMElement : Prop := ∀ p1 p2 : Fin (N + 1), ∀ k : Fin 4,
  esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut p1 p2 k = 0
theorem isESDGSEMElement_def : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar U Ut = (∀ p1 p2 :
    Fin (N + 1), ∀ k : Fin 4, esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut p1 p2 k = 0)
    := by rfl
@[simp, grind =] theorem isESDGSEMElement_iff : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar
    U Ut ↔ ∀ p1 p2 : Fin (N + 1), ∀ k : Fin 4,
      esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut p1 p2 k = 0 := Iff.rfl
end ESDefs

/-! ### 3. Single-Element Conservation and Repaired Entropy Balance -/

private lemma gll_stiffness_sbp {N : ℕ} (hN : 1 ≤ N) : stiffnessMatrix (gllWeights N)
    (gllDiff N) + (stiffnessMatrix (gllWeights N) (gllDiff N))ᵀ = sbpBoundaryOp (N + 1) := by
  rw [gllWeights_def, gllDiff_def]; exact gll_sbp_identity hN
private lemma sum_fin2_fn {α : Type*} [Fintype α] (G : (Fin 2 → α) → ℝ) :
    ∑ idx : Fin 2 → α, G idx = ∑ p1 : α, ∑ p2 : α, G ![p1, p2] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ α)).sum_comp,
    Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_unique _
private lemma chandrashekar_ec_pair {γ : ℝ} (hγ : 1 < γ) (l : Fin 2) :
    IsEntropyConservativeFlux eulerAdmissible2D (![eulerFlux2DX γ, eulerFlux2DY γ] l)
      (![eulerEntropyFlux2DX γ, eulerEntropyFlux2DY γ] l) (eulerEntropyVar2D γ)
      (![chandrashekarFlux2DX γ, chandrashekarFlux2DY γ] l) := by
  have h := (isEulerECFlux2D_iff _ _ _ _).mp (isEulerECFlux2D_chandrashekar hγ)
  fin_cases l <;> [exact h.1; exact h.2]
private lemma sum_esDgsem_mul {N : ℕ} {γ : ℝ} {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    (v : Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) : ∑ p1, ∑ p2, esDgsemSemidiscrete N γ xξ xη
    yξ yη J fStar gStar U Ut p1 p2 k * v p1 p2 = (∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 *
    J p1 p2 * Ut p1 p2 k * v p1 p2) + (∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 *
    esDgsemVolumeTerm N γ xξ xη yξ yη U p1 p2 k * v p1 p2) - refBdryInner N (contraNormalTrace N
    (fun i j ↦ eulerContraFluxX γ (yη i j) (xη i j) (U i j) k - fStar i j k) (fun i j ↦
    eulerContraFluxY γ (yξ i j) (xξ i j) (U i j) k - gStar i j k)) (gridBdryTrace N v) := by
  rw [sub_eq_add_neg, neg_refBdryInner_contraNormalTrace, ← sum_dgsemBdryPenalty v (fun i j ↦
    eulerContraFluxX γ (yη i j) (xη i j) (U i j) k - fStar i j k) (fun i j ↦ eulerContraFluxY γ
    (yξ i j) (xξ i j) (U i j) k - gStar i j k)]
  simp only [esDgsemSemidiscrete_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Single-element discrete conservation law for the entropy-stable split-form DGSEM. -/
theorem lemma1_conservation {N : ℕ} {γ : ℝ} {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} (hN : 1 ≤ N) (hγ : 1 < γ)
    (hU : ∀ p1 p2, U p1 p2 ∈ eulerAdmissible2D)
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar U Ut) (k : Fin 4) :
    ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 * Ut p1 p2 k = ∑ p1, gllWeights N p1 *
      (gStar p1 0 k - gStar p1 (Fin.last N) k) + ∑ p2, gllWeights N p2 * (fStar 0 p2 k - fStar
      (Fin.last N) p2 k) := by
  have hsbp : stiffnessMatrix (gllWeights N) (gllDiff N) + (stiffnessMatrix (gllWeights N)
      (gllDiff N))ᵀ = Matrix.diagonal (fun i : Fin (N + 1) ↦ sbpBoundaryOp (N + 1) i i) := by
    rw [gll_stiffness_sbp hN, sbpBoundaryOp_eq_diagonal (by omega : 2 ≤ N + 1)]
    ext i j; simp [Matrix.diagonal_apply]
  have hsbpSum (f : Fin (N + 1) → ℝ) :
      ∑ s : Fin (N + 1), sbpBoundaryOp (N + 1) s s * f s = f (Fin.last N) - f 0 := by
    have hN2 : 2 ≤ N + 1 := by omega
    have hne : (0 : Fin (N + 1)) ≠ Fin.last N := Fin.ext_iff.not.mpr (by simp; omega)
    have hb0 : sbpBoundaryOp (N + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero hN2
    have hbL : sbpBoundaryOp (N + 1) (Fin.last N) (Fin.last N) = 1 :=
      sbpBoundaryOp_apply_last_last hN2
    rw [Finset.sum_eq_add 0 (Fin.last N) hne (fun s _ ⟨h0, hL⟩ ↦ by rw [sbpBoundaryOp_apply_interior
      hN2 (Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)) (lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2)
      fun h ↦ hL (Fin.ext h)), zero_mul]) (by simp) (by simp), hb0, hbL]; ring
  have ⟨he0, he1, h10⟩ : Finset.univ.erase (0 : Fin 2) = {1} ∧
      Finset.univ.erase (1 : Fin 2) = {0} ∧ (1 : Fin 2) ≠ 0 := by decide
  have hvol := tensorInner_one_curvilinearFluxDiff (Ja := contravariantMetric2D xξ xη yξ yη) hsbp
    (fun l ↦ (chandrashekar_ec_pair hγ l).isConsistent) (fun l ↦ (chandrashekar_ec_pair hγ
    l).isSymmetric) (fun idx ↦ hU (idx 0) (idx 1)) k
  rw [sum_fin2_fn, Fin.sum_univ_two, sum_fin2_fn, sum_fin2_fn] at hvol; simp_rw [tensorWeight_apply,
    Fin.prod_univ_two, ← esDgsemVolumeTerm_eq_curvilinearFluxDiff] at hvol
  simp only [he0, he1, Finset.prod_singleton, Fin.sum_univ_two, contravariantMetric2D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, h10] at hvol
  conv_rhs at hvol => lhs; rw [Finset.sum_comm]
  conv_rhs at hvol => tactic => simp_rw [mul_assoc, ← Finset.mul_sum, hsbpSum]
  have hzero : ∑ p1, ∑ p2, esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut p1 p2 k * 1 =
      0 := Finset.sum_eq_zero fun p1 _ ↦ Finset.sum_eq_zero fun p2 _ ↦ by rw [hES p1 p2 k, zero_mul]
  rw [sum_esDgsem_mul, sub_eq_add_neg, neg_refBdryInner_contraNormalTrace] at hzero
  simp only [eulerContraFluxX_apply, eulerContraFluxY_apply, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_one, mul_sub, mul_add, mul_neg, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hzero hvol ⊢
  linarith [hzero, hvol]

/-- Contravariant mapped entropy potential flux `ψ̃^f = yη ψ^f - xη ψ^g`. -/
def contraEntropyPotentialX (yη xη : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  yη * eulerEntropyPotential2DX U - xη * eulerEntropyPotential2DY U
theorem contraEntropyPotentialX_def : contraEntropyPotentialX = fun yη xη U ↦
    yη * eulerEntropyPotential2DX U - xη * eulerEntropyPotential2DY U := by rfl
@[simp, grind =] theorem contraEntropyPotentialX_apply (yη xη : ℝ) (U : Fin 4 → ℝ) :
    contraEntropyPotentialX yη xη U = yη * U 1 - xη * U 2 := by
  rw [contraEntropyPotentialX_def]; dsimp only
  rw [eulerEntropyPotential2DX_apply, eulerEntropyPotential2DY_apply]
theorem contraEntropyPotentialX_eq_numFlux (yη xη : ℝ) (U : Fin 4 → ℝ) : contraEntropyPotentialX
    yη xη U = contravariantNumFluxX (eulerEntropyPotential2DX U) (eulerEntropyPotential2DY U) yη xη
    := by simp [contraEntropyPotentialX_apply, contravariantNumFluxX_apply]

/-- Contravariant mapped entropy potential flux `ψ̃^g = -yξ ψ^f + xξ ψ^g`. -/
def contraEntropyPotentialY (yξ xξ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  -yξ * eulerEntropyPotential2DX U + xξ * eulerEntropyPotential2DY U
theorem contraEntropyPotentialY_def : contraEntropyPotentialY = fun yξ xξ U ↦
    -yξ * eulerEntropyPotential2DX U + xξ * eulerEntropyPotential2DY U := by rfl
@[simp, grind =] theorem contraEntropyPotentialY_apply (yξ xξ : ℝ) (U : Fin 4 → ℝ) :
    contraEntropyPotentialY yξ xξ U = -yξ * U 1 + xξ * U 2 := by
  rw [contraEntropyPotentialY_def]; dsimp only
  rw [eulerEntropyPotential2DX_apply, eulerEntropyPotential2DY_apply]
theorem contraEntropyPotentialY_eq_numFlux (yξ xξ : ℝ) (U : Fin 4 → ℝ) : contraEntropyPotentialY
    yξ xξ U = contravariantNumFluxY (eulerEntropyPotential2DX U) (eulerEntropyPotential2DY U) yξ xξ
    := by simp [contraEntropyPotentialY_apply, contravariantNumFluxY_apply]

section ESEntropyDefs
variable (N : ℕ) (γ : ℝ) (xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Entropy-rate volume time-derivative term `I` in the entropy-balance decomposition. -/
def esEntropyTermI : ℝ := ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 *
  (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2)
theorem esEntropyTermI_def : esEntropyTermI N γ J = fun U Ut ↦ ∑ p1, ∑ p2, gllWeights N p1 *
    gllWeights N p2 * J p1 p2 * (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2) := by rfl
@[simp, grind =] theorem esEntropyTermI_apply : esEntropyTermI N γ J U Ut = ∑ p1, ∑ p2,
    gllWeights N p1 * gllWeights N p2 * J p1 p2 * (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2) :=
  by rfl

/-- Directional `ξ`-flux-differencing plus physical boundary pairing term `II`. -/
def esEntropyTermII : ℝ := 2 * ∑ p1, ∑ p2, ∑ i, gllWeights N p1 * gllWeights N p2 *
  gllDiff N p1 i * (ecContraFluxX γ (yη i p2) (yη p1 p2) (xη i p2) (xη p1 p2) (U i p2) (U p1 p2)
  ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p2, gllWeights N p2 * (-(eulerContraFluxX γ (yη 0 p2)
  (xη 0 p2) (U 0 p2) ⬝ᵥ eulerEntropyVar2D γ (U 0 p2)) + eulerContraFluxX γ (yη (Fin.last N) p2)
  (xη (Fin.last N) p2) (U (Fin.last N) p2) ⬝ᵥ eulerEntropyVar2D γ (U (Fin.last N) p2))
theorem esEntropyTermII_def : esEntropyTermII N γ xη yη = fun U ↦ 2 * ∑ p1, ∑ p2, ∑ i,
    gllWeights N p1 * gllWeights N p2 * gllDiff N p1 i * (ecContraFluxX γ (yη i p2) (yη p1 p2)
    (xη i p2) (xη p1 p2) (U i p2) (U p1 p2) ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p2,
    gllWeights N p2 * (-(eulerContraFluxX γ (yη 0 p2) (xη 0 p2) (U 0 p2) ⬝ᵥ eulerEntropyVar2D γ
    (U 0 p2)) + eulerContraFluxX γ (yη (Fin.last N) p2) (xη (Fin.last N) p2) (U (Fin.last N) p2)
    ⬝ᵥ eulerEntropyVar2D γ (U (Fin.last N) p2)) := by rfl
@[simp, grind =] theorem esEntropyTermII_apply : esEntropyTermII N γ xη yη U = 2 * ∑ p1, ∑ p2,
    ∑ i, gllWeights N p1 * gllWeights N p2 * gllDiff N p1 i * (ecContraFluxX γ (yη i p2) (yη p1 p2)
    (xη i p2) (xη p1 p2) (U i p2) (U p1 p2) ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p2, gllWeights N
    p2 * (-(eulerContraFluxX γ (yη 0 p2) (xη 0 p2) (U 0 p2) ⬝ᵥ eulerEntropyVar2D γ (U 0 p2)) +
    eulerContraFluxX γ (yη (Fin.last N) p2) (xη (Fin.last N) p2) (U (Fin.last N) p2) ⬝ᵥ
    eulerEntropyVar2D γ (U (Fin.last N) p2)) := by rfl

/-- Directional `η`-flux-differencing plus physical boundary pairing term `III`. -/
def esEntropyTermIII : ℝ := 2 * ∑ p1, ∑ p2, ∑ j, gllWeights N p1 * gllWeights N p2 *
  gllDiff N p2 j * (ecContraFluxY γ (yξ p1 j) (yξ p1 p2) (xξ p1 j) (xξ p1 p2) (U p1 j) (U p1 p2)
  ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p1, gllWeights N p1 * (-(eulerContraFluxY γ (yξ p1 0)
  (xξ p1 0) (U p1 0) ⬝ᵥ eulerEntropyVar2D γ (U p1 0)) + eulerContraFluxY γ (yξ p1 (Fin.last N))
  (xξ p1 (Fin.last N)) (U p1 (Fin.last N)) ⬝ᵥ eulerEntropyVar2D γ (U p1 (Fin.last N)))
theorem esEntropyTermIII_def : esEntropyTermIII N γ xξ yξ = fun U ↦ 2 * ∑ p1, ∑ p2, ∑ j,
    gllWeights N p1 * gllWeights N p2 * gllDiff N p2 j * (ecContraFluxY γ (yξ p1 j) (yξ p1 p2)
    (xξ p1 j) (xξ p1 p2) (U p1 j) (U p1 p2) ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p1,
    gllWeights N p1 * (-(eulerContraFluxY γ (yξ p1 0) (xξ p1 0) (U p1 0) ⬝ᵥ eulerEntropyVar2D γ
    (U p1 0)) + eulerContraFluxY γ (yξ p1 (Fin.last N)) (xξ p1 (Fin.last N)) (U p1 (Fin.last N))
    ⬝ᵥ eulerEntropyVar2D γ (U p1 (Fin.last N))) := by rfl
@[simp, grind =] theorem esEntropyTermIII_apply : esEntropyTermIII N γ xξ yξ U = 2 * ∑ p1, ∑ p2,
    ∑ j, gllWeights N p1 * gllWeights N p2 * gllDiff N p2 j * (ecContraFluxY γ (yξ p1 j) (yξ p1 p2)
    (xξ p1 j) (xξ p1 p2) (U p1 j) (U p1 p2) ⬝ᵥ eulerEntropyVar2D γ (U p1 p2)) - ∑ p1, gllWeights N
    p1 * (-(eulerContraFluxY γ (yξ p1 0) (xξ p1 0) (U p1 0) ⬝ᵥ eulerEntropyVar2D γ (U p1 0)) +
    eulerContraFluxY γ (yξ p1 (Fin.last N)) (xξ p1 (Fin.last N)) (U p1 (Fin.last N)) ⬝ᵥ
    eulerEntropyVar2D γ (U p1 (Fin.last N))) := by rfl

/-- Numerical boundary flux paired against entropy variables `IV`. -/
def esEntropyTermIV : ℝ := refBdryInner N (contraNormalTrace N (fun i j ↦ fStar i j ⬝ᵥ
  eulerEntropyVar2D γ (U i j)) (fun i j ↦ gStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j))) (fun _ _ ↦ 1)
theorem esEntropyTermIV_def : esEntropyTermIV N γ = fun fStar gStar U ↦ refBdryInner N
    (contraNormalTrace N (fun i j ↦ fStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j)) (fun i j ↦
      gStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j))) (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem esEntropyTermIV_apply : esEntropyTermIV N γ fStar gStar U = refBdryInner
    N (contraNormalTrace N (fun i j ↦ fStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j)) (fun i j ↦
      gStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j))) (fun _ _ ↦ 1) := by rfl
end ESEntropyDefs

private lemma sum_vol_dot {N : ℕ} (w1 w2 : Fin (N + 1) → ℝ) (D : Fin (N + 1) → Fin (N + 1) →
    Fin (N + 1) → ℝ) (f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)
    (v : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) : (∑ k : Fin 4, ∑ p1, ∑ p2, w1 p1 * w2 p2 *
    (2 * ∑ i, D p1 p2 i * f p1 p2 i k) * v p1 p2 k) = 2 * ∑ p1, ∑ p2, ∑ i, w1 p1 * w2 p2 *
    D p1 p2 i * (f p1 p2 i ⬝ᵥ v p1 p2) := by
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_bdry_dot {N : ℕ} (w : Fin (N + 1) → ℝ) (a0 aN b0 bN v0 vN : Fin (N + 1) →
    Fin 4 → ℝ) : (∑ k : Fin 4, ∑ p, w p * ((a0 p k - b0 p k) * v0 p k - (aN p k - bN p k) *
    vN p k)) = -(∑ p, w p * (-(a0 p ⬝ᵥ v0 p) + aN p ⬝ᵥ vN p)) + ∑ p, w p * (-(b0 p ⬝ᵥ v0 p) +
    bN p ⬝ᵥ vN p) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [dotProduct, mul_sub, Finset.mul_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Four-term entropy-balance decomposition `I + II + III + IV = 0` for `IsESDGSEMElement`. -/
theorem esEntropy_decomp_add_eq_zero {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar U Ut) : esEntropyTermI N γ J U Ut +
    esEntropyTermII N γ xη yη U + esEntropyTermIII N γ xξ yξ U + esEntropyTermIV N γ fStar gStar
    U = 0 := by
  have hsum : ∑ k : Fin 4, ∑ p1, ∑ p2, esDgsemSemidiscrete N γ xξ xη yξ yη J fStar gStar U Ut
      p1 p2 k * eulerEntropyVar2D γ (U p1 p2) k = 0 := Finset.sum_eq_zero fun k _ ↦
    Finset.sum_eq_zero fun p1 _ ↦ Finset.sum_eq_zero fun p2 _ ↦ by rw [hES p1 p2 k, zero_mul]
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [sum_esDgsem_mul (fun p1 p2 ↦ eulerEntropyVar2D γ
    (U p1 p2) k) k, sub_eq_add_neg, neg_refBdryInner_contraNormalTrace]] at hsum
  simp_rw [esDgsemVolumeTerm_apply, mul_add, add_mul, Finset.sum_add_distrib] at hsum
  rw [sum_vol_dot (D := fun p1 _ i ↦ gllDiff N p1 i),
    sum_vol_dot (D := fun _ p2 j ↦ gllDiff N p2 j), sum_bdry_dot, sum_bdry_dot] at hsum
  have hI : (∑ k : Fin 4, ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 * Ut p1 p2 k *
      eulerEntropyVar2D γ (U p1 p2) k) = esEntropyTermI N γ J U Ut := by
    rw [esEntropyTermI_apply, Finset.sum_comm]; refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p2 _ ↦ ?_
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hI] at hsum; rw [esEntropyTermII_apply, esEntropyTermIII_apply, esEntropyTermIV_apply,
    refBdryInner_apply, Fin.sum_univ_four]
  simp only [contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two,
    contraNormalTrace_three, mul_one, mul_add, mul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at hsum ⊢; linarith [hsum]

theorem esEntropyTermI_eq_dotProduct (N : ℕ) (γ : ℝ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    (U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) : esEntropyTermI N γ J U Ut = ∑ p1, ∑ p2,
    gllWeights N p1 * gllWeights N p2 * J p1 p2 * (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2) :=
  by rfl

theorem hasDerivAt_esEntropy_sum {N : ℕ} {γ : ℝ} (hγ : 1 < γ) (J : Fin (N + 1) → Fin (N + 1) → ℝ)
    {Ucurve : ℝ → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} {t : ℝ}
    (hU : ∀ p1 p2, Ucurve t p1 p2 ∈ eulerAdmissible2D)
    (hd : ∀ p1 p2, HasDerivAt (fun τ ↦ Ucurve τ p1 p2) (Ut p1 p2) t) :
    HasDerivAt (fun τ ↦ ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 *
      eulerEntropy2D γ (Ucurve τ p1 p2)) (esEntropyTermI N γ J (Ucurve t) Ut) t :=
  (esEntropyTermI_eq_dotProduct N γ J (Ucurve t) Ut).symm ▸ HasDerivAt.fun_sum fun p1 _ ↦
    HasDerivAt.fun_sum fun p2 _ ↦
      (hasDerivAt_eulerEntropy2D_comp hγ (hd p1 p2) (hU p1 p2)).const_mul _

/-- Telescoping of `II + III` to boundary potentials via `tensorInner_curvilinearFluxDiff_eq_faces`.
-/
theorem esEntropyTermII_add_III_eq_faces {N : ℕ} {γ : ℝ} {xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) →
    ℝ} {U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} (hN : 1 ≤ N) (hγ : 1 < γ)
    (hMetric : SatisfiesDiscreteMetric2D N xξ xη yξ yη)
    (hU : ∀ p1 p2, U p1 p2 ∈ eulerAdmissible2D) : esEntropyTermII N γ xη yη U + esEntropyTermIII
    N γ xξ yξ U = ∑ p2, gllWeights N p2 * (-contraEntropyPotentialX (yη (Fin.last N) p2)
    (xη (Fin.last N) p2) (U (Fin.last N) p2) + contraEntropyPotentialX (yη 0 p2) (xη 0 p2)
    (U 0 p2)) + ∑ p1, gllWeights N p1 * (-contraEntropyPotentialY (yξ p1 (Fin.last N))
    (xξ p1 (Fin.last N)) (U p1 (Fin.last N)) + contraEntropyPotentialY (yξ p1 0) (xξ p1 0)
    (U p1 0)) := by
  have ⟨he0, he1, h01, h10⟩ : Finset.univ.erase (0 : Fin 2) = {1} ∧
      Finset.univ.erase (1 : Fin 2) = {0} ∧ (0 : Fin 2) ≠ 1 ∧ (1 : Fin 2) ≠ 0 := by decide
  have hpx a b := (fluxPotential_apply _ _ _ _).symm.trans (fluxPotential_euler2DX_eq hγ.ne'
    (eulerAdmissible2D_density_pos (hU a b)).ne' (eulerAdmissible2D_pressure_pos hγ (hU a b)).ne')
  have hpy a b := (fluxPotential_apply _ _ _ _).symm.trans (fluxPotential_euler2DY_eq hγ.ne'
    (eulerAdmissible2D_density_pos (hU a b)).ne' (eulerAdmissible2D_pressure_pos hγ (hU a b)).ne')
  have hpotX a b : yη a b * eulerEntropyFlux2DX γ (U a b) + -xη a b * eulerEntropyFlux2DY γ
      (U a b) - eulerContraFluxX γ (yη a b) (xη a b) (U a b) ⬝ᵥ eulerEntropyVar2D γ (U a b) =
      -contraEntropyPotentialX (yη a b) (xη a b) (U a b) := by
    simp only [← hpx a b, ← hpy a b, contraEntropyPotentialX_def, eulerContraFluxX_apply,
      dotProduct, Fin.sum_univ_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpotY a b : -yξ a b * eulerEntropyFlux2DX γ (U a b) + xξ a b * eulerEntropyFlux2DY γ
      (U a b) - eulerContraFluxY γ (yξ a b) (xξ a b) (U a b) ⬝ᵥ eulerEntropyVar2D γ (U a b) =
      -contraEntropyPotentialY (yξ a b) (xξ a b) (U a b) := by
    simp only [← hpx a b, ← hpy a b, contraEntropyPotentialY_def, eulerContraFluxY_apply,
      dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hbdry (F0 FN P0 PN : Fin (N + 1) → ℝ) (g0 gN V0 VN : Fin (N + 1) → Fin 4 → ℝ)
      (h0 : ∀ p, F0 p - g0 p ⬝ᵥ V0 p = -P0 p) (hN' : ∀ p, FN p - gN p ⬝ᵥ VN p = -PN p) :
      (∑ p, gllWeights N p * (FN p - F0 p)) - ∑ p, gllWeights N p * (-(g0 p ⬝ᵥ V0 p) +
        gN p ⬝ᵥ VN p) = ∑ p, gllWeights N p * (-PN p + P0 p) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by linear_combination gllWeights N p * (hN' p - h0 p)
  have hvol := tensorInner_curvilinearFluxDiff_eq_faces (d := 2) (P := N) (m := 4) (ω := gllWeights
    N) (D := gllDiff N) (Ja := contravariantMetric2D xξ xη yξ yη) (Ω := eulerAdmissible2D)
    (f := ![eulerFlux2DX γ, eulerFlux2DY γ]) (F := ![eulerEntropyFlux2DX γ, eulerEntropyFlux2DY γ])
    (w := eulerEntropyVar2D γ) (Fnum := ![chandrashekarFlux2DX γ, chandrashekarFlux2DY γ])
    (q := fun idx ↦ U (idx 0) (idx 1)) hN (gll_stiffness_sbp hN) (lemmaD_row_sum N)
    ((satisfiesDiscreteMetric2D_iff_tensor xξ xη yξ yη).mp hMetric)
    (fun l ↦ chandrashekar_ec_pair hγ l) (fun idx ↦ hU (idx 0) (idx 1))
  have hax0 a (G : (Fin 2 → Fin (N + 1)) → ℝ) :
      ∑ idx with idx 0 = a, G idx = ∑ p2, G ![a, p2] := by
    rw [Finset.sum_filter, sum_fin2_fn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro p1 _ h; simp [h]
    · simp
  have hax1 a (G : (Fin 2 → Fin (N + 1)) → ℝ) :
      ∑ idx with idx 1 = a, G idx = ∑ p1, G ![p1, a] := by
    rw [Finset.sum_filter, sum_fin2_fn]
    refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp [Matrix.cons_val_one]
    · intro p2 _ h; simp [Matrix.cons_val_one, h]
    · simp
  rw [tensorInner_def, sum_fin2_fn, Fin.sum_univ_two, hax0, hax1] at hvol
  simp only [he0, he1, Finset.prod_singleton, Fin.sum_univ_two, contravariantMetric2D_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Function.update_apply,
    h01, h10] at hvol
  simp_rw [tensorWeight_apply, Fin.prod_univ_two, dotProduct,
    ← esDgsemVolumeTerm_eq_curvilinearFluxDiff, esDgsemVolumeTerm_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hvol
  have hdot (D1 D2 : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → ℝ)
      (f1 f2 : _ → _ → _ → Fin 4 → ℝ) : (∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * ∑ k,
        eulerEntropyVar2D γ (U p1 p2) k * (2 * ∑ i, D1 p1 p2 i * f1 p1 p2 i k + 2 * ∑ j,
        D2 p1 p2 j * f2 p1 p2 j k)) = (2 * ∑ p1, ∑ p2, ∑ i, gllWeights N p1 * gllWeights N p2 *
        D1 p1 p2 i * (f1 p1 p2 i ⬝ᵥ eulerEntropyVar2D γ (U p1 p2))) + 2 * ∑ p1, ∑ p2, ∑ j,
        gllWeights N p1 * gllWeights N p2 * D2 p1 p2 j * (f2 p1 p2 j ⬝ᵥ
        eulerEntropyVar2D γ (U p1 p2)) := by
    simp only [mul_add, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]; congr 1 <;>
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          ring)
  rw [hdot (fun p1 _ i ↦ gllDiff N p1 i) (fun _ p2 j ↦ gllDiff N p2 j)] at hvol
  rw [esEntropyTermII_apply, esEntropyTermIII_apply]
  linarith [hvol, hbdry _ _ _ _ _ _ _ _ (fun p ↦ hpotX 0 p) (fun p ↦ hpotX (Fin.last N) p),
    hbdry _ _ _ _ _ _ _ _ (fun p ↦ hpotY p 0) (fun p ↦ hpotY p (Fin.last N))]

private lemma gridBdryTrace_const_one (N : ℕ) :
    gridBdryTrace N (fun _ _ ↦ 1) = fun _ _ ↦ 1 := by ext f _; fin_cases f <;> simp

section SSRHSDefs
variable (N : ℕ) (γ : ℝ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Repaired single-element entropy balance RHS with potentials outside `∑ k`. -/
def trueEqSSRHS : ℝ := -refBdryInner N (contraNormalTrace N (fun i j ↦ (fStar i j ⬝ᵥ
  eulerEntropyVar2D γ (U i j)) - contraEntropyPotentialX (yη i j) (xη i j) (U i j)) (fun i j ↦
  (gStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j)) - contraEntropyPotentialY (yξ i j) (xξ i j) (U i j)))
  (fun _ _ ↦ 1)
theorem trueEqSSRHS_def : trueEqSSRHS N γ xξ xη yξ yη = fun fStar gStar U ↦ -refBdryInner N
    (contraNormalTrace N (fun i j ↦ (fStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j)) -
      contraEntropyPotentialX (yη i j) (xη i j) (U i j)) (fun i j ↦ (gStar i j ⬝ᵥ
      eulerEntropyVar2D γ (U i j)) - contraEntropyPotentialY (yξ i j) (xξ i j) (U i j)))
    (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem trueEqSSRHS_apply : trueEqSSRHS N γ xξ xη yξ yη fStar gStar U =
    -refBdryInner N (contraNormalTrace N (fun i j ↦ (fStar i j ⬝ᵥ eulerEntropyVar2D γ (U i j)) -
      contraEntropyPotentialX (yη i j) (xη i j) (U i j)) (fun i j ↦ (gStar i j ⬝ᵥ
      eulerEntropyVar2D γ (U i j)) - contraEntropyPotentialY (yξ i j) (xξ i j) (U i j)))
    (fun _ _ ↦ 1) := by rfl

/-- Explicit four-face expansion of `trueEqSSRHS`. -/
theorem trueEqSSRHS_eq_explicit : trueEqSSRHS N γ xξ xη yξ yη fStar gStar U = ∑ p1, gllWeights N p1
    * (∑ k, gStar p1 0 k * eulerEntropyVar2D γ (U p1 0) k - contraEntropyPotentialY (yξ p1 0)
    (xξ p1 0) (U p1 0)) - ∑ p1, gllWeights N p1 * (∑ k, gStar p1 (Fin.last N) k *
    eulerEntropyVar2D γ (U p1 (Fin.last N)) k - contraEntropyPotentialY (yξ p1 (Fin.last N))
    (xξ p1 (Fin.last N)) (U p1 (Fin.last N))) + ∑ p2, gllWeights N p2 * (∑ k, fStar 0 p2 k *
    eulerEntropyVar2D γ (U 0 p2) k - contraEntropyPotentialX (yη 0 p2) (xη 0 p2) (U 0 p2)) - ∑ p2,
    gllWeights N p2 * (∑ k, fStar (Fin.last N) p2 k * eulerEntropyVar2D γ (U (Fin.last N) p2) k -
    contraEntropyPotentialX (yη (Fin.last N) p2) (xη (Fin.last N) p2) (U (Fin.last N) p2)) := by
  rw [trueEqSSRHS_apply, ← gridBdryTrace_const_one N, neg_refBdryInner_contraNormalTrace]
  simp only [dotProduct, mul_one, mul_sub, Finset.sum_sub_distrib]; ring
end SSRHSDefs

/-- Repaired single-element entropy balance (dot-product form). -/
theorem lemma1_entropy_balance {N : ℕ} {γ : ℝ} {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} (hN : 1 ≤ N) (hγ : 1 < γ)
    (hMetric : SatisfiesDiscreteMetric2D N xξ xη yξ yη)
    (hU : ∀ p1 p2, U p1 p2 ∈ eulerAdmissible2D)
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar U Ut) : ∑ p1, ∑ p2, gllWeights N p1 *
    gllWeights N p2 * J p1 p2 * (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2) =
    trueEqSSRHS N γ xξ xη yξ yη fStar gStar U := by
  have hrhs : -(esEntropyTermII N γ xη yη U + esEntropyTermIII N γ xξ yξ U + esEntropyTermIV N γ
      fStar gStar U) = trueEqSSRHS N γ xξ xη yξ yη fStar gStar U := by
    rw [esEntropyTermII_add_III_eq_faces hN hγ hMetric hU, esEntropyTermIV_apply,
      trueEqSSRHS_apply, refBdryInner_apply, refBdryInner_apply, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp only [contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two,
      contraNormalTrace_three, mul_one, mul_sub, mul_neg, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
  rw [← esEntropyTermI_eq_dotProduct]; linarith [esEntropy_decomp_add_eq_zero hES, hrhs]

/-- Time-derivative (`HasDerivAt`) form of the repaired single-element entropy balance. -/
theorem lemma1_entropy_balance_hasDerivAt {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ucurve : ℝ → Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    {Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ} {t : ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMetric : SatisfiesDiscreteMetric2D N xξ xη yξ yη)
    (hU : ∀ p1 p2, Ucurve t p1 p2 ∈ eulerAdmissible2D)
    (hd : ∀ p1 p2, HasDerivAt (fun τ ↦ Ucurve τ p1 p2) (Ut p1 p2) t)
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar (Ucurve t) Ut) :
    HasDerivAt (fun τ ↦ ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 * J p1 p2 *
      eulerEntropy2D γ (Ucurve τ p1 p2)) (trueEqSSRHS N γ xξ xη yξ yη fStar gStar (Ucurve t)) t
    := by
  rw [← lemma1_entropy_balance hN hγ hMetric hU hES, ← esEntropyTermI_eq_dotProduct]
  exact hasDerivAt_esEntropy_sum hγ J hU hd

/-- Nanson push-forward form of `trueEqSSRHS` used in multi-element boundary summation. -/
theorem trueEqSSRHS_eq_nanson (N : ℕ) (γ : ℝ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
    (fkPhysStar gkPhysStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ) :
    let fStar : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ := fun p1 p2 k ↦
      contravariantNumFluxX (fkPhysStar p1 p2 k) (gkPhysStar p1 p2 k) (yη p1 p2) (xη p1 p2)
    let gStar : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ := fun p1 p2 k ↦
      contravariantNumFluxY (fkPhysStar p1 p2 k) (gkPhysStar p1 p2 k) (yξ p1 p2) (xξ p1 p2)
    trueEqSSRHS N γ xξ xη yξ yη fStar gStar U = -refBdryInner N (fun f q ↦ let Uf : Fin 4 → ℝ :=
      match f with | 0 => U 0 q | 1 => U (Fin.last N) q | 2 => U q 0 | 3 => U q (Fin.last N)
      let nN := nansonNormal2D (gridBdryTrace N xξ f q) (gridBdryTrace N xη f q) (gridBdryTrace N
        yξ f q) (gridBdryTrace N yη f q) (refFaceNormal f)
      (∑ k : Fin 4, ![gridBdryTrace N (fun i j ↦ fkPhysStar i j k) f q, gridBdryTrace N (fun i j ↦
        gkPhysStar i j k) f q] ⬝ᵥ nN * eulerEntropyVar2D γ Uf k) - ![eulerEntropyPotential2DX Uf,
        eulerEntropyPotential2DY Uf] ⬝ᵥ nN) (fun _ _ ↦ 1) := by
  dsimp only; rw [trueEqSSRHS_eq_explicit, refBdryInner_apply, Fin.sum_univ_four]
  simp only [gridBdryTrace_zero, gridBdryTrace_one, gridBdryTrace_two, gridBdryTrace_three,
    mul_one]; simp_rw [pushforward_nanson_eq, ← contraEntropyPotentialX_eq_numFlux,
    ← contraEntropyPotentialY_eq_numFlux]
  simp only [refFaceNormal_zero, refFaceNormal_one, refFaceNormal_two, refFaceNormal_three,
    dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one,
    mul_zero, add_zero, zero_add, neg_mul, Finset.sum_neg_distrib, mul_sub,
    Finset.sum_sub_distrib]; ring

/-! ### 4. Source Erratum: Literal Printed Entropy-Balance RHS Disproof and Witness -/

section Erratum4Defs
variable (N : ℕ) (γ : ℝ) (xξ xη yξ yη : Fin (N + 1) → Fin (N + 1) → ℝ)
  (fStar gStar U : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ)

/-- Literal printed single-element entropy balance RHS placing scalar potentials inside `∑ k`. -/
def printedEqSSRHS : ℝ := -refBdryInner N (contraNormalTrace N (fun i j ↦ ∑ k, (fStar i j k *
  eulerEntropyVar2D γ (U i j) k - contraEntropyPotentialX (yη i j) (xη i j) (U i j))) (fun i j ↦
  ∑ k, (gStar i j k * eulerEntropyVar2D γ (U i j) k -
    contraEntropyPotentialY (yξ i j) (xξ i j) (U i j)))) (fun _ _ ↦ 1)
theorem printedEqSSRHS_def : printedEqSSRHS N γ xξ xη yξ yη = fun fStar gStar U ↦ -refBdryInner N
    (contraNormalTrace N (fun i j ↦ ∑ k, (fStar i j k * eulerEntropyVar2D γ (U i j) k -
      contraEntropyPotentialX (yη i j) (xη i j) (U i j))) (fun i j ↦ ∑ k, (gStar i j k *
      eulerEntropyVar2D γ (U i j) k - contraEntropyPotentialY (yξ i j) (xξ i j) (U i j))))
    (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem printedEqSSRHS_apply : printedEqSSRHS N γ xξ xη yξ yη fStar gStar U =
    -refBdryInner N (contraNormalTrace N (fun i j ↦ ∑ k, (fStar i j k * eulerEntropyVar2D γ
      (U i j) k - contraEntropyPotentialX (yη i j) (xη i j) (U i j))) (fun i j ↦ ∑ k,
      (gStar i j k * eulerEntropyVar2D γ (U i j) k - contraEntropyPotentialY (yξ i j) (xξ i j)
      (U i j)))) (fun _ _ ↦ 1) := by rfl

/-- Explicit four-face expansion of `printedEqSSRHS`. -/
theorem printedEqSSRHS_eq_explicit : printedEqSSRHS N γ xξ xη yξ yη fStar gStar U = ∑ p1, ∑ k,
    gllWeights N p1 * (gStar p1 0 k * eulerEntropyVar2D γ (U p1 0) k - contraEntropyPotentialY
    (yξ p1 0) (xξ p1 0) (U p1 0)) - ∑ p1, ∑ k, gllWeights N p1 * (gStar p1 (Fin.last N) k *
    eulerEntropyVar2D γ (U p1 (Fin.last N)) k - contraEntropyPotentialY (yξ p1 (Fin.last N)) (xξ p1
    (Fin.last N)) (U p1 (Fin.last N))) + ∑ p2, ∑ k, gllWeights N p2 * (fStar 0 p2 k *
    eulerEntropyVar2D γ (U 0 p2) k - contraEntropyPotentialX (yη 0 p2) (xη 0 p2) (U 0 p2)) - ∑ p2,
    ∑ k, gllWeights N p2 * (fStar (Fin.last N) p2 k * eulerEntropyVar2D γ (U (Fin.last N) p2) k -
    contraEntropyPotentialX (yη (Fin.last N) p2) (xη (Fin.last N) p2) (U (Fin.last N) p2)) := by
  rw [printedEqSSRHS_apply, ← gridBdryTrace_const_one N, neg_refBdryInner_contraNormalTrace]
  simp only [mul_one, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- Net outward-weighted contravariant boundary potential integral. -/
def netBoundaryPotential : ℝ := -refBdryInner N (contraNormalTrace N (fun i j ↦
  contraEntropyPotentialX (yη i j) (xη i j) (U i j)) (fun i j ↦ contraEntropyPotentialY (yξ i j)
  (xξ i j) (U i j))) (fun _ _ ↦ 1)
theorem netBoundaryPotential_def : netBoundaryPotential N xξ xη yξ yη = fun U ↦ -refBdryInner N
    (contraNormalTrace N (fun i j ↦ contraEntropyPotentialX (yη i j) (xη i j) (U i j)) (fun i j ↦
      contraEntropyPotentialY (yξ i j) (xξ i j) (U i j))) (fun _ _ ↦ 1) := by rfl
@[simp, grind =] theorem netBoundaryPotential_apply : netBoundaryPotential N xξ xη yξ yη U =
    -refBdryInner N (contraNormalTrace N (fun i j ↦ contraEntropyPotentialX (yη i j) (xη i j)
      (U i j)) (fun i j ↦ contraEntropyPotentialY (yξ i j) (xξ i j) (U i j)))
    (fun _ _ ↦ 1) := by rfl

/-- Exact discrepancy `trueEqSSRHS - printedEqSSRHS = 3 * netBoundaryPotential`. -/
theorem trueEqSSRHS_sub_printedEqSSRHS : trueEqSSRHS N γ xξ xη yξ yη fStar gStar U -
    printedEqSSRHS N γ xξ xη yξ yη fStar gStar U = 3 * netBoundaryPotential N xξ xη yξ yη U := by
  rw [trueEqSSRHS_apply, printedEqSSRHS_apply, netBoundaryPotential_apply]
  simp only [refBdryInner_apply, Fin.sum_univ_four, contraNormalTrace_zero, contraNormalTrace_one,
    contraNormalTrace_two, contraNormalTrace_three, dotProduct, mul_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    mul_left_comm _ (4 : ℝ), ← Finset.mul_sum]; ring
end Erratum4Defs

/-- Under all single-element hypotheses and nonzero `netBoundaryPotential`, `printedEqSSRHS`
disagrees with `trueEqSSRHS` and the discrete entropy time rate. -/
theorem erratum4_printed_eq_ss_false {N : ℕ} {γ : ℝ}
    {xξ xη yξ yη J : Fin (N + 1) → Fin (N + 1) → ℝ}
    {fStar gStar U Ut : Fin (N + 1) → Fin (N + 1) → Fin 4 → ℝ}
    (hN : 1 ≤ N) (hγ : 1 < γ) (hMetric : SatisfiesDiscreteMetric2D N xξ xη yξ yη)
    (hU : ∀ p1 p2, U p1 p2 ∈ eulerAdmissible2D)
    (hES : IsESDGSEMElement N γ xξ xη yξ yη J fStar gStar U Ut)
    (hNet : netBoundaryPotential N xξ xη yξ yη U ≠ 0) : printedEqSSRHS N γ xξ xη yξ yη fStar gStar
    U ≠ trueEqSSRHS N γ xξ xη yξ yη fStar gStar U ∧ ∑ p1, ∑ p2, gllWeights N p1 * gllWeights N p2 *
    J p1 p2 * (eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2) ≠ printedEqSSRHS N γ xξ xη yξ yη fStar
    gStar U := by
  have hne : printedEqSSRHS N γ xξ xη yξ yη fStar gStar U ≠
      trueEqSSRHS N γ xξ xη yξ yη fStar gStar U := fun heq ↦ by
    have hdiff := trueEqSSRHS_sub_printedEqSSRHS N γ xξ xη yξ yη fStar gStar U; rw [heq, sub_self]
      at hdiff; exact hNet ((mul_eq_zero.mp hdiff.symm).resolve_left (by norm_num))
  refine ⟨hne, ?_⟩; rw [lemma1_entropy_balance hN hγ hMetric hU hES]; exact hne.symm

/-- Explicit `N = 1`, `γ = 7/5` unit-square witness refuting the literal printed entropy RHS. -/
theorem erratum4_witness_one :
    let γ : ℝ := 7 / 5
    let xξ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let xη : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let yξ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0; let yη : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let J : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let U : Fin 2 → Fin 2 → Fin 4 → ℝ :=
      fun p1 _ ↦ if p1 = 0 then ![1, 1, 0, 3] else ![1, 2, 0, 10]
    let fStar : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p1 p2 ↦ eulerContraFluxX γ (yη p1 p2)
      (xη p1 p2) (U p1 p2)
    let gStar : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p1 p2 ↦ eulerContraFluxY γ (yξ p1 p2)
      (xξ p1 p2) (U p1 p2)
    let Ut : Fin 2 → Fin 2 → Fin 4 → ℝ := fun p1 p2 k ↦ -(esDgsemVolumeTerm 1 γ xξ xη yξ yη U
      p1 p2 k)
    let Ucurve : ℝ → Fin 2 → Fin 2 → Fin 4 → ℝ := fun τ p1 p2 ↦ U p1 p2 + τ • Ut p1 p2
    (∀ p1 p2, 0 < J p1 p2) ∧ SatisfiesDiscreteMetric2D 1 xξ xη yξ yη ∧ (∀ p1 p2, U p1 p2 ∈
      eulerAdmissible2D) ∧ IsESDGSEMElement 1 γ xξ xη yξ yη J fStar gStar U Ut ∧ (∑ p1, ∑ p2,
      gllWeights 1 p1 * gllWeights 1 p2 * J p1 p2 * deriv (fun τ ↦ eulerEntropy2D γ (Ucurve τ p1
      p2)) 0 ≠ printedEqSSRHS 1 γ xξ xη yξ yη fStar gStar U) ∧ printedEqSSRHS 1 γ xξ xη yξ yη fStar
      gStar U ≠ trueEqSSRHS 1 γ xξ xη yξ yη fStar gStar U := by
  intro γ xξ xη yξ yη J U fStar gStar Ut Ucurve
  have hw1 : ∀ i : Fin 2, gllWeights 1 i = 1 := fun i ↦ by
    rw [gllWeights_apply, gllRefWeights_one_eq]; fin_cases i <;> rfl
  have hMetric : SatisfiesDiscreteMetric2D 1 xξ xη yξ yη := by
    rw [satisfiesDiscreteMetric2D_iff]; refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;>
      simp only [nodalPartialXi_apply, nodalPartialEta_apply, xξ, xη, yξ, yη, mul_zero, mul_one,
        Finset.sum_const_zero, lemmaD_row_sum]
  have hU : ∀ p1 p2, U p1 p2 ∈ eulerAdmissible2D := fun p1 _ ↦ by
    fin_cases p1 <;> rw [mem_eulerAdmissible2D_iff] <;> norm_num [U]
  have hES : IsESDGSEMElement 1 γ xξ xη yξ yη J fStar gStar U Ut := fun p1 p2 k ↦ by
    simp only [esDgsemSemidiscrete_apply, dgsemBdryPenalty_apply, hw1, one_mul, J, fStar, gStar,
      Ut, sub_self, zero_mul, add_zero, mul_neg]; ring
  have hNet : netBoundaryPotential 1 xξ xη yξ yη U ≠ 0 := by
    simp only [netBoundaryPotential_apply, refBdryInner_apply, Fin.sum_univ_four,
      contraNormalTrace_zero, contraNormalTrace_one, contraNormalTrace_two,
      contraNormalTrace_three, contraEntropyPotentialX_apply, contraEntropyPotentialY_apply, hw1,
      xξ, xη, yξ, yη, U, Fin.isValue, ↓reduceIte]; norm_num
  have hdis := erratum4_printed_eq_ss_false le_rfl (by norm_num : (1 : ℝ) < γ) hMetric hU hES hNet
  have hderiv p1 p2 : deriv (fun τ ↦ eulerEntropy2D γ (Ucurve τ p1 p2)) 0 =
      eulerEntropyVar2D γ (U p1 p2) ⬝ᵥ Ut p1 p2 := by
    have hl : HasDerivAt (fun τ ↦ Ucurve τ p1 p2) (Ut p1 p2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const (Ut p1 p2)).const_add (U p1 p2)).congr_deriv
        (one_smul ℝ _)
    have hc : Ucurve 0 p1 p2 = U p1 p2 := by simp [Ucurve]
    simpa [hc] using (hasDerivAt_eulerEntropy2D_comp (by norm_num : (1 : ℝ) < γ) hl
      (hc ▸ hU p1 p2)).deriv
  refine ⟨fun _ _ ↦ zero_lt_one, hMetric, hU, hES, ?_, hdis.1⟩; simp_rw [hderiv]; exact hdis.2

end Papers.arxiv_2602_16732
