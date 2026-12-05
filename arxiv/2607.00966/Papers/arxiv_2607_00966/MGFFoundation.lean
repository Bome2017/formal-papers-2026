module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2607_00966.Model

import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds

/-!
# MGF Quadratic Potential, Voltage Oscillation, and Exponential Bound

Quadratic potential energy, discrete maximum-principle voltage oscillation bound, one-step
moment generating function inequality, and inductive global moment generating function bound for
Dean Kraizberg's *Dynamic Averaging on Regular Graphs* (`arXiv:2607.00966`, in Lean with standard
axioms).

## Main declarations

- `Papers.arxiv_2607_00966.rQuad`, `Papers.arxiv_2607_00966.rQuad_def`,
  `Papers.arxiv_2607_00966.rQuad_nonneg`: quadratic potential combining effective-resistance
  energy and Euclidean correction.
- `Papers.arxiv_2607_00966.voltage_oscillation_bound`: total-variation voltage oscillation
  estimate for zero-sum vectors under the Laplacian pseudoinverse.
- `Papers.arxiv_2607_00966.one_step_mgf_bound`: single-step uniform-edge exponential bound for
  `rQuad`.
- `Papers.arxiv_2607_00966.mgf_bound`: inductive moment generating function upper bound
  `mgf G w t θ ≤ Real.exp (4 * rQuad G d θ)`.

## Source correspondence

Corresponds to `mainReg.tex`, Section 3.1 (lines 418--437) and
Section 3.4 (`\label{sec:MGFBound}`, lines 784--1157, including `\label{lem:voltage-bound}`, and
`\label{prop:mgf-bound}`).

## Formalization Notes

None.
-/

public section

open SimpleGraph ElectricalNetwork
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_00966

/-! ### 1. Quadratic Potential and Voltage Oscillation Bound -/

section PotentialAndVoltage

/-- Quadratic potential
`R(θ) = (d / 2) * ⟨θ, L⁺ θ⟩ + ((Re_G + 2) / 4) * ‖θ‖₂²`. -/
noncomputable def rQuad {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (θ : V → ℝ) : ℝ :=
  ((d : ℝ) / 2) * (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) +
    ((reParam G d + 2) / 4) * (θ ⬝ᵥ θ)

/-- Definitional expansion of `rQuad`. -/
theorem rQuad_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (θ : V → ℝ) :
    rQuad G d θ =
      ((d : ℝ) / 2) *
          (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) +
        ((reParam G d + 2) / 4) * (θ ⬝ᵥ θ) := by rfl

/-- `rQuad G d θ` is always nonnegative. -/
theorem rQuad_nonneg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (d : ℕ)
    (θ : V → ℝ) : 0 ≤ rQuad G d θ := by
  rw [rQuad_def]
  have hpsd := Matrix.posSemidef_hermitianPseudoInverse
    (G.resistorNetwork 1).posSemidef_laplacianMatrix
  have hquad1 :
      0 ≤ θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg θ
  have hquad2 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hre : 0 ≤ reParam G d := reParam_nonneg G d
  have h1 : 0 ≤ ((d : ℝ) / 2) *
      (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) := by
    positivity
  have h2 : 0 ≤ ((reParam G d + 2) / 4) * (θ ⬝ᵥ θ) := mul_nonneg (by linarith) hquad2
  exact add_nonneg h1 h2

/-- Voltage oscillation bound: for a finite connected graph `G`, a zero-sum vector `θ`, and any
vertices `u, v : V`, the potential difference of `L⁺ θ` satisfies
`|(L⁺ θ) u - (L⁺ θ) v| ≤ ((∑ i, |θ i|) / 2) * G.effectiveResistance 1 u v`. -/
theorem voltage_oscillation_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {θ : V → ℝ} (hθ : ∑ i : V, θ i = 0) (u v : V) :
    |((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) u -
        ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) v| ≤
      ((∑ i : V, |θ i|) / 2) * G.effectiveResistance 1 u v := by
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  rw [SimpleGraph.effectiveResistance_def]
  exact (G.resistorNetwork 1).abs_hermitianPseudoInverse_mulVec_sub_le hNconn hθ u v

end PotentialAndVoltage

/-! ### 2. Symmetric Edge Lifts, Edge Sums, and One-Step MGF Estimate -/

section OneStepMGF

private lemma exists_adj_of_connected_two_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) : ∃ u v : V, G.Adj u v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ => exact ⟨u, z, hadj⟩

private lemma card_edgeSet_pos {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) : 0 < Fintype.card G.edgeSet := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected_two_le hconn h2
  have hne : Nonempty G.edgeSet := ⟨⟨s(u, v), huv⟩⟩
  exact Fintype.card_pos

private lemma sum_edgeSet_eq_sum_edgeFinset {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (F : Sym2 V → ℝ) :
    ∑ e : G.edgeSet, F e.1 = ∑ e ∈ G.edgeFinset, F e := by
  rw [← Finset.sum_coe_sort G.edgeFinset]
  refine Fintype.sum_equiv
    { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

private lemma two_mul_sum_sym2 {V : Type*} [Fintype V]
    (f : V → V → ℝ) (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    2 * ∑ e : Sym2 V, Sym2.lift ⟨f, hsymm⟩ e = ∑ i : V, ∑ j : V, f i j := by
  classical
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (Sym2 V))) (g := g) (f := fun p ↦ f p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← Fintype.sum_prod_type', ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hzero : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ g p = s(u, u)),
          f p.1 p.2 = 0 := by
        rintro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hdiag _
      rw [Finset.sum_eq_zero hzero, Sym2.lift_mk]
      dsimp only
      rw [hdiag u, mul_zero]
    · have hfilt :
          Finset.univ.filter (fun p : V × V ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      have hne : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
      rw [hfilt, Finset.sum_pair hne, Sym2.lift_mk]
      dsimp only
      rw [← hsymm u v]
      ring

private lemma two_mul_sum_edgeSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (f : V → V → ℝ) (hsymm : ∀ u v, f u v = f v u) :
    2 * ∑ e : G.edgeSet, Sym2.lift ⟨f, hsymm⟩ e.1 =
      ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
  classical
  let g : V → V → ℝ := fun u v ↦ if G.Adj u v then f u v else 0
  have hgsymm : ∀ u v, g u v = g v u := fun u v ↦ by
    dsimp only [g]
    by_cases huv : G.Adj u v
    · simp [huv, huv.symm, hsymm u v]
    · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
      simp [huv, hvu]
  have hgdiag : ∀ u, g u u = 0 := fun u ↦ by simp [g]
  have hlift : ∀ e : Sym2 V,
      (if e ∈ G.edgeFinset then Sym2.lift ⟨f, hsymm⟩ e else 0) =
        Sym2.lift ⟨g, hgsymm⟩ e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : G.Adj u v
      · have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
        simp [g, huv, hmem]
      · have hnmem : s(u, v) ∉ G.edgeFinset := fun h ↦ huv (G.mem_edgeFinset.mp h)
        simp [g, huv, hnmem]
  rw [sum_edgeSet_eq_sum_edgeFinset]
  have hsum : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsymm⟩ e =
      ∑ e : Sym2 V, Sym2.lift ⟨g, hgsymm⟩ e := by
    simp_rw [← hlift, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  exact two_mul_sum_sym2 g hgsymm hgdiag

private noncomputable def edgeSqDiff {V : Type*} (θ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (θ u - θ v) ^ 2, fun u v ↦ by dsimp only; ring⟩

private lemma edgeSqDiff_mk {V : Type*} (θ : V → ℝ) (u v : V) :
    edgeSqDiff θ s(u, v) = (θ u - θ v) ^ 2 := rfl

private noncomputable def edgeDeltaPsi {V : Type*} (φ ψ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (φ u - φ v) * (ψ u - ψ v), fun u v ↦ by dsimp only; ring⟩

private lemma edgeDeltaPsi_mk {V : Type*} (φ ψ : V → ℝ) (u v : V) :
    edgeDeltaPsi φ ψ s(u, v) = (φ u - φ v) * (ψ u - ψ v) := rfl

private noncomputable def edgeMidSq {V : Type*} (θ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (θ u ^ 2 + θ v ^ 2) / 2, fun u v ↦ by dsimp only; ring⟩

private lemma edgeMidSq_mk {V : Type*} (θ : V → ℝ) (u v : V) :
    edgeMidSq θ s(u, v) = (θ u ^ 2 + θ v ^ 2) / 2 := rfl

private noncomputable def edgeZ {V : Type*} [Fintype V] [DecidableEq V]
    (θ : V → ℝ) (e : Sym2 V) : ℝ :=
  θ ⬝ᵥ edgeCenteredVec e

private noncomputable def edgeQ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) (θ : V → ℝ) (e : Sym2 V) : ℝ :=
  rQuad G d (averagingMatrix e *ᵥ θ) - rQuad G d θ

private lemma sum_edgeSet_edgeDeltaPsi_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (φ ψ : V → ℝ) :
    ∑ e : G.edgeSet, edgeDeltaPsi φ ψ e.1 =
      φ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec ψ := by
  classical
  have hL := (G.resistorNetwork 1).laplacianMatrix_eq_sum_sym2
  have hmul :
      (∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e • rankOnePairSym2 e).mulVec ψ =
        ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e • (rankOnePairSym2 e).mulVec ψ := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul]
    calc ∑ j : V, (∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e *
            rankOnePairSym2 e i j) * ψ j
        = ∑ j : V, ∑ e : Sym2 V, ((G.resistorNetwork 1).conductanceSym2 e *
            rankOnePairSym2 e i j) * ψ j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e *
            ∑ j : V, rankOnePairSym2 e i j * ψ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  have hdot : ∀ e : Sym2 V,
      φ ⬝ᵥ (rankOnePairSym2 e).mulVec ψ = edgeDeltaPsi φ ψ e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [rankOnePairSym2_mk, rankOnePair_eq_vecMulVec_unitDemand, edgeDeltaPsi_mk]
      have hvec : (Matrix.vecMulVec (unitDemand u v) (unitDemand u v)).mulVec ψ =
          (ψ u - ψ v) • unitDemand u v := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ j : V, unitDemand u v j * ψ j = ψ u - ψ v := by
          simpa only [mul_comm] using sum_mul_unitDemand ψ u v
        calc ∑ j : V, unitDemand u v i * unitDemand u v j * ψ j
            = unitDemand u v i * ∑ j : V, unitDemand u v j * ψ j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
          _ = (ψ u - ψ v) * unitDemand u v i := by rw [h1, mul_comm]
      rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct, sum_mul_unitDemand, mul_comm]
  have hrhs : φ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec ψ =
      ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e * edgeDeltaPsi φ ψ e := by
    rw [hL, hmul]
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ i : V, φ i * ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e *
            (rankOnePairSym2 e).mulVec ψ i
        = ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e *
            (φ ⬝ᵥ (rankOnePairSym2 e).mulVec ψ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ e : Sym2 V, (G.resistorNetwork 1).conductanceSym2 e * edgeDeltaPsi φ ψ e := by
          simp_rw [hdot]
  have hterm : ∀ e : Sym2 V,
      (G.resistorNetwork 1).conductanceSym2 e * edgeDeltaPsi φ ψ e =
        if e ∈ G.edgeFinset then edgeDeltaPsi φ ψ e else 0 := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [ResistorNetwork.conductanceSym2_mk]
      by_cases huv : G.Adj u v
      · have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
        simp [SimpleGraph.resistorNetwork_conductance_of_adj one_pos huv, hmem]
      · have hnmem : s(u, v) ∉ G.edgeFinset := fun h ↦ huv (G.mem_edgeFinset.mp h)
        simp [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 huv, hnmem]
  rw [hrhs]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  exact sum_edgeSet_eq_sum_edgeFinset G (edgeDeltaPsi φ ψ)

private lemma sum_edgeSet_edgeSqDiff_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (θ : V → ℝ) :
    ∑ e : G.edgeSet, edgeSqDiff θ e.1 =
      θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec θ := by
  have heq : ∀ e : Sym2 V, edgeSqDiff θ e = edgeDeltaPsi θ θ e := fun e ↦ by
    induction e using Sym2.ind with | _ u v => rw [edgeSqDiff_mk, edgeDeltaPsi_mk]; ring
  simp_rw [heq]
  exact sum_edgeSet_edgeDeltaPsi_eq G θ θ

private lemma laplacianMatrix_mulVec_hermitianPseudoInverse_mulVec {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hconn : G.Connected) {θ : V → ℝ}
    (hθ : ∑ i : V, θ i = 0) :
    (G.resistorNetwork 1).laplacianMatrix.mulVec
        ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) = θ := by
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  have hres := congrArg (fun M : Matrix V V ℝ ↦ M.mulVec θ)
    (ResistorNetwork.hermitianRangeProj_laplacianMatrix_add_allOnes hNconn)
  have hJθ : (allOnesMatrix V).mulVec θ = 0 := funext fun i ↦ by
    rw [allOnesMatrix_mulVec, hθ]; rfl
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.hermitianRangeProj_def, ← Matrix.mulVec_mulVec, hJθ, smul_zero, add_zero] at hres
  exact hres

private lemma sum_edgeSet_edgeDeltaPsi_pseudoInverse_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected)
    {θ : V → ℝ} (hθ : ∑ i : V, θ i = 0) :
    ∑ e : G.edgeSet,
        edgeDeltaPsi θ ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ)
          e.1 = θ ⬝ᵥ θ := by
  rw [sum_edgeSet_edgeDeltaPsi_eq,
    laplacianMatrix_mulVec_hermitianPseudoInverse_mulVec hconn hθ]

private lemma sum_edgeSet_avg_vertex_fn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (g : V → ℝ) :
    ∑ e : G.edgeSet,
        Sym2.lift ⟨fun u v ↦ (g u + g v) / 2, fun u v ↦ by dsimp only; ring⟩ e.1 =
      ((d : ℝ) / 2) * ∑ u : V, g u := by
  let f : V → V → ℝ := fun u v ↦ (g u + g v) / 2
  have hfsymm : ∀ u v, f u v = f v u := fun u v ↦ by dsimp only [f]; ring
  have htwo := two_mul_sum_edgeSet G f hfsymm
  have hswap : ∑ u : V, ∑ v : V, (if G.Adj u v then g v / 2 else 0) =
      ∑ u : V, ∑ v : V, (if G.Adj u v then g u / 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [G.adj_comm]
  have hrow : ∀ u : V, ∑ v : V, (if G.Adj u v then g u / 2 else 0) =
      (d : ℝ) * (g u / 2) := fun u ↦ by
    have hdeg : (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) = (d : ℝ) := by
      rw [← G.degree_eq_sum_if_adj, hreg.degree_eq u]
    calc ∑ v : V, (if G.Adj u v then g u / 2 else 0)
        = ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * (g u / 2) :=
          Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      _ = (∑ v : V, if G.Adj u v then (1 : ℝ) else 0) * (g u / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = (d : ℝ) * (g u / 2) := by rw [hdeg]
  have hsplit : ∀ u v : V, (if G.Adj u v then f u v else 0) =
      (if G.Adj u v then g u / 2 else 0) + (if G.Adj u v then g v / 2 else 0) := fun u v ↦ by
    dsimp only [f]; split_ifs <;> ring
  have hrhs : ∑ u : V, ∑ v : V, (if G.Adj u v then f u v else 0) =
      (d : ℝ) * ∑ u : V, g u := by
    simp_rw [hsplit, Finset.sum_add_distrib, hswap, hrow, ← Finset.mul_sum]
    have hhalf : ∑ u : V, g u / 2 = (∑ u : V, g u) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hhalf]
    ring
  rw [hrhs] at htwo
  change 2 * ∑ e : G.edgeSet, Sym2.lift ⟨f, hfsymm⟩ e.1 = _ at htwo
  change ∑ e : G.edgeSet, Sym2.lift ⟨f, hfsymm⟩ e.1 = _
  linarith

private lemma sum_edgeSet_edgeZ_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {θ : V → ℝ} (hθ : ∑ i : V, θ i = 0) :
    ∑ e : G.edgeSet, edgeZ θ e.1 = 0 := by
  have hZ : ∀ e : Sym2 V,
      edgeZ θ e = Sym2.lift ⟨fun u v ↦ (θ u + θ v) / 2, fun u v ↦ by dsimp only; ring⟩ e :=
    fun e ↦ by
      induction e using Sym2.ind with
      | _ u v => exact dotProduct_edgeCenteredVec_of_sum_zero hθ u v
  simp_rw [hZ]
  rw [sum_edgeSet_avg_vertex_fn hreg θ, hθ, mul_zero]

private lemma sum_edgeSet_edgeZ_sq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) {θ : V → ℝ} (hθ : ∑ i : V, θ i = 0) :
    ∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2 =
      ((d : ℝ) / 2) * (θ ⬝ᵥ θ) -
        (1 / 4 : ℝ) * (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec θ) := by
  have hpt : ∀ e : Sym2 V, (edgeZ θ e) ^ 2 = edgeMidSq θ e - (1 / 4 : ℝ) * edgeSqDiff θ e :=
    fun e ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only [edgeZ]
        rw [dotProduct_edgeCenteredVec_of_sum_zero hθ u v, edgeMidSq_mk, edgeSqDiff_mk]
        ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_edgeSet_edgeSqDiff_eq]
  congr 1
  have hdot : θ ⬝ᵥ θ = ∑ u : V, θ u ^ 2 := by simp only [dotProduct, sq]
  rw [hdot]
  exact sum_edgeSet_avg_vertex_fn hreg (fun u ↦ θ u ^ 2)

private lemma dotProduct_hermitianPseudoInverse_mulVec_comm {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) (x y : V → ℝ) :
    x ⬝ᵥ N.laplacianMatrix.hermitianPseudoInverse.mulVec y =
      N.laplacianMatrix.hermitianPseudoInverse.mulVec x ⬝ᵥ y := by
  set P := N.laplacianMatrix.hermitianPseudoInverse
  have hPsymm : Pᵀ = P := by
    have hH := Matrix.isHermitian_hermitianPseudoInverse N.laplacianMatrix
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm]

private lemma edgeQ_mk {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (d : ℕ) (θ : V → ℝ) (u v : V) :
    edgeQ G d θ s(u, v) =
      -((d : ℝ) / 2) * ((θ u - θ v) *
          ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ u -
            (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ v)) +
        ((d : ℝ) * G.effectiveResistance 1 u v - (reParam G d + 2)) / 8 * (θ u - θ v) ^ 2 := by
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  dsimp only [edgeQ]
  rw [rQuad_def, rQuad_def]
  set P := (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse
  set ψ := P.mulVec θ
  set δ : ℝ := θ u - θ v
  set δvec : V → ℝ := unitDemand u v
  have hA : averagingMatrix s(u, v) *ᵥ θ = θ - (δ / 2) • δvec :=
    averagingMatrix_mulVec_sub_self u v θ
  have hcomm : δvec ⬝ᵥ ψ = θ ⬝ᵥ P.mulVec δvec := by
    rw [dotProduct_hermitianPseudoInverse_mulVec_comm (G.resistorNetwork 1) δvec θ,
      dotProduct_comm]
  have hpair : δvec ⬝ᵥ ψ = ψ u - ψ v := by
    rw [dotProduct_comm]
    exact sum_mul_unitDemand ψ u v
  have hReff : δvec ⬝ᵥ P.mulVec δvec = G.effectiveResistance 1 u v := by
    rw [← ResistorNetwork.mpEffectiveResistance_def,
      ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn,
      ← SimpleGraph.effectiveResistance_def]
  have hPdiff :
      (averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ P.mulVec (averagingMatrix s(u, v) *ᵥ θ) -
          θ ⬝ᵥ P.mulVec θ =
        -(δ * (ψ u - ψ v)) + (δ ^ 2 / 4) * G.effectiveResistance 1 u v := by
    rw [hA, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← hcomm, hpair, hReff]
    ring
  have hL2diff :
      (averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ (averagingMatrix s(u, v) *ᵥ θ) - θ ⬝ᵥ θ =
        -(1 / 2 : ℝ) * δ ^ 2 := by
    simp only [dotProduct, ← sq]
    exact norm_sq_averagingMatrix_mulVec_sub u v θ
  calc ((d : ℝ) / 2) *
          ((averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ P.mulVec (averagingMatrix s(u, v) *ᵥ θ)) +
        ((reParam G d + 2) / 4) *
          ((averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ (averagingMatrix s(u, v) *ᵥ θ)) -
        (((d : ℝ) / 2) * (θ ⬝ᵥ P.mulVec θ) + ((reParam G d + 2) / 4) * (θ ⬝ᵥ θ))
      = ((d : ℝ) / 2) *
            ((averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ P.mulVec (averagingMatrix s(u, v) *ᵥ θ) -
              θ ⬝ᵥ P.mulVec θ) +
          ((reParam G d + 2) / 4) *
            ((averagingMatrix s(u, v) *ᵥ θ) ⬝ᵥ (averagingMatrix s(u, v) *ᵥ θ) - θ ⬝ᵥ θ) := by
          ring
    _ = ((d : ℝ) / 2) * (-(δ * (ψ u - ψ v)) + (δ ^ 2 / 4) * G.effectiveResistance 1 u v) +
          ((reParam G d + 2) / 4) * (-(1 / 2 : ℝ) * δ ^ 2) := by rw [hPdiff, hL2diff]
    _ = _ := by ring

private lemma edgeQ_mk_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (d : ℕ) (θ : V → ℝ) {u v : V} (hadj : G.Adj u v) :
    edgeQ G d θ s(u, v) ≤
      -((d : ℝ) / 2) * edgeDeltaPsi θ
          ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ) s(u, v) -
        (1 / 4 : ℝ) * edgeSqDiff θ s(u, v) := by
  rw [edgeQ_mk hconn d θ u v, edgeDeltaPsi_mk, edgeSqDiff_mk]
  have hdR_le : (d : ℝ) * G.effectiveResistance 1 u v ≤ reParam G d :=
    mul_effectiveResistance_le_reParam G d hadj
  have hcoeff : ((d : ℝ) * G.effectiveResistance 1 u v - (reParam G d + 2)) / 8 ≤ -(1 / 4 : ℝ) := by
    linarith
  have hsq : 0 ≤ (θ u - θ v) ^ 2 := sq_nonneg _
  nlinarith

private lemma sum_edgeSet_edgeQ_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ} (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree d) {θ : V → ℝ} (hθ_sum : ∑ i : V, θ i = 0) :
    ∑ e : G.edgeSet, edgeQ G d θ e.1 ≤
      -(∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2) -
        (1 / 2 : ℝ) * (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec θ) := by
  let ψ := (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ
  have hpt : ∀ e : G.edgeSet,
      edgeQ G d θ e.1 ≤ -((d : ℝ) / 2) * edgeDeltaPsi θ ψ e.1 - (1 / 4 : ℝ) * edgeSqDiff θ e.1 :=
    fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v => exact edgeQ_mk_le hconn d θ (G.mem_edgeSet.mp he)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset G.edgeSet)) fun e _ ↦ hpt e
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [sum_edgeSet_edgeDeltaPsi_pseudoInverse_eq hconn hθ_sum, sum_edgeSet_edgeSqDiff_eq] at hsum
  have hz2 := sum_edgeSet_edgeZ_sq_eq hreg hθ_sum
  linarith

private lemma abs_add_abs_le_sum_abs {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) (θ : V → ℝ) : |θ u| + |θ v| ≤ ∑ i : V, |θ i| := by
  classical
  have hv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [← Finset.add_sum_erase _ (fun i ↦ |θ i|) (Finset.mem_univ u),
    ← Finset.add_sum_erase _ (fun i ↦ |θ i|) hv]
  have hrest : 0 ≤ ∑ i ∈ (Finset.univ.erase u).erase v, |θ i| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private lemma abs_edgeQ_mk_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (d : ℕ) {θ : V → ℝ} (hθ_sum : ∑ i : V, θ i = 0)
    {u v : V} (hadj : G.Adj u v) :
    |edgeQ G d θ s(u, v)| ≤
      ((3 * reParam G d + 2) / 8) * (∑ i : V, |θ i|) * |θ u - θ v| := by
  let S₁ : ℝ := ∑ i : V, |θ i|
  let Re : ℝ := reParam G d
  let ψ := (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse.mulVec θ
  have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hRe_nn : 0 ≤ Re := reParam_nonneg G d
  have hdR_nn : 0 ≤ (d : ℝ) * G.effectiveResistance 1 u v := by
    rw [SimpleGraph.effectiveResistance_def]
    exact mul_nonneg (Nat.cast_nonneg d)
      ((G.resistorNetwork 1).effectiveResistance_nonneg u v)
  have hdR_le : (d : ℝ) * G.effectiveResistance 1 u v ≤ Re :=
    mul_effectiveResistance_le_reParam G d hadj
  have hvolt : |ψ u - ψ v| ≤ (S₁ / 2) * G.effectiveResistance 1 u v :=
    voltage_oscillation_bound hconn hθ_sum u v
  have hdiff_le : |θ u - θ v| ≤ S₁ := by
    have hsub : |θ u - θ v| ≤ |θ u| + |θ v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (θ u) (-θ v)
    exact hsub.trans (abs_add_abs_le_sum_abs hadj.ne θ)
  have hterm1 : ((d : ℝ) / 2) * |θ u - θ v| * |ψ u - ψ v| ≤ (Re * S₁ / 4) * |θ u - θ v| := by
    have hmul : ((d : ℝ) / 2) * |ψ u - ψ v| ≤ Re * S₁ / 4 := by
      calc ((d : ℝ) / 2) * |ψ u - ψ v|
          ≤ ((d : ℝ) / 2) * ((S₁ / 2) * G.effectiveResistance 1 u v) :=
            mul_le_mul_of_nonneg_left hvolt (by positivity)
        _ = (S₁ / 4) * ((d : ℝ) * G.effectiveResistance 1 u v) := by ring
        _ ≤ (S₁ / 4) * Re := mul_le_mul_of_nonneg_left hdR_le (by positivity)
        _ = Re * S₁ / 4 := by ring
    calc ((d : ℝ) / 2) * |θ u - θ v| * |ψ u - ψ v|
        = (((d : ℝ) / 2) * |ψ u - ψ v|) * |θ u - θ v| := by ring
      _ ≤ (Re * S₁ / 4) * |θ u - θ v| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
  have hcoeff_abs :
      |((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8| ≤ (Re + 2) / 8 := by
    have hnonpos : ((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8 ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  have hterm2 :
      |((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8| * (θ u - θ v) ^ 2 ≤
        ((Re + 2) / 8) * S₁ * |θ u - θ v| := by
    calc |((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8| * (θ u - θ v) ^ 2
        ≤ ((Re + 2) / 8) * (θ u - θ v) ^ 2 := mul_le_mul_of_nonneg_right hcoeff_abs (sq_nonneg _)
      _ = ((Re + 2) / 8) * (|θ u - θ v| * |θ u - θ v|) := by rw [← sq_abs (θ u - θ v), sq]
      _ ≤ ((Re + 2) / 8) * (S₁ * |θ u - θ v|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          exact mul_le_mul_of_nonneg_right hdiff_le (abs_nonneg _)
      _ = ((Re + 2) / 8) * S₁ * |θ u - θ v| := by ring
  have htri :
      |-((d : ℝ) / 2) * ((θ u - θ v) * (ψ u - ψ v)) +
          ((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8 * (θ u - θ v) ^ 2| ≤
        ((d : ℝ) / 2) * |θ u - θ v| * |ψ u - ψ v| +
          |((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8| * (θ u - θ v) ^ 2 := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2),
      abs_mul, abs_of_nonneg (sq_nonneg (θ u - θ v))]
    ring
  rw [edgeQ_mk hconn d θ u v]
  change |-((d : ℝ) / 2) * ((θ u - θ v) * (ψ u - ψ v)) +
      ((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8 * (θ u - θ v) ^ 2| ≤
    ((3 * Re + 2) / 8) * S₁ * |θ u - θ v|
  calc _ ≤ ((d : ℝ) / 2) * |θ u - θ v| * |ψ u - ψ v| +
          |((d : ℝ) * G.effectiveResistance 1 u v - (Re + 2)) / 8| * (θ u - θ v) ^ 2 := htri
    _ ≤ (Re * S₁ / 4) * |θ u - θ v| + ((Re + 2) / 8) * S₁ * |θ u - θ v| :=
          add_le_add hterm1 hterm2
    _ = ((3 * Re + 2) / 8) * S₁ * |θ u - θ v| := by ring

private lemma sum_edgeSet_edgeQ_sq_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (hconn : G.Connected)
    {θ : V → ℝ} (hθ_sum : ∑ i : V, θ i = 0) :
    ∑ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2 ≤
      ((3 * reParam G d + 2) / 8) ^ 2 * (∑ i : V, |θ i|) ^ 2 *
        (θ ⬝ᵥ (G.resistorNetwork 1).laplacianMatrix.mulVec θ) := by
  let S₁ : ℝ := ∑ i : V, |θ i|
  let c : ℝ := ((3 * reParam G d + 2) / 8) * S₁
  have hpt : ∀ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2 ≤ c ^ 2 * edgeSqDiff θ e.1 :=
    fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hle := abs_edgeQ_mk_le hconn d hθ_sum (G.mem_edgeSet.mp he)
        have hsq : |edgeQ G d θ s(u, v)| ^ 2 ≤ (c * |θ u - θ v|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs] at hsq
        refine hsq.trans_eq ?_
        rw [mul_pow, sq_abs, edgeSqDiff_mk]
  have hsum :
      ∑ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2 ≤ c ^ 2 * ∑ e : G.edgeSet, edgeSqDiff θ e.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ hpt e
  rw [sum_edgeSet_edgeSqDiff_eq] at hsum
  refine hsum.trans_eq ?_
  dsimp only [c]
  ring

/-- One-step MGF exponential bound: for a finite connected `d`-regular graph `G` with `|V| ≥ 2`,
a zero-sum vector `θ` with `‖θ‖₁ ≤ (3 * (Re_G + 1))⁻¹`, and `0 ≤ w ≤ 1`,
`|E|⁻¹ ∑_{e ∈ E} exp(w ⟨θ, c_e⟩ + 4 (R(A_e θ) - R(θ))) ≤ 1`. -/
theorem one_step_mgf_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {d : ℕ} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) {θ : V → ℝ}
    (hθ_sum : ∑ i : V, θ i = 0) (hθ_l1 : ∑ i : V, |θ i| ≤ (3 * (reParam G d + 1))⁻¹)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (Fintype.card G.edgeSet : ℝ)⁻¹ *
        ∑ e : G.edgeSet,
          Real.exp (w * (θ ⬝ᵥ edgeCenteredVec e.1) +
            4 * (rQuad G d (averagingMatrix e.1 *ᵥ θ) - rQuad G d θ)) ≤ 1 := by
  let S₁ : ℝ := ∑ i : V, |θ i|
  let Re : ℝ := reParam G d
  let L := (G.resistorNetwork 1).laplacianMatrix
  let y : G.edgeSet → ℝ := fun e ↦ w * edgeZ θ e.1 + 4 * edgeQ G d θ e.1
  have hS1_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hRe_nn : 0 ≤ Re := reParam_nonneg G d
  have hL_nn : 0 ≤ θ ⬝ᵥ L.mulVec θ := by
    simpa only [star_trivial] using
      (G.resistorNetwork 1).posSemidef_laplacianMatrix.dotProduct_mulVec_nonneg θ
  have hz2_nn : 0 ≤ ∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : 3 * (Re + 1) * S₁ ≤ 1 := by
    have hden : (3 * (Re + 1)) ≠ 0 := by linarith
    calc 3 * (Re + 1) * S₁
        ≤ 3 * (Re + 1) * (3 * (Re + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left hθ_l1 (by linarith)
      _ = 1 := mul_inv_cancel₀ hden
  have hS1_bound : (3 * Re + 2) * S₁ ≤ 1 := by nlinarith
  have hy_abs : ∀ e : G.edgeSet, |y e| ≤ 1 / 2 := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      have hz_abs : |edgeZ θ s(u, v)| ≤ S₁ / 2 := by
        dsimp only [edgeZ]
        rw [dotProduct_edgeCenteredVec_of_sum_zero hθ_sum, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hadd : |θ u + θ v| ≤ S₁ := (abs_add_le _ _).trans (abs_add_abs_le_sum_abs hadj.ne θ)
        linarith
      have hwz_abs : |w * edgeZ θ s(u, v)| ≤ S₁ / 2 := by
        rw [abs_mul, abs_of_nonneg hw0]
        calc w * |edgeZ θ s(u, v)|
            ≤ 1 * (S₁ / 2) := mul_le_mul hw1 hz_abs (abs_nonneg _) (by positivity)
          _ = S₁ / 2 := one_mul _
      have hq_abs : 4 * |edgeQ G d θ s(u, v)| ≤ S₁ / 2 := by
        have hq := abs_edgeQ_mk_le hconn d hθ_sum hadj
        have hdiff_le : |θ u - θ v| ≤ S₁ := by
          have hsub : |θ u - θ v| ≤ |θ u| + |θ v| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (θ u) (-θ v)
          exact hsub.trans (abs_add_abs_le_sum_abs hadj.ne θ)
        have hq_s1 : |edgeQ G d θ s(u, v)| ≤ ((3 * Re + 2) / 8) * S₁ * S₁ :=
          hq.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
        have h4q : 4 * |edgeQ G d θ s(u, v)| ≤ ((3 * Re + 2) * S₁) * (S₁ / 2) := by linarith
        exact h4q.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hS1_bound (by positivity))
      have hinv3 : (3 * (Re + 1))⁻¹ ≤ (3 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ 3 * (Re + 1))
      have htri : |y ⟨s(u, v), he⟩| ≤ |w * edgeZ θ s(u, v)| + 4 * |edgeQ G d θ s(u, v)| := by
        dsimp only [y]
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul 4, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [htri, hwz_abs, hq_abs, hθ_l1, hinv3]
  have hsum_y : ∑ e : G.edgeSet, y e ≤
      -4 * ∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2 - 2 * (θ ⬝ᵥ L.mulVec θ) := by
    simp_rw [y, Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeSet_edgeZ_eq_zero hreg hθ_sum,
      mul_zero, zero_add]
    linarith [sum_edgeSet_edgeQ_le hconn hreg hθ_sum]
  have hsum_y2 : ∑ e : G.edgeSet, (y e) ^ 2 ≤
      2 * ∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2 + (1 / 2 : ℝ) * (θ ⬝ᵥ L.mulVec θ) := by
    have hpt2 : ∀ e : G.edgeSet, (y e) ^ 2 ≤ 2 * (edgeZ θ e.1) ^ 2 + 32 * (edgeQ G d θ e.1) ^ 2 :=
      fun e ↦ by
        dsimp only [y]
        have hsq : (w * edgeZ θ e.1 + 4 * edgeQ G d θ e.1) ^ 2 ≤
            2 * (w * edgeZ θ e.1) ^ 2 + 2 * (4 * edgeQ G d θ e.1) ^ 2 := by
          nlinarith [sq_nonneg (w * edgeZ θ e.1 - 4 * edgeQ G d θ e.1)]
        have hw2 : (w * edgeZ θ e.1) ^ 2 ≤ (edgeZ θ e.1) ^ 2 := by
          rw [mul_pow]
          have hw_sq : w ^ 2 ≤ 1 := by nlinarith
          exact mul_le_of_le_one_left (sq_nonneg _) hw_sq
        linarith
    have hsum2 : ∑ e : G.edgeSet, (y e) ^ 2 ≤
        2 * ∑ e : G.edgeSet, (edgeZ θ e.1) ^ 2 + 32 * ∑ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2 := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset G.edgeSet)) fun e _ ↦ hpt2 e
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
      exact h
    have h32q : 32 * ∑ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2 ≤ (1 / 2 : ℝ) * (θ ⬝ᵥ L.mulVec θ) := by
      have hq2 := sum_edgeSet_edgeQ_sq_le (d := d) hconn hθ_sum
      have hcoeff_sq : ((3 * Re + 2) * S₁) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ (3 * Re + 2) * S₁ := by positivity
        nlinarith
      calc 32 * ∑ e : G.edgeSet, (edgeQ G d θ e.1) ^ 2
          ≤ 32 * (((3 * Re + 2) / 8) ^ 2 * S₁ ^ 2 * (θ ⬝ᵥ L.mulVec θ)) :=
            mul_le_mul_of_nonneg_left hq2 (by norm_num)
        _ = (1 / 2 : ℝ) * ((3 * Re + 2) * S₁) ^ 2 * (θ ⬝ᵥ L.mulVec θ) := by ring
        _ ≤ (1 / 2 : ℝ) * 1 * (θ ⬝ᵥ L.mulVec θ) := by
            refine mul_le_mul_of_nonneg_right ?_ hL_nn
            exact mul_le_mul_of_nonneg_left hcoeff_sq (by norm_num)
        _ = (1 / 2 : ℝ) * (θ ⬝ᵥ L.mulVec θ) := by ring
    linarith
  have hsum_yy2 : ∑ e : G.edgeSet, (y e + (y e) ^ 2) ≤ 0 := by
    rw [Finset.sum_add_distrib]
    linarith
  have hexp : ∑ e : G.edgeSet, Real.exp (y e) ≤ (Fintype.card G.edgeSet : ℝ) := by
    have hpt_exp : ∀ e : G.edgeSet, Real.exp (y e) ≤ 1 + (y e + (y e) ^ 2) := fun e ↦ by
      have h := Real.abs_exp_sub_one_sub_id_le (by linarith [hy_abs e] : |y e| ≤ 1)
      linarith [(abs_le.mp h).2]
    have hsum_exp : ∑ e : G.edgeSet, Real.exp (y e) ≤
        ∑ _ : G.edgeSet, (1 : ℝ) + ∑ e : G.edgeSet, (y e + (y e) ^ 2) := by
      simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum fun e _ ↦ hpt_exp e
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_exp
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card G.edgeSet : ℝ) :=
    Nat.cast_pos.mpr (card_edgeSet_pos hconn h2)
  calc (Fintype.card G.edgeSet : ℝ)⁻¹ * ∑ e : G.edgeSet, Real.exp (y e)
      ≤ (Fintype.card G.edgeSet : ℝ)⁻¹ * (Fintype.card G.edgeSet : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

end OneStepMGF

/-! ### 3. Global MGF Bound -/

section MGFBound

/-- Global moment generating function bound: for a finite connected `d`-regular graph `G` with
`|V| ≥ 2`, any arrival sequence `0 ≤ w s ≤ 1`, any `t : ℕ`, and any zero-sum vector `θ` with
`‖θ‖₁ ≤ (3 * (Re_G + 1))⁻¹`, we have `mgf G w t θ ≤ Real.exp (4 * rQuad G d θ)`. -/
theorem mgf_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) (t : ℕ)
    {θ : V → ℝ} (hθ_sum : ∑ i : V, θ i = 0)
    (hθ_l1 : ∑ i : V, |θ i| ≤ (3 * (reParam G d + 1))⁻¹) :
    mgf G w t θ ≤ Real.exp (4 * rQuad G d θ) := by
  classical
  induction t generalizing θ with
  | zero =>
    rw [mgf_zero hconn h2]
    exact Real.one_le_exp (mul_nonneg (by positivity) (rQuad_nonneg G d θ))
  | succ t ih =>
    rw [mgf_succ hconn h2]
    have hstep : ∀ e : G.edgeSet,
        Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) *
            mgf G w t (averagingMatrix e.1 *ᵥ θ) ≤
          Real.exp (4 * rQuad G d θ) *
            Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1) +
              4 * (rQuad G d (averagingMatrix e.1 *ᵥ θ) - rQuad G d θ)) := fun e ↦ by
      have hsum_e : ∑ i : V, (averagingMatrix e.1 *ᵥ θ) i = 0 :=
        (sum_averagingMatrix_mulVec e.1 θ).trans hθ_sum
      have hl1_e : ∑ i : V, |(averagingMatrix e.1 *ᵥ θ) i| ≤ (3 * (reParam G d + 1))⁻¹ :=
        (l1_norm_averagingMatrix_mulVec_le e.1 θ).trans hθ_l1
      have hih := ih hsum_e hl1_e
      have hmul := mul_le_mul_of_nonneg_left hih
        (Real.exp_pos (w t * (θ ⬝ᵥ edgeCenteredVec e.1))).le
      refine hmul.trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hsum :
        ∑ e : G.edgeSet,
            Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) *
              mgf G w t (averagingMatrix e.1 *ᵥ θ) ≤
          Real.exp (4 * rQuad G d θ) *
            ∑ e : G.edgeSet,
              Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1) +
                4 * (rQuad G d (averagingMatrix e.1 *ᵥ θ) - rQuad G d θ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦ hstep e
    have hdiv :
        (Fintype.card G.edgeSet : ℝ)⁻¹ *
            ∑ e : G.edgeSet,
              Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) *
                mgf G w t (averagingMatrix e.1 *ᵥ θ) ≤
          Real.exp (4 * rQuad G d θ) *
            ((Fintype.card G.edgeSet : ℝ)⁻¹ *
              ∑ e : G.edgeSet,
                Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1) +
                  4 * (rQuad G d (averagingMatrix e.1 *ᵥ θ) - rQuad G d θ))) := by
      calc (Fintype.card G.edgeSet : ℝ)⁻¹ * _
          ≤ (Fintype.card G.edgeSet : ℝ)⁻¹ * (Real.exp (4 * rQuad G d θ) * _) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    have hone := one_step_mgf_bound hconn h2 hreg hθ_sum hθ_l1 (hw t).1 (hw t).2
    calc (Fintype.card G.edgeSet : ℝ)⁻¹ *
          ∑ e : G.edgeSet,
            Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) *
              mgf G w t (averagingMatrix e.1 *ᵥ θ)
        ≤ Real.exp (4 * rQuad G d θ) *
            ((Fintype.card G.edgeSet : ℝ)⁻¹ *
              ∑ e : G.edgeSet,
                Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1) +
                  4 * (rQuad G d (averagingMatrix e.1 *ᵥ θ) - rQuad G d θ))) := hdiv
      _ ≤ Real.exp (4 * rQuad G d θ) * 1 :=
          mul_le_mul_of_nonneg_left hone (Real.exp_pos _).le
      _ = Real.exp (4 * rQuad G d θ) := mul_one _

end MGFBound

end Papers.arxiv_2607_00966

end
