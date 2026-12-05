module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Directional Tanner Weights and Directional Degeneracy Enumerator

This module formalizes the directional Tanner-graph weighting framework, degeneracy-class
quotient structure, per-qubit weight reduction, directional distance bounds, and
directionality-induced degeneracy bound from Sections 2, 3, 4.1, and 4.2 of Mohammad Rowshan,
*Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy* (`arXiv:2601.07240v1`).

## Main declarations

* `Papers.arxiv_2601_07240.solutionSetX`,
  `Papers.arxiv_2601_07240.DegeneracyClassX`,
  `Papers.arxiv_2601_07240.mkDegeneracyClassX`,
  `Papers.arxiv_2601_07240.degeneracyClassXEquiv`,
  `Papers.arxiv_2601_07240.card_degeneracyClassX`:
  affine `Z`-syndrome solution set and quotient degeneracy classes `(e₀ + C_Z) / S_X` of size
  `2 ^ Q.logicalDim`, invariant under the choice of syndrome representative `e₀`.
* `Papers.arxiv_2601_07240.DirectionalAnnotation`,
  `Papers.arxiv_2601_07240.DirectionalAnnotation.perQubitWeight`,
  `Papers.arxiv_2601_07240.directionalCost`,
  `Papers.arxiv_2601_07240.incidentEdgeCost`,
  `Papers.arxiv_2601_07240.edge_to_qubit_reduction`:
  nonnegative Tanner-edge orientation weights `(D_X, D_Z)`, per-qubit directional weights `w_i`,
  weighted Hamming cost `\Delta_{\bm w}(E)`, and exact reduction from incident edge weights to
  per-qubit weights, together with concrete witnesses on the `⟦4, 2, 2⟧` CSS code and the
  three-qubit Tanner graph.
* `Papers.arxiv_2601_07240.classScore`,
  `Papers.arxiv_2601_07240.directionalEnumeratorX`,
  `Papers.arxiv_2601_07240.directionalEnumeratorX_zero`,
  `Papers.arxiv_2601_07240.lowCostClassCount`,
  `Papers.arxiv_2601_07240.tail_bound_low_cost_classes`:
  coset-leader class score `\Delta_*([e])`, directional degeneracy enumerator
  `\Gamma_X(s_Z; \beta)`, evaluation at `\beta = 0`, and exponential tail bound for low-cost
  degeneracy classes.
* `Papers.arxiv_2601_07240.weightMin`, `Papers.arxiv_2601_07240.weightMax`,
  `Papers.arxiv_2601_07240.directionalStabilizerMinDistance`,
  `Papers.arxiv_2601_07240.directionalLogicalMinDistance`,
  `Papers.arxiv_2601_07240.directional_vs_hamming_distance`:
  scaling inequalities comparing directional stabilizer and logical minimum distances with
  classical Hamming distances.
* `Papers.arxiv_2601_07240.concentrationFactor`,
  `Papers.arxiv_2601_07240.directionality_induced_degeneracy_bound`:
  worst-case directional concentration factor and upper bound on admissible degenerate error
  classes via the CSS quantum Singleton bound.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`):
* Section 2 (, Definition 1, ): `solutionSetX`,
  `DegeneracyClassX`, `mkDegeneracyClassX`, `degeneracyClassXEquiv`, `card_degeneracyClassX`.
* Section 3.1 (Definition 2, , , Figure 1
  , Proposition 1 ): `DirectionalAnnotation`,
  `DirectionalAnnotation.perQubitWeight`, `directionalCost`, `incidentEdgeCost`,
  `edge_to_qubit_reduction`, `figDirTanner_perQubitWeight`, `fourTwoTwoDirectionalAnnotation`.
* Section 3.2 (Definition 3 , Definition 4 , Lemma 1
  ): `classScore`, `directionalEnumeratorX`, `directionalEnumeratorX_zero`,
  `lowCostClassCount`, `tail_bound_low_cost_classes`.
* Section 4.1 (Proposition 2 ): `weightMin`, `weightMax`,
  `directionalStabilizerMinDistance`, `directionalLogicalMinDistance`,
  `directional_vs_hamming_distance`.
* Section 4.2 (Lemma 2 ): `concentrationFactor`,
  `concentrationFactor_le_one`, `concentrationFactor_univ`,
  `directionality_induced_degeneracy_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07240

open Finset Matrix

/-! ### 1. Degeneracy classes for a fixed syndrome -/

section DegeneracyClasses

variable {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)

/-- The affine set of `X`-error patterns `e : ι → ZMod 2` producing a given `Z`-syndrome
`sZ : mZ → ZMod 2`. -/
def solutionSetX (sZ : mZ → ZMod 2) : Set (ι → ZMod 2) :=
  {e : ι → ZMod 2 | Q.hZ *ᵥ e = sZ}

/-- Definitional unfolding of `solutionSetX`. -/
theorem solutionSetX_def (sZ : mZ → ZMod 2) :
    solutionSetX Q sZ = {e : ι → ZMod 2 | Q.hZ *ᵥ e = sZ} := rfl

@[simp]
theorem mem_solutionSetX_iff {sZ : mZ → ZMod 2} {e : ι → ZMod 2} :
    e ∈ solutionSetX Q sZ ↔ Q.hZ *ᵥ e = sZ := Iff.rfl

/-- An `X`-error pattern `e` solves `Q.hZ *ᵥ e = Q.hZ *ᵥ e₀` if and only if `e - e₀ ∈ Q.zCode`. -/
theorem mem_solutionSetX_self_iff {e₀ e : ι → ZMod 2} :
    e ∈ solutionSetX Q (Q.hZ *ᵥ e₀) ↔ e - e₀ ∈ Q.zCode := by
  rw [mem_solutionSetX_iff, InformationTheory.CSSCode.mem_zCode_iff, Matrix.mulVec_sub,
    sub_eq_zero]

/-- The type of `X`-degeneracy classes `(e₀ + Q.zCode) / Q.xStabilizer` relative to a representative
error `e₀ : ι → ZMod 2` with `Z`-syndrome `Q.hZ *ᵥ e₀`. -/
noncomputable def DegeneracyClassX (_e₀ : ι → ZMod 2) : Type _ :=
  Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype

noncomputable instance instAddCommGroupDegeneracyClassX (e₀ : ι → ZMod 2) :
    AddCommGroup (DegeneracyClassX Q e₀) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance instModuleDegeneracyClassX (e₀ : ι → ZMod 2) :
    Module (ZMod 2) (DegeneracyClassX Q e₀) :=
  Submodule.Quotient.module _

instance instFiniteDegeneracyClassX (e₀ : ι → ZMod 2) :
    Finite (DegeneracyClassX Q e₀) :=
  Quotient.finite _

noncomputable instance instFintypeDegeneracyClassX (e₀ : ι → ZMod 2) :
    Fintype (DegeneracyClassX Q e₀) :=
  Fintype.ofFinite _

instance instNonemptyDegeneracyClassX (e₀ : ι → ZMod 2) :
    Nonempty (DegeneracyClassX Q e₀) :=
  ⟨(0 : DegeneracyClassX Q e₀)⟩

/-- Project a syndrome-consistent error `e ∈ solutionSetX Q (Q.hZ *ᵥ e₀)` to its degeneracy
class `[e - e₀] ∈ DegeneracyClassX Q e₀`. -/
noncomputable def mkDegeneracyClassX (e₀ : ι → ZMod 2) (e : solutionSetX Q (Q.hZ *ᵥ e₀)) :
    DegeneracyClassX Q e₀ :=
  Submodule.Quotient.mk ⟨(e : ι → ZMod 2) - e₀, (mem_solutionSetX_self_iff Q).mp e.2⟩

/-- Two solutions `e, e'` with the same syndrome `Q.hZ *ᵥ e₀` represent the same degeneracy class
if and only if their difference lies in `Q.xStabilizer`. -/
theorem mkDegeneracyClassX_eq_iff (e₀ : ι → ZMod 2)
    (e e' : solutionSetX Q (Q.hZ *ᵥ e₀)) :
    mkDegeneracyClassX Q e₀ e = mkDegeneracyClassX Q e₀ e' ↔
      (e : ι → ZMod 2) - (e' : ι → ZMod 2) ∈ Q.xStabilizer := by
  change Submodule.Quotient.mk
      (⟨(e : ι → ZMod 2) - e₀, (mem_solutionSetX_self_iff Q).mp e.2⟩ : Q.zCode) =
    Submodule.Quotient.mk
      (⟨(e' : ι → ZMod 2) - e₀, (mem_solutionSetX_self_iff Q).mp e'.2⟩ : Q.zCode) ↔ _
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  change ((e : ι → ZMod 2) - e₀) - ((e' : ι → ZMod 2) - e₀) ∈ Q.xStabilizer ↔ _
  rw [sub_sub_sub_cancel_right]

/-- Affine translation equivalence `DegeneracyClassX Q e₀ ≃ DegeneracyClassX Q e₁` between any
two representatives `e₀, e₁` sharing the same `Z`-syndrome `Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁`. -/
noncomputable def degeneracyClassXEquiv {e₀ e₁ : ι → ZMod 2}
    (he : Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁) :
    DegeneracyClassX Q e₀ ≃ DegeneracyClassX Q e₁ :=
  let d : Q.zCode := ⟨e₀ - e₁, by
    rw [InformationTheory.CSSCode.mem_zCode_iff, Matrix.mulVec_sub, he, sub_self]⟩
  (Equiv.addRight (Submodule.Quotient.mk d) :
    (Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype) ≃
      (Q.zCode ⧸ Q.xStabilizer.comap Q.zCode.subtype))

@[simp]
theorem degeneracyClassXEquiv_apply {e₀ e₁ : ι → ZMod 2}
    (he : Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁) (z : Q.zCode) :
    degeneracyClassXEquiv Q he (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (z + ⟨e₀ - e₁, by
        rw [InformationTheory.CSSCode.mem_zCode_iff, Matrix.mulVec_sub, he, sub_self]⟩) := rfl

/-- The affine translation equivalence commutes with `mkDegeneracyClassX`. -/
theorem degeneracyClassXEquiv_mk {e₀ e₁ : ι → ZMod 2}
    (he : Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁) (e : solutionSetX Q (Q.hZ *ᵥ e₀)) :
    degeneracyClassXEquiv Q he (mkDegeneracyClassX Q e₀ e) =
      mkDegeneracyClassX Q e₁ ⟨e.1, he ▸ e.2⟩ := by
  rw [mkDegeneracyClassX, degeneracyClassXEquiv_apply, mkDegeneracyClassX]
  congr 1
  ext i
  simp only [Submodule.coe_add, Pi.sub_apply, Pi.add_apply]
  ring

/-- For every representative `e₀`, the number of `X`-degeneracy classes is `2 ^ Q.logicalDim`. -/
theorem card_degeneracyClassX (e₀ : ι → ZMod 2) :
    Nat.card (DegeneracyClassX Q e₀) = 2 ^ Q.logicalDim := by
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := DegeneracyClassX Q e₀)
  have hfin : Module.finrank (ZMod 2) (DegeneracyClassX Q e₀) = Q.logicalDim :=
    Q.logicalDim_eq_finrank_quotient.symm
  rw [Nat.card_eq_fintype_card, hcard, ZMod.card 2, hfin]

end DegeneracyClasses

/-! ### 2. Directional Tanner annotations and edge-to-qubit reduction -/

section DirectionalWeights

/-- Nonnegative directional edge weights `(D_X, D_Z)` supported on the `X`- and `Z`-Tanner graphs
of a binary CSS code `Q`. -/
@[ext]
structure DirectionalAnnotation {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) where
  /-- Nonnegative orientation weights `D_X(i, j)` on `X`-Tanner edges. -/
  dX : ι → mX → ℝ
  /-- Nonnegative orientation weights `D_Z(i, j)` on `Z`-Tanner edges. -/
  dZ : ι → mZ → ℝ
  /-- Nonnegativity of `X`-Tanner edge weights. -/
  dX_nonneg : ∀ i j, 0 ≤ dX i j
  /-- Nonnegativity of `Z`-Tanner edge weights. -/
  dZ_nonneg : ∀ i j, 0 ≤ dZ i j
  /-- Support condition on the `X`-Tanner graph: `D_X(i, j) = 0` whenever `Q.hX j i = 0`. -/
  dX_supp : ∀ i j, Q.hX j i = 0 → dX i j = 0
  /-- Support condition on the `Z`-Tanner graph: `D_Z(i, j) = 0` whenever `Q.hZ j i = 0`. -/
  dZ_supp : ∀ i j, Q.hZ j i = 0 → dZ i j = 0

namespace DirectionalAnnotation

variable {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
  {Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι}

/-- The per-qubit directional weight `w_i = ∑_j D_X(i, j) + ∑_j D_Z(i, j)` obtained by summing
incident Tanner-edge weights at qubit `i`. -/
def perQubitWeight (ann : DirectionalAnnotation Q) (i : ι) : ℝ :=
  ∑ j : mX, ann.dX i j + ∑ j : mZ, ann.dZ i j

/-- Definitional unfolding of `DirectionalAnnotation.perQubitWeight`. -/
theorem perQubitWeight_def (ann : DirectionalAnnotation Q) (i : ι) :
    ann.perQubitWeight i = ∑ j : mX, ann.dX i j + ∑ j : mZ, ann.dZ i j := rfl

/-- Per-qubit directional weights are nonnegative. -/
theorem perQubitWeight_nonneg (ann : DirectionalAnnotation Q) (i : ι) :
    0 ≤ ann.perQubitWeight i :=
  add_nonneg (sum_nonneg fun j _ ↦ ann.dX_nonneg i j) (sum_nonneg fun j _ ↦ ann.dZ_nonneg i j)

/-- Restricting the per-qubit weight sums to the Tanner neighborhoods `N_X(i)` and `N_Z(i)` gives
the same weight `w_i`. -/
theorem perQubitWeight_eq_sum_neighbors (ann : DirectionalAnnotation Q) (i : ι) :
    ann.perQubitWeight i =
      ∑ j ∈ Finset.univ.filter (fun j ↦ Q.hX j i ≠ 0), ann.dX i j +
        ∑ j ∈ Finset.univ.filter (fun j ↦ Q.hZ j i ≠ 0), ann.dZ i j := by
  rw [perQubitWeight_def]
  congr 1
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact ann.dX_supp i j hj
  · symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    exact ann.dZ_supp i j hj

end DirectionalAnnotation

/-- The weighted Hamming directional cost `\Delta_{\bm w}(E) = ∑_i w_i E_i` of a binary error
pattern `E : ι → ZMod 2` with per-qubit weights `w : ι → ℝ`. -/
def directionalCost {ι : Type*} [Fintype ι] (w : ι → ℝ) (E : ι → ZMod 2) : ℝ :=
  ∑ i : ι, w i * ((E i).val : ℝ)

/-- Definitional unfolding of `directionalCost`. -/
theorem directionalCost_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (E : ι → ZMod 2) :
    directionalCost w E = ∑ i : ι, w i * ((E i).val : ℝ) := rfl

@[simp]
theorem directionalCost_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    directionalCost w 0 = 0 := by
  simp [directionalCost_def]

/-- `directionalCost` is linear in the weight vector `w`. -/
theorem directionalCost_add_left {ι : Type*} [Fintype ι] (w₁ w₂ : ι → ℝ) (E : ι → ZMod 2) :
    directionalCost (w₁ + w₂) E = directionalCost w₁ E + directionalCost w₂ E := by
  simp [directionalCost_def, add_mul, Finset.sum_add_distrib]

/-- `directionalCost` is homogeneous in the weight vector `w`. -/
theorem directionalCost_smul_left {ι : Type*} [Fintype ι] (c : ℝ) (w : ι → ℝ) (E : ι → ZMod 2) :
    directionalCost (c • w) E = c * directionalCost w E := by
  simp [directionalCost_def, mul_assoc, Finset.mul_sum]

/-- When `∀ i, 0 ≤ w i`, `directionalCost w E` is nonnegative. -/
theorem directionalCost_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (E : ι → ZMod 2) :
    0 ≤ directionalCost w E :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Nat.cast_nonneg _)

/-- Total directional edge weight `\Delta_D(E)` incident to the support `{i | E i = 1}` of a
binary error pattern `E`. -/
def incidentEdgeCost {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι}
    (ann : DirectionalAnnotation Q) (E : ι → ZMod 2) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ E i = 1), (∑ j : mX, ann.dX i j + ∑ j : mZ, ann.dZ i j)

/-- Definitional unfolding of `incidentEdgeCost`. -/
theorem incidentEdgeCost_def {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι}
    (ann : DirectionalAnnotation Q) (E : ι → ZMod 2) :
    incidentEdgeCost ann E =
      ∑ i ∈ Finset.univ.filter (fun i ↦ E i = 1),
        (∑ j : mX, ann.dX i j + ∑ j : mZ, ann.dZ i j) := rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Edge-to-qubit reduction**: the total weight of Tanner edges incident to the support of `E`
equals the weighted Hamming cost `\Delta_{\bm w}(E)` with `w = ann.perQubitWeight`. -/
theorem edge_to_qubit_reduction {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    {Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι}
    (ann : DirectionalAnnotation Q) (E : ι → ZMod 2) :
    incidentEdgeCost ann E = directionalCost ann.perQubitWeight E := by
  rw [incidentEdgeCost_def, directionalCost_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod2_eq_zero_or_one (E i) with h | h <;>
    simp [h, hv0, hv1, DirectionalAnnotation.perQubitWeight_def]

/-! #### Concrete Tanner-graph witnesses -/

/-- Exact Tanner-graph per-qubit weight computation for the three-qubit toy graph with `X`-check
`[1, 1, 0]` (`InformationTheory.nonCommutingHX (ZMod 2)`) and `Z`-check `[0, 1, 1]`
(`InformationTheory.nonCommutingHZ (ZMod 2)`), where `w 0 = dX₁₁`, `w 1 = dX₂₁ + dZ₂₁`, and
`w 2 = dZ₃₁`. -/
theorem figDirTanner_perQubitWeight (dX₁₁ dX₂₁ dZ₂₁ dZ₃₁ : ℝ) :
    let dX : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then dX₁₁ else if i = 1 then dX₂₁ else 0
    let dZ : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 1 then dZ₂₁ else if i = 2 then dZ₃₁ else 0
    let w : Fin 3 → ℝ := fun i ↦
      ∑ j ∈ Finset.univ.filter (fun j ↦ InformationTheory.nonCommutingHX (ZMod 2) j i ≠ 0),
        dX i j +
      ∑ j ∈ Finset.univ.filter (fun j ↦ InformationTheory.nonCommutingHZ (ZMod 2) j i ≠ 0),
        dZ i j
    w 0 = dX₁₁ ∧ w 1 = dX₂₁ + dZ₂₁ ∧ w 2 = dZ₃₁ := by
  dsimp only
  simp only [Finset.sum_filter, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hX0 : InformationTheory.nonCommutingHX (ZMod 2) 0 0 ≠ 0 := by decide
  have hX1 : InformationTheory.nonCommutingHX (ZMod 2) 0 1 ≠ 0 := by decide
  have hX2 : ¬ InformationTheory.nonCommutingHX (ZMod 2) 0 2 ≠ 0 := by decide
  have hZ0 : ¬ InformationTheory.nonCommutingHZ (ZMod 2) 0 0 ≠ 0 := by decide
  have hZ1 : InformationTheory.nonCommutingHZ (ZMod 2) 0 1 ≠ 0 := by decide
  have hZ2 : InformationTheory.nonCommutingHZ (ZMod 2) 0 2 ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp [hX0, hX1, hX2, hZ0, hZ1, hZ2]

/-- Concrete directional annotation on the `⟦4, 2, 2⟧` quantum MDS CSS code
`InformationTheory.fourTwoTwoCSSCode` with horizontal-gradient edge weights `dX i 0 = (i.1 + 1 : ℝ)`
and `dZ i 0 = 0`, yielding per-qubit weights `w i = (i.1 + 1 : ℝ)`. -/
def fourTwoTwoDirectionalAnnotation :
    DirectionalAnnotation InformationTheory.fourTwoTwoCSSCode where
  dX i _ := (i.1 + 1 : ℝ)
  dZ _ _ := 0
  dX_nonneg i _ := by positivity
  dZ_nonneg _ _ := le_rfl
  dX_supp i j h0 := by
    have h1 : InformationTheory.fourTwoTwoCSSCode.hX j i = 1 := rfl
    rw [h1] at h0
    exact absurd h0 one_ne_zero
  dZ_supp _ _ _ := rfl

/-- The per-qubit directional weights of `fourTwoTwoDirectionalAnnotation` equal `i.1 + 1`. -/
theorem fourTwoTwoDirectionalAnnotation_perQubitWeight (i : Fin 4) :
    fourTwoTwoDirectionalAnnotation.perQubitWeight i = (i.1 + 1 : ℝ) := by
  simp [DirectionalAnnotation.perQubitWeight_def, fourTwoTwoDirectionalAnnotation]

end DirectionalWeights

/-! ### 3. Class scores, directional degeneracy enumerator, and tail bound -/

section Enumerator

variable {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)

/-- The directional class score `\Delta_*([e]) = \min_{u \in S_X} \Delta_{\bm w}(e + u)` of a
degeneracy class in `DegeneracyClassX Q e₀`. -/
noncomputable def classScore (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] :
    DegeneracyClassX Q e₀ → ℝ :=
  @Quotient.lift (↥Q.zCode) ℝ
    (Submodule.quotientRel (Q.xStabilizer.comap Q.zCode.subtype))
    (fun z : Q.zCode ↦
      Finset.univ.inf' Finset.univ_nonempty
        (fun u : Q.xStabilizer ↦ directionalCost w (e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2))))
    (fun z₁ z₂ hrel ↦ by
      change (Submodule.quotientRel (Q.xStabilizer.comap Q.zCode.subtype)) z₁ z₂ at hrel
      rw [Submodule.quotientRel_def, Submodule.mem_comap] at hrel
      change (z₁ : ι → ZMod 2) - (z₂ : ι → ZMod 2) ∈ Q.xStabilizer at hrel
      let d : Q.xStabilizer := ⟨(z₁ : ι → ZMod 2) - (z₂ : ι → ZMod 2), hrel⟩
      apply le_antisymm
      · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
        have hstep :
            Finset.univ.inf' Finset.univ_nonempty
              (fun v : Q.xStabilizer ↦
                directionalCost w (e₀ + (z₁ : ι → ZMod 2) + (v : ι → ZMod 2))) ≤
              directionalCost w
                (e₀ + (z₁ : ι → ZMod 2) + ((u - d : Q.xStabilizer) : ι → ZMod 2)) :=
          Finset.inf'_le _ (Finset.mem_univ (u - d))
        have hvec :
            e₀ + (z₁ : ι → ZMod 2) + ((u - d : Q.xStabilizer) : ι → ZMod 2) =
              e₀ + (z₂ : ι → ZMod 2) + (u : ι → ZMod 2) := by
          ext i
          simp only [AddSubgroupClass.coe_sub, Pi.add_apply, Pi.sub_apply, d]
          ring
        rwa [hvec] at hstep
      · refine Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_
        have hstep :
            Finset.univ.inf' Finset.univ_nonempty
              (fun v : Q.xStabilizer ↦
                directionalCost w (e₀ + (z₂ : ι → ZMod 2) + (v : ι → ZMod 2))) ≤
              directionalCost w
                (e₀ + (z₂ : ι → ZMod 2) + ((u + d : Q.xStabilizer) : ι → ZMod 2)) :=
          Finset.inf'_le _ (Finset.mem_univ (u + d))
        have hvec :
            e₀ + (z₂ : ι → ZMod 2) + ((u + d : Q.xStabilizer) : ι → ZMod 2) =
              e₀ + (z₁ : ι → ZMod 2) + (u : ι → ZMod 2) := by
          ext i
          simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply, d]
          ring
        rwa [hvec] at hstep)

/-- Evaluation of `classScore` on a coset representative `Submodule.Quotient.mk z`. -/
@[simp]
theorem classScore_mk (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] (z : Q.zCode) :
    classScore Q e₀ w (Submodule.Quotient.mk z) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun u : Q.xStabilizer ↦
          directionalCost w (e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2))) := rfl

/-- Every stabilizer-shifted representative `e₀ + z + u` has cost at least `classScore`. -/
theorem classScore_le (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer]
    (z : Q.zCode) (u : Q.xStabilizer) :
    classScore Q e₀ w (Submodule.Quotient.mk z) ≤
      directionalCost w (e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2)) :=
  Finset.inf'_le _ (Finset.mem_univ u)

/-- Every degeneracy class attains its `classScore` at some `X`-stabilizer `u : Q.xStabilizer`. -/
theorem exists_stabilizer_eq_classScore (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer]
    (z : Q.zCode) :
    ∃ u : Q.xStabilizer,
      directionalCost w (e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2)) =
        classScore Q e₀ w (Submodule.Quotient.mk z) := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun u : Q.xStabilizer ↦ directionalCost w (e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2)))
  exact ⟨u, hu.symm⟩

/-- When `∀ i, 0 ≤ w i`, every degeneracy class has nonnegative class score. -/
theorem classScore_nonneg (e₀ : ι → ZMod 2) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    [Fintype Q.xStabilizer] (c : DegeneracyClassX Q e₀) :
    0 ≤ classScore Q e₀ w c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ directionalCost_nonneg hw _

/-- `classScore` is invariant under changing the syndrome representative `e₀` to any `e₁` with
`Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁`. -/
theorem classScore_degeneracyClassXEquiv {e₀ e₁ : ι → ZMod 2}
    (he : Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁) (w : ι → ℝ) [Fintype Q.xStabilizer]
    (c : DegeneracyClassX Q e₀) :
    classScore Q e₁ w (degeneracyClassXEquiv Q he c) = classScore Q e₀ w c := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [degeneracyClassXEquiv_apply, classScore_mk, classScore_mk]
  refine congrArg (Finset.univ.inf' Finset.univ_nonempty) ?_
  ext u
  have hvec :
      e₁ + ((z + ⟨e₀ - e₁, by
        rw [InformationTheory.CSSCode.mem_zCode_iff, Matrix.mulVec_sub, he, sub_self]⟩ :
          Q.zCode) : ι → ZMod 2) + (u : ι → ZMod 2) =
        e₀ + (z : ι → ZMod 2) + (u : ι → ZMod 2) := by
    ext i
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hvec]

/-- The directional degeneracy enumerator
`\Gamma_X(s_Z; \beta) = ∑_{[e] \in \mathcal{D}_X(s_Z)} \exp(-\beta \Delta_*([e]))` at inverse
temperature / directional bias parameter `\beta`. -/
noncomputable def directionalEnumeratorX (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (β : ℝ) : ℝ :=
  ∑ c : DegeneracyClassX Q e₀, Real.exp (-β * classScore Q e₀ w c)

/-- Definitional unfolding of `directionalEnumeratorX`. -/
theorem directionalEnumeratorX_def (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (β : ℝ) :
    directionalEnumeratorX Q e₀ w β =
      ∑ c : DegeneracyClassX Q e₀, Real.exp (-β * classScore Q e₀ w c) := rfl

/-- At `\beta = 0`, the directional degeneracy enumerator equals `2 ^ Q.logicalDim`. -/
@[simp]
theorem directionalEnumeratorX_zero (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] :
    directionalEnumeratorX Q e₀ w 0 = (2 : ℝ) ^ Q.logicalDim := by
  simp only [directionalEnumeratorX_def, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    card_degeneracyClassX Q e₀, Nat.cast_pow, Nat.cast_ofNat]

/-- The directional degeneracy enumerator is strictly positive for every `β : ℝ`. -/
theorem directionalEnumeratorX_pos (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (β : ℝ) :
    0 < directionalEnumeratorX Q e₀ w β :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- `directionalEnumeratorX` does not depend on the choice of syndrome representative `e₀`. -/
theorem directionalEnumeratorX_congr {e₀ e₁ : ι → ZMod 2}
    (he : Q.hZ *ᵥ e₀ = Q.hZ *ᵥ e₁) (w : ι → ℝ) [Fintype Q.xStabilizer] (β : ℝ) :
    directionalEnumeratorX Q e₀ w β = directionalEnumeratorX Q e₁ w β := by
  rw [directionalEnumeratorX_def, directionalEnumeratorX_def]
  exact Fintype.sum_equiv (degeneracyClassXEquiv Q he) _ _ fun c ↦ by
    rw [classScore_degeneracyClassXEquiv Q he]

/-- The number `M_{\le t}` of `X`-degeneracy classes with class score at most `t`. -/
noncomputable def lowCostClassCount (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (t : ℝ) : ℕ :=
  (Finset.univ.filter fun c : DegeneracyClassX Q e₀ ↦ classScore Q e₀ w c ≤ t).card

/-- Definitional unfolding of `lowCostClassCount`. -/
theorem lowCostClassCount_def (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (t : ℝ) :
    lowCostClassCount Q e₀ w t =
      (Finset.univ.filter fun c : DegeneracyClassX Q e₀ ↦ classScore Q e₀ w c ≤ t).card := rfl

/-- **Tail bound for low-cost classes**: for every `β ≥ 0` and threshold `t : ℝ`,
`M_{\le t} ≤ \exp(\beta t) \Gamma_X(s_Z; \beta)`. -/
theorem tail_bound_low_cost_classes (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) :
    (lowCostClassCount Q e₀ w t : ℝ) ≤
      Real.exp (β * t) * directionalEnumeratorX Q e₀ w β := by
  let S : Finset (DegeneracyClassX Q e₀) :=
    Finset.univ.filter fun c : DegeneracyClassX Q e₀ ↦ classScore Q e₀ w c ≤ t
  have hsum_le :
      (lowCostClassCount Q e₀ w t : ℝ) * Real.exp (-β * t) ≤
        directionalEnumeratorX Q e₀ w β := by
    calc
      (lowCostClassCount Q e₀ w t : ℝ) * Real.exp (-β * t)
          = ∑ _c ∈ S, Real.exp (-β * t) := by
              rw [lowCostClassCount_def, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, Real.exp (-β * classScore Q e₀ w c) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            have hct : classScore Q e₀ w c ≤ t := (Finset.mem_filter.mp hc).2
            apply Real.exp_le_exp.mpr
            nlinarith
      _ ≤ ∑ c : DegeneracyClassX Q e₀, Real.exp (-β * classScore Q e₀ w c) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              fun _ _ _ ↦ (Real.exp_pos _).le
      _ = directionalEnumeratorX Q e₀ w β := rfl
  have hexp_pos : 0 < Real.exp (β * t) := Real.exp_pos (β * t)
  calc
    (lowCostClassCount Q e₀ w t : ℝ)
        = ((lowCostClassCount Q e₀ w t : ℝ) * Real.exp (-β * t)) * Real.exp (β * t) := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
            rw [Real.exp_zero, mul_one]
    _ ≤ directionalEnumeratorX Q e₀ w β * Real.exp (β * t) :=
          mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
    _ = Real.exp (β * t) * directionalEnumeratorX Q e₀ w β := mul_comm _ _

end Enumerator

/-! ### 4. Comparison of directional and Hamming minimum distances -/

section DistanceComparison

/-- The minimum per-qubit directional weight `w_{\min} = \min_i w_i`. -/
def weightMin {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- The maximum per-qubit directional weight `w_{\max} = \max_i w_i`. -/
def weightMax {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- Every coordinate weight is at least `weightMin w`. -/
theorem weightMin_le {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) (i : ι) :
    weightMin w ≤ w i :=
  Finset.inf'_le w (Finset.mem_univ i)

/-- Every coordinate weight is at most `weightMax w`. -/
theorem le_weightMax {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) (i : ι) :
    w i ≤ weightMax w :=
  Finset.le_sup' w (Finset.mem_univ i)

/-- When `∀ i, 0 ≤ w i`, `weightMin w` is nonnegative. -/
theorem weightMin_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ weightMin w :=
  Finset.le_inf' Finset.univ_nonempty w fun i _ ↦ hw i

/-- When `∀ i, 0 ≤ w i`, `weightMax w` is nonnegative. -/
theorem weightMax_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ weightMax w :=
  (hw (Classical.arbitrary ι)).trans (le_weightMax w _)

/-- Pointwise comparison between directional cost and Hamming weight:
`w_{\min} \mathrm{wt}(v) ≤ \Delta_{\bm w}(v) ≤ w_{\max} \mathrm{wt}(v)`. -/
theorem weightMin_mul_hammingNorm_le_and_le_weightMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (v : ι → ZMod 2) :
    weightMin w * (hammingNorm v : ℝ) ≤ directionalCost w v ∧
      directionalCost w v ≤ weightMax w * (hammingNorm v : ℝ) := by
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have hsum :
      directionalCost w v = ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), w i := by
    rw [directionalCost_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h, hv0, hv1]
  have hcard : ((Finset.univ.filter (fun i ↦ v i ≠ 0)).card : ℝ) = (hammingNorm v : ℝ) := rfl
  rw [hsum, ← hcard]
  constructor
  · calc
      weightMin w * ((Finset.univ.filter (fun i ↦ v i ≠ 0)).card : ℝ)
          = ∑ _i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), weightMin w := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), w i :=
            Finset.sum_le_sum fun i _ ↦ weightMin_le w i
  · calc
      ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), w i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i ↦ v i ≠ 0), weightMax w :=
              Finset.sum_le_sum fun i _ ↦ le_weightMax w i
      _ = weightMax w * ((Finset.univ.filter (fun i ↦ v i ≠ 0)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The minimum directional cost `d_{\bm w}^{\mathrm{S}}` among nontrivial pure-`X` or pure-`Z`
stabilizers of `Q`. -/
noncomputable def directionalStabilizerMinDistance {mX mZ ι : Type*} [Fintype ι] [Fintype mX]
    [Fintype mZ] (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) (w : ι → ℝ) : ℝ :=
  sInf (directionalCost w '' Q.nontrivialStabilizerSet)

/-- The minimum directional cost `d_{\bm w}^{\mathrm{L}}` among nontrivial pure-`X` or pure-`Z`
logical operators of `Q`. -/
noncomputable def directionalLogicalMinDistance {mX mZ ι : Type*} [Fintype ι] [Fintype mX]
    [Fintype mZ] (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) (w : ι → ℝ) : ℝ :=
  sInf (directionalCost w '' Q.nontrivialLogicalSet)

/-- **Comparison with Hamming distance**: for nonnegative per-qubit weights `w`, both the
directional stabilizer minimum distance `d_{\bm w}^{\mathrm{S}}` and directional logical minimum
distance `d_{\bm w}^{\mathrm{L}}` are sandwiched between `w_{\min}` and `w_{\max}` multiples of
the corresponding Hamming distances `d_{\mathrm{S}}` and `d`. -/
theorem directional_vs_hamming_distance {mX mZ ι : Type*} [Fintype ι] [Nonempty ι]
    [Fintype mX] [Fintype mZ] (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ((Q.xStabilizer ≠ ⊥ ∨ Q.zStabilizer ≠ ⊥) →
      weightMin w * (Q.stabilizerMinDistance : ℝ) ≤ directionalStabilizerMinDistance Q w ∧
        directionalStabilizerMinDistance Q w ≤ weightMax w * (Q.stabilizerMinDistance : ℝ)) ∧
    (0 < Q.logicalDim →
      weightMin w * (Q.minDistance : ℝ) ≤ directionalLogicalMinDistance Q w ∧
        directionalLogicalMinDistance Q w ≤ weightMax w * (Q.minDistance : ℝ)) := by
  constructor
  · intro hstab
    have hneS : (directionalCost w '' Q.nontrivialStabilizerSet).Nonempty :=
      (Q.nontrivialStabilizerSet_nonempty_iff.mpr hstab).image _
    have hbddS : BddBelow (directionalCost w '' Q.nontrivialStabilizerSet) :=
      (Set.toFinite _).bddBelow
    constructor
    · refine le_csInf hneS ?_
      rintro _ ⟨v, hv, rfl⟩
      have hmin_le : (Q.stabilizerMinDistance : ℝ) ≤ (hammingNorm v : ℝ) :=
        Nat.cast_le.mpr (Q.stabilizerMinDistance_le hv)
      calc
        weightMin w * (Q.stabilizerMinDistance : ℝ)
            ≤ weightMin w * (hammingNorm v : ℝ) :=
                mul_le_mul_of_nonneg_left hmin_le (weightMin_nonneg hw)
        _ ≤ directionalCost w v :=
              (weightMin_mul_hammingNorm_le_and_le_weightMax w v).1
    · obtain ⟨v, hv, hwt⟩ := Q.exists_hammingNorm_eq_stabilizerMinDistance hstab
      calc
        directionalStabilizerMinDistance Q w
            ≤ directionalCost w v := csInf_le hbddS ⟨v, hv, rfl⟩
        _ ≤ weightMax w * (hammingNorm v : ℝ) :=
              (weightMin_mul_hammingNorm_le_and_le_weightMax w v).2
        _ = weightMax w * (Q.stabilizerMinDistance : ℝ) := by rw [hwt]
  · intro hdim
    have hneL : (directionalCost w '' Q.nontrivialLogicalSet).Nonempty :=
      (Q.nontrivialLogicalSet_nonempty_of_logicalDim_pos hdim).image _
    have hbddL : BddBelow (directionalCost w '' Q.nontrivialLogicalSet) :=
      (Set.toFinite _).bddBelow
    constructor
    · refine le_csInf hneL ?_
      rintro _ ⟨v, hv, rfl⟩
      have hmin_le : (Q.minDistance : ℝ) ≤ (hammingNorm v : ℝ) :=
        Nat.cast_le.mpr (Q.minDistance_le hv)
      calc
        weightMin w * (Q.minDistance : ℝ)
            ≤ weightMin w * (hammingNorm v : ℝ) :=
                mul_le_mul_of_nonneg_left hmin_le (weightMin_nonneg hw)
        _ ≤ directionalCost w v :=
              (weightMin_mul_hammingNorm_le_and_le_weightMax w v).1
    · obtain ⟨v, hv, hwt⟩ := Q.exists_hammingNorm_eq_minDistance hdim
      calc
        directionalLogicalMinDistance Q w
            ≤ directionalCost w v := csInf_le hbddL ⟨v, hv, rfl⟩
        _ ≤ weightMax w * (hammingNorm v : ℝ) :=
              (weightMin_mul_hammingNorm_le_and_le_weightMax w v).2
        _ = weightMax w * (Q.minDistance : ℝ) := by rw [hwt]

end DistanceComparison

/-! ### 5. Directionality-induced degeneracy bound -/

section DirectionalityDegeneracy

variable {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)

/-- The worst-case directional concentration factor
`f = \sup_{e₀} |\mathcal{D}_\delta(e₀)| / |\mathcal{D}_X(e₀)|` of a family of admissible
degeneracy-class subsets `admissible e₀ : Set (DegeneracyClassX Q e₀)`. -/
noncomputable def concentrationFactor
    (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀)) : ℝ :=
  sSup (Set.range fun e₀ : ι → ZMod 2 ↦
    (Nat.card (admissible e₀) : ℝ) / (Nat.card (DegeneracyClassX Q e₀) : ℝ))

private lemma ratio_nonneg (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀))
    (e₀ : ι → ZMod 2) :
    0 ≤ (Nat.card (admissible e₀) : ℝ) / (Nat.card (DegeneracyClassX Q e₀) : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma ratio_le_one (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀))
    (e₀ : ι → ZMod 2) :
    (Nat.card (admissible e₀) : ℝ) / (Nat.card (DegeneracyClassX Q e₀) : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < (Nat.card (DegeneracyClassX Q e₀) : ℝ) := by
    rw [card_degeneracyClassX Q e₀]
    positivity
  rw [div_le_one hpos]
  exact Nat.cast_le.mpr (Finite.card_subtype_le _)

/-- The worst-case concentration factor is nonnegative. -/
theorem concentrationFactor_nonneg
    (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀)) :
    0 ≤ concentrationFactor Q admissible := by
  have hbdd : BddAbove (Set.range fun e₀ : ι → ZMod 2 ↦
      (Nat.card (admissible e₀) : ℝ) / (Nat.card (DegeneracyClassX Q e₀) : ℝ)) :=
    (Set.finite_range _).bddAbove
  exact (ratio_nonneg Q admissible 0).trans (le_csSup hbdd ⟨0, rfl⟩)

/-- Since directional filtering only removes degeneracy classes, `concentrationFactor ≤ 1`. -/
theorem concentrationFactor_le_one
    (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀)) :
    concentrationFactor Q admissible ≤ 1 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨e₀, rfl⟩
  exact ratio_le_one Q admissible e₀

/-- When all classes are admissible (`admissible = fun _ ↦ Set.univ`), `concentrationFactor = 1`. -/
theorem concentrationFactor_univ :
    concentrationFactor Q (fun _ ↦ Set.univ) = 1 := by
  apply le_antisymm (concentrationFactor_le_one Q _)
  have hbdd : BddAbove (Set.range fun e₀ : ι → ZMod 2 ↦
      (Nat.card (Set.univ : Set (DegeneracyClassX Q e₀)) : ℝ) /
        (Nat.card (DegeneracyClassX Q e₀) : ℝ)) :=
    (Set.finite_range _).bddAbove
  have h1 :
      (Nat.card (Set.univ : Set (DegeneracyClassX Q 0)) : ℝ) /
        (Nat.card (DegeneracyClassX Q 0) : ℝ) = 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ]
    have hpos : (Nat.card (DegeneracyClassX Q 0) : ℝ) ≠ 0 := by
      rw [card_degeneracyClassX Q 0]
      positivity
    exact div_self hpos
  exact h1 ▸ le_csSup hbdd ⟨0, rfl⟩

/-- **Directionality-induced degeneracy bound**: for every representative `e₀`, the number of
admissible degeneracy classes satisfies `|\mathcal{D}_\delta(e₀)| ≤ 2^k f`, and when
`0 < Q.logicalDim` the CSS quantum Singleton bound further gives
`2^k f ≤ 2^{n - 2 d_{\min} + 2} f`. -/
theorem directionality_induced_degeneracy_bound
    (admissible : ∀ e₀ : ι → ZMod 2, Set (DegeneracyClassX Q e₀))
    (e₀ : ι → ZMod 2) :
    (Nat.card (admissible e₀) : ℝ) ≤
        (2 : ℝ) ^ Q.logicalDim * concentrationFactor Q admissible ∧
      (0 < Q.logicalDim →
        (2 : ℝ) ^ Q.logicalDim * concentrationFactor Q admissible ≤
          (2 : ℝ) ^ ((Fintype.card ι : ℤ) - 2 * Q.minDistance + 2) *
            concentrationFactor Q admissible) := by
  have hbdd : BddAbove (Set.range fun e : ι → ZMod 2 ↦
      (Nat.card (admissible e) : ℝ) / (Nat.card (DegeneracyClassX Q e) : ℝ)) :=
    (Set.finite_range _).bddAbove
  have hcard : (Nat.card (DegeneracyClassX Q e₀) : ℝ) = (2 : ℝ) ^ Q.logicalDim := by
    rw [card_degeneracyClassX Q e₀, Nat.cast_pow, Nat.cast_ofNat]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Q.logicalDim := by positivity
  have hratio :
      (Nat.card (admissible e₀) : ℝ) / (2 : ℝ) ^ Q.logicalDim ≤
        concentrationFactor Q admissible := by
    rw [← hcard]
    exact le_csSup hbdd ⟨e₀, rfl⟩
  refine ⟨(div_le_iff₀' hpos).mp hratio, fun hdim ↦ ?_⟩
  exact mul_le_mul_of_nonneg_right (Q.quantumSingletonBound_two_pow hdim)
    (concentrationFactor_nonneg Q admissible)

end DirectionalityDegeneracy

end Papers.arxiv_2601_07240
