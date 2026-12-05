module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umesh Vangapally, Wenhan Wu, Chen Chen,
   Zhishuai Guo, "Communication-Efficient Federated AUC Maximization with Cyclic Client
   Participation", arXiv:2601.01649, https://arxiv.org/abs/2601.01649. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01649.PairwiseVariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Theorems for OSFP and CyCp-FedX (Theorems 2 and 3)

This module proves the main nonconvex and Polyak–Łojasiewicz convergence guarantees for federated
pairwise AUC maximization under cyclic client participation:

* **Theorem 2 (`thm:fed_pairwise`, `main.tex:1031-1043, 1877-2045`)**: single-stage Algorithm 3
  (OSFP) convergence for both general partial-group participation `1 ≤ M ≤ G₀` (with explicit
  without-replacement client-sampling variance) and full-group participation `M = G₀`, achieving
  `O(1 / (M ε⁴))` iteration complexity (linear speedup in `M`) and `O(K / ε³)` communication
  complexity.
* **Theorem 3 (`thm:pairwise_PL`, `main.tex:1048-1052, 2049-2089`)**: multi-stage Algorithm 4
  (CyCp-FedX) under a trajectory `μ`-PL condition (`SatisfiesPLOn`), achieving `Õ(1 / (μ² M ε))`
  iteration complexity and `Õ(K / (μ^{3/2} ε^{1/2}))` communication complexity.

## Main definitions

* `Papers.arxiv_2601_01649.pairwiseSmoothConst`: derived global smoothness modulus
  `L_F = 4 L_ψ C_h² + 2 C_ψ L_h` of `F`.

## Main results

* `Papers.arxiv_2601_01649.osfp_convergence_general`: general Theorem 2 bound for all
  `1 ≤ M ≤ G₀`.
* `Papers.arxiv_2601_01649.osfp_convergence_fullGroup`: sharp Theorem 2 bound under `M = G₀`.
* `Papers.arxiv_2601_01649.osfp_iteration_communication_complexity`: Remark corollary giving
  `O(1 / (M ε⁴))` iterations and `O(K / ε³)` communications.
* `Papers.arxiv_2601_01649.cycpPairwise_pl_convergence`: Theorem 3 multi-stage PL convergence.
* `Papers.arxiv_2601_01649.cycpPairwise_pl_stage_count_suffices`: logarithmic stage count
  sufficiency for Theorem 3.
* `Papers.arxiv_2601_01649.cycpPairwise_pl_iteration_complexity`: `Õ(1 / (μ² M ε))` total
  iteration complexity bound.
* `Papers.arxiv_2601_01649.cycpPairwise_pl_communication_complexity`: `Õ(K / (μ^{3/2} ε^{1/2}))`
  total communication complexity bound.
-/

public section

namespace Papers.arxiv_2601_01649

open scoped BigOperators RealInnerProductSpace
open Cslib.Probability.PMF

section PairwiseEpochHelpers

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- Derived global smoothness constant `L_F = 4 L_ψ C_h² + 2 C_ψ L_h` of `F` under
Assumption 2(i)–(ii). -/
def pairwiseSmoothConst (Lψ Lh : NNReal) (Cψ Ch : ℝ) : ℝ :=
  4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ)

/-- Formula for `pairwiseSmoothConst`. -/
theorem pairwiseSmoothConst_eq (Lψ Lh : NNReal) (Cψ Ch : ℝ) :
    pairwiseSmoothConst Lψ Lh Cψ Ch = 4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ) := by rfl

/-- Nonnegativity of `pairwiseSmoothConst` when `0 ≤ C_ψ`. -/
theorem pairwiseSmoothConst_nonneg {Lψ Lh : NNReal} {Cψ Ch : ℝ} (hCψ : 0 ≤ Cψ) :
    0 ≤ pairwiseSmoothConst Lψ Lh Cψ Ch := by
  rw [pairwiseSmoothConst_eq]
  have h1 : 0 ≤ 4 * (Lψ : ℝ) * Ch ^ 2 := by positivity
  have h2 : 0 ≤ 2 * Cψ * (Lh : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hCψ) Lh.coe_nonneg
  linarith

/-- Model iterate used to generate the passive score buffer at epoch `e` and slot `s`
(`w₀` at `e = 0`, and client iterate at epoch `e - 1` when `e ≥ 1`). -/
private noncomputable def osfpPassiveModel (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (s : OsfpSlot P.K P.M I) : W :=
  if h0 : e.1 = 0 then w₀
  else P.osfpClientIter η ω w₀ ⟨e.1 - 1, by omega⟩ s

/-- Actual stochastic gradient vector computed at epoch `e` and slot `slot`. -/
private noncomputable def osfpSlotGrad (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (slot : OsfpSlot P.K P.M I) : W :=
  let st := P.osfpEpochState η ω w₀ e.1
  let ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  let m := subsetEnum (ωCurr.S slot.1) slot.2.1
  let wt := P.osfpClientIter η ω w₀ e slot
  P.G1Score wt (ωCurr.z₁ slot.1 m slot.2.2) (st.2.2 (ωCurr.π₁ slot)) +
  P.G2Score (st.2.1 (ωCurr.π₂ slot)) wt (ωCurr.z₂ slot.1 m slot.2.2)

/-- Delayed anchor slot gradient evaluated at `wRef_e = osfpRefModel`. -/
private noncomputable def osfpAnchorSlotGrad (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (slot : OsfpSlot P.K P.M I) : W :=
  let ωPrev := ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩
  let ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  let wRef := P.osfpRefModel η ω w₀ e
  let m := subsetEnum (ωCurr.S slot.1) slot.2.1
  let p1 := ωCurr.π₁ slot
  let p2 := ωCurr.π₂ slot
  P.G1 wRef (ωCurr.z₁ slot.1 m slot.2.2) wRef
      (ωPrev.z₂ p1.1 (subsetEnum (ωPrev.S p1.1) p1.2.1) p1.2.2) +
  P.G2 wRef (ωPrev.z₁ p2.1 (subsetEnum (ωPrev.S p2.1) p2.2.1) p2.2.2) wRef
      (ωCurr.z₂ slot.1 m slot.2.2)

/-- Slot-averaged actual epoch gradient `Gbar_e`. -/
private noncomputable def osfpEpochGrad (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) : W :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
    ∑ slot : OsfpSlot P.K P.M I, osfpSlotGrad P η ω w₀ e slot

/-- Average squared client drift `D_e` during epoch `e`. -/
private noncomputable def osfpDrift (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) : ℝ :=
  (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
    ‖P.osfpClientIter η ω w₀ e slot - P.osfpEpochIter η ω w₀ e.1‖ ^ 2

/-- Squared epoch displacement `S_e = ‖w^{e+1} - w^e‖²`. -/
private noncomputable def osfpStep (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) : ℝ :=
  ‖P.osfpEpochIter η ω w₀ (e.1 + 1) - P.osfpEpochIter η ω w₀ e.1‖ ^ 2

/-- Previous-epoch client drift (`0` at `e = 0`, else `osfpDrift (e - 1)`). -/
private noncomputable def osfpPrevDrift (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) : ℝ :=
  if h0 : e.1 = 0 then 0 else osfpDrift P η ω w₀ ⟨e.1 - 1, by omega⟩

/-- Previous-epoch squared step (`0` at `e = 0`, else `osfpStep (e - 1)`). -/
private noncomputable def osfpPrevStep (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) : ℝ :=
  if h0 : e.1 = 0 then 0 else osfpStep P η ω w₀ ⟨e.1 - 1, by omega⟩

/-- Exact identification of passive buffer scores at epoch `e` with `osfpPassiveModel`. -/
private theorem osfp_buffers_eq_passiveModel (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (s : OsfpSlot P.K P.M I) :
    let st := P.osfpEpochState η ω w₀ e.1
    let ωPrev := ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩
    let wPas := osfpPassiveModel P η ω w₀ e s
    let m := subsetEnum (ωPrev.S s.1) s.2.1
    st.2.1 s = P.h wPas (ωPrev.z₁ s.1 m s.2.2) ∧
    st.2.2 s = P.h wPas (ωPrev.z₂ s.1 m s.2.2) := by
  dsimp only
  by_cases h0 : e.1 = 0
  · simp only [osfpPassiveModel, h0, ↓reduceDIte, P.osfpEpochState_zero]
    exact P.osfpInitBuffers_eq (ω 0) w₀ s
  · set q : ℕ := e.1 - 1
    have hqE : q < E := by omega
    have heq : e.1 = q + 1 := by omega
    have hfin : (⟨e.1, Nat.lt_succ_of_lt e.2⟩ : Fin (E + 1)) =
        ⟨q + 1, Nat.succ_lt_succ hqE⟩ := Fin.ext heq
    have hbuf : P.osfpEpochState η ω w₀ e.1 = P.osfpEpochState η ω w₀ (q + 1) := by rw [heq]
    rw [hbuf, P.osfpEpochState_succ_of_lt η ω w₀ hqE]
    simp only [osfpPassiveModel, h0, ↓reduceDIte, hfin]
    have hpair := P.osfpEpochBuffers_eq η (ω ⟨q + 1, Nat.succ_lt_succ hqE⟩)
      (P.osfpEpochState η ω w₀ q).2.1 (P.osfpEpochState η ω w₀ q).2.2
      (P.osfpEpochState η ω w₀ q).1 s
    simpa only [P.osfpClientIter_eq] using hpair

/-- Rewriting `osfpSlotGrad` via `P.G1` and `P.G2` using `osfpPassiveModel`. -/
private theorem osfpSlotGrad_eq_G1_G2 (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W)
    (e : Fin E) (slot : OsfpSlot P.K P.M I) :
    let ωPrev := ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩
    let ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
    let m := subsetEnum (ωCurr.S slot.1) slot.2.1
    let p1 := ωCurr.π₁ slot
    let p2 := ωCurr.π₂ slot
    let wt := P.osfpClientIter η ω w₀ e slot
    osfpSlotGrad P η ω w₀ e slot =
      P.G1 wt (ωCurr.z₁ slot.1 m slot.2.2) (osfpPassiveModel P η ω w₀ e p1)
          (ωPrev.z₂ p1.1 (subsetEnum (ωPrev.S p1.1) p1.2.1) p1.2.2) +
      P.G2 (osfpPassiveModel P η ω w₀ e p2)
          (ωPrev.z₁ p2.1 (subsetEnum (ωPrev.S p2.1) p2.2.1) p2.2.2)
          wt (ωCurr.z₂ slot.1 m slot.2.2) := by
  dsimp only [osfpSlotGrad]
  set ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  have h1 := (osfp_buffers_eq_passiveModel P η ω w₀ e (ωCurr.π₁ slot)).2
  have h2 := (osfp_buffers_eq_passiveModel P η ω w₀ e (ωCurr.π₂ slot)).1
  rw [h1, h2, P.G1_eq, P.G2_eq]

/-- Exact epoch displacement identity `w^{e+1} - w^e = -(η K I) • Gbar_e`. -/
private theorem osfpEpochIter_succ_sub (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hI : 1 ≤ I)
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    P.osfpEpochIter η ω w₀ (e.1 + 1) - P.osfpEpochIter η ω w₀ e.1 =
      -(η * (P.K : ℝ) * (I : ℝ)) • osfpEpochGrad P η ω w₀ e := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  rw [P.osfpEpochIter_eq, P.osfpEpochIter_eq, P.osfpEpochState_succ_of_lt η ω w₀ e.2]
  dsimp only
  rw [P.osfpGroupPrefix_sub η hM1 _ _ _ _ P.K le_rfl]
  simp only [Fin.is_lt, ↓reduceIte, osfpEpochGrad, smul_smul, sum_osfpSlot_eq]
  congr 1
  · field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  · simp only [osfpSlotGrad, P.osfpClientIter_eq]

/-- Exact equality `n⁻¹ • ∑ slot, osfpAnchorSlotGrad ... = osfpAnchorGrad`. -/
private theorem avg_osfpAnchorSlotGrad_eq (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) •
      ∑ slot : OsfpSlot P.K P.M I, osfpAnchorSlotGrad P η ω w₀ e slot =
      P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩) (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩)
        (P.osfpRefModel η ω w₀ e) := by
  simp only [osfpAnchorSlotGrad, Finset.sum_add_distrib, smul_add, P.osfpAnchorGrad_eq,
    P.osfpAnchorG1_eq, P.osfpAnchorG2_eq]

/-- Squared distance from `w^e` to `wRef_e` equals `osfpPrevStep`. -/
private theorem norm_epochIter_sub_ref_sq (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    ‖P.osfpEpochIter η ω w₀ e.1 - P.osfpRefModel η ω w₀ e‖ ^ 2 = osfpPrevStep P η ω w₀ e := by
  simp only [osfpPrevStep, P.osfpRefModel_eq]
  by_cases h0 : e.1 = 0
  · simp only [h0, ↓reduceDIte, Nat.zero_sub, sub_self, norm_zero, sq, mul_zero]
  · simp only [h0, ↓reduceDIte, osfpStep]
    have hsucc : e.1 - 1 + 1 = e.1 := by omega
    rw [hsucc]

/-- Passive-model drift relative to `wRef_e` equals `osfpPrevDrift`. -/
private theorem avg_passiveModel_sub_ref_sq (P : FederatedPairwiseObj W Z) (η : ℝ) {E I : ℕ}
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ s : OsfpSlot P.K P.M I,
      ‖osfpPassiveModel P η ω w₀ e s - P.osfpRefModel η ω w₀ e‖ ^ 2 =
      osfpPrevDrift P η ω w₀ e := by
  simp only [osfpPrevDrift, P.osfpRefModel_eq]
  by_cases h0 : e.1 = 0
  · simp only [osfpPassiveModel, h0, ↓reduceDIte, Nat.zero_sub, P.osfpEpochIter_eq,
      P.osfpEpochState_zero, sub_self, norm_zero, sq, mul_zero, Finset.sum_const_zero]
  · simp only [osfpPassiveModel, h0, ↓reduceDIte, osfpDrift]

/-- Shifted-index sum inequality `∑ e : Fin E, (if e.1 = 0 then 0 else f (e - 1)) ≤ ∑ e, f e`
for nonnegative `f`. -/
private theorem sum_prev_le_sum {E : ℕ} (f : Fin E → ℝ) (hf : ∀ e, 0 ≤ f e) :
    ∑ e : Fin E, (if _h0 : e.1 = 0 then (0 : ℝ) else f ⟨e.1 - 1, by omega⟩) ≤
      ∑ e : Fin E, f e := by
  by_cases hE0 : E = 0
  · subst hE0; simp only [Finset.univ_eq_empty, Finset.sum_empty, le_rfl]
  · have hpos : 0 < E := Nat.pos_of_ne_zero hE0
    let s : Finset (Fin E) := Finset.univ.filter (fun e : Fin E => e.1 ≠ 0)
    have hlhs : ∑ e : Fin E, (if h0 : e.1 = 0 then (0 : ℝ) else f ⟨e.1 - 1, by omega⟩) =
        ∑ e ∈ s, f ⟨e.1 - 1, by omega⟩ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h0 : e.1 = 0
      · simp only [h0, ne_eq, not_true_eq_false, ↓reduceDIte, ↓reduceIte]
      · simp only [h0, ne_eq, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
    rw [hlhs]
    let g : Fin E → Fin E := fun e => if h0 : e.1 = 0 then ⟨0, hpos⟩ else ⟨e.1 - 1, by omega⟩
    have hinj : Set.InjOn g s := fun e₁ he₁ e₂ he₂ heq => by
      have h1 : e₁.1 ≠ 0 := (Finset.mem_filter.mp he₁).2
      have h2 : e₂.1 ≠ 0 := (Finset.mem_filter.mp he₂).2
      simp only [g, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      exact Fin.ext (by omega)
    have hEq : ∑ e ∈ s, f ⟨e.1 - 1, by omega⟩ = ∑ y ∈ s.image g, f y := by
      rw [Finset.sum_image (fun e₁ he₁ e₂ he₂ h => hinj he₁ he₂ h)]
      refine Finset.sum_congr rfl fun e he => ?_
      have h1 : e.1 ≠ 0 := (Finset.mem_filter.mp he).2
      simp only [g, h1, ↓reduceDIte]
    rw [hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => hf e

/-- Pointwise weighted Cauchy-Schwarz inequality `(x a + y b + y c)² ≤ (x + 2y)² (a² + b²/2 + c²/2)`
for `x, y ≥ 0`. -/
private theorem sq_lin3_le {x y a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * a + y * b + y * c) ^ 2 ≤ (x + 2 * y) ^ 2 * (a ^ 2 + b ^ 2 / 2 + c ^ 2 / 2) := by
  have h1 : 0 ≤ x * y * (a - b) ^ 2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)
  have h2 : 0 ≤ x * y * (a - c) ^ 2 := mul_nonneg (mul_nonneg hx hy) (sq_nonneg _)
  have h3 : 0 ≤ y ^ 2 * (b - c) ^ 2 := mul_nonneg (sq_nonneg y) (sq_nonneg _)
  have h4 : 0 ≤ 2 * x * y * a ^ 2 := by positivity
  have h5 : 0 ≤ 4 * y ^ 2 * a ^ 2 := by positivity
  have h6 : 0 ≤ (x ^ 2 / 2 + x * y) * (b ^ 2 + c ^ 2) := by positivity
  linarith

/-- Slot-averaged squared deviation between actual stochastic gradients and delayed anchor gradients
at epoch `e`. -/
private theorem osfp_slotGrad_sub_anchor_sq_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    let n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
    let LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
    n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
      ‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 ≤
      LF ^ 2 * (2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e +
        osfpPrevDrift P η ω w₀ e) := by
  intro n LF
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hnpos : 0 < n := by positivity
  set ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  set wRef := P.osfpRefModel η ω w₀ e
  have hpt : ∀ slot : OsfpSlot P.K P.M I,
      ‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 ≤
      LF ^ 2 * (‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2 +
        ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₁ slot) - wRef‖ ^ 2 / 2 +
        ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₂ slot) - wRef‖ ^ 2 / 2) := fun slot => by
    rw [osfpSlotGrad_eq_G1_G2]
    dsimp only [osfpAnchorSlotGrad]
    set wt := P.osfpClientIter η ω w₀ e slot
    set wp1 := osfpPassiveModel P η ω w₀ e (ωCurr.π₁ slot)
    set wp2 := osfpPassiveModel P η ω w₀ e (ωCurr.π₂ slot)
    set z1a := ωCurr.z₁ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
    set z2a := ωCurr.z₂ slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) slot.2.2
    set ωPrev := ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩
    set z2p := ωPrev.z₂ (ωCurr.π₁ slot).1
      (subsetEnum (ωPrev.S (ωCurr.π₁ slot).1) (ωCurr.π₁ slot).2.1) (ωCurr.π₁ slot).2.2
    set z1p := ωPrev.z₁ (ωCurr.π₂ slot).1
      (subsetEnum (ωPrev.S (ωCurr.π₂ slot).1) (ωCurr.π₂ slot).2.1) (ωCurr.π₂ slot).2.2
    have h1 := hA.G1_lip z1a z2p wt wRef wp1 wRef
    have h2 := hA.G2_lip z1p z2a wp2 wRef wt wRef
    have htri : ‖(P.G1 wt z1a wp1 z2p + P.G2 wp2 z1p wt z2a) -
        (P.G1 wRef z1a wRef z2p + P.G2 wRef z1p wRef z2a)‖ ≤
        (2 * pairwiseCompLip Lψ Lh Cψ Ch) * ‖wt - wRef‖ +
        ((Lψ : ℝ) * Ch ^ 2) * ‖wp1 - wRef‖ + ((Lψ : ℝ) * Ch ^ 2) * ‖wp2 - wRef‖ := by
      have hre : ∀ a b c d : W, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by abel
      rw [hre]
      exact le_trans (norm_add_le _ _) (by linarith)
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    rw [← sq, ← sq] at hsq
    have hlin := sq_lin3_le (x := 2 * pairwiseCompLip Lψ Lh Cψ Ch) (y := (Lψ : ℝ) * Ch ^ 2)
      (a := ‖wt - wRef‖) (b := ‖wp1 - wRef‖) (c := ‖wp2 - wRef‖)
      (mul_nonneg (by norm_num) (pairwiseCompLip_nonneg hA.hCψ_nonneg)) (by positivity)
    have hLF : 2 * pairwiseCompLip Lψ Lh Cψ Ch + 2 * ((Lψ : ℝ) * Ch ^ 2) = LF := by
      simp only [LF, pairwiseSmoothConst_eq, pairwiseCompLip_eq]; ring
    rw [hLF] at hlin
    exact le_trans hsq hlin
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun slot _ => hpt slot) (inv_nonneg.mpr hnpos.le)
  have hbij1 : ∑ slot : OsfpSlot P.K P.M I,
        ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₁ slot) - wRef‖ ^ 2 / 2 =
      (∑ s : OsfpSlot P.K P.M I, ‖osfpPassiveModel P η ω w₀ e s - wRef‖ ^ 2) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    exact Equiv.sum_comp ωCurr.π₁ (fun s => ‖osfpPassiveModel P η ω w₀ e s - wRef‖ ^ 2)
  have hbij2 : ∑ slot : OsfpSlot P.K P.M I,
        ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₂ slot) - wRef‖ ^ 2 / 2 =
      (∑ s : OsfpSlot P.K P.M I, ‖osfpPassiveModel P η ω w₀ e s - wRef‖ ^ 2) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    exact Equiv.sum_comp ωCurr.π₂ (fun s => ‖osfpPassiveModel P η ω w₀ e s - wRef‖ ^ 2)
  have hact : n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2 ≤
      2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e := by
    have hpt2 : ∀ slot : OsfpSlot P.K P.M I,
        ‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2 ≤
          2 * ‖P.osfpClientIter η ω w₀ e slot - P.osfpEpochIter η ω w₀ e.1‖ ^ 2 +
          2 * osfpPrevStep P η ω w₀ e := fun slot => by
      have hsp : P.osfpClientIter η ω w₀ e slot - wRef =
          (P.osfpClientIter η ω w₀ e slot - P.osfpEpochIter η ω w₀ e.1) +
          (P.osfpEpochIter η ω w₀ e.1 - wRef) := by abel
      rw [hsp, ← norm_epochIter_sub_ref_sq P η ω w₀ e]
      exact norm_add_sq_le_two_mul _ _
    calc n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2
        ≤ n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
            (2 * ‖P.osfpClientIter η ω w₀ e slot - P.osfpEpochIter η ω w₀ e.1‖ ^ 2 +
              2 * osfpPrevStep P η ω w₀ e) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun slot _ => hpt2 slot)
            (inv_nonneg.mpr hnpos.le)
      _ = 2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, card_osfpSlot_real, osfpDrift, n]
          field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  have hrhs : n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
        LF ^ 2 * (‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2 +
          ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₁ slot) - wRef‖ ^ 2 / 2 +
          ‖osfpPassiveModel P η ω w₀ e (ωCurr.π₂ slot) - wRef‖ ^ 2 / 2) =
      LF ^ 2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖P.osfpClientIter η ω w₀ e slot - wRef‖ ^ 2 +
        osfpPrevDrift P η ω w₀ e) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, hbij1, hbij2,
      ← avg_passiveModel_sub_ref_sq P η ω w₀ e]
    ring
  rw [hrhs] at hsum
  exact le_trans hsum (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg LF))

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] in
/-- Total OSFP slot count `K * M * I` is strictly positive. -/
private theorem osfp_slot_count_pos {P : FederatedPairwiseObj W Z} {I : ℕ}
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) (hI : 1 ≤ I) :
    (0 : ℝ) < (P.K : ℝ) * (P.M : ℝ) * (I : ℝ) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  positivity

/-- Epoch-average squared deviation between `Gbar_e` and `G0_e`. -/
private theorem osfp_epochGrad_sub_anchor_sq_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    ‖osfpEpochGrad P η ω w₀ e -
        P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩) (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩)
          (P.osfpRefModel η ω w₀ e)‖ ^ 2 ≤
      (pairwiseSmoothConst Lψ Lh Cψ Ch) ^ 2 *
        (2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e + osfpPrevDrift P η ω w₀ e) := by
  set n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
  have hnpos : 0 < n := osfp_slot_count_pos hA.hK hA.hM1 hI
  rw [← avg_osfpAnchorSlotGrad_eq P η ω w₀ e, osfpEpochGrad, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le), mul_pow]
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (OsfpSlot P.K P.M I))
    (fun slot => osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot)
  rw [Finset.card_univ, card_osfpSlot_real] at hcs
  have hle : (n⁻¹) ^ 2 * ‖∑ slot : OsfpSlot P.K P.M I,
        (osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot)‖ ^ 2 ≤
      n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
        ‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 := by
    calc (n⁻¹) ^ 2 * ‖∑ slot : OsfpSlot P.K P.M I, _‖ ^ 2
        ≤ (n⁻¹) ^ 2 * (n * ∑ slot : OsfpSlot P.K P.M I, _) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, _ := by field_simp [hnpos.ne']
  exact le_trans hle (osfp_slotGrad_sub_anchor_sq_le hA η hI ω w₀ e)

/-- Conditioning an epoch-`e` functional depending on `(ω_e, ω_{e+1}, wRef_e)` on the prior
trajectory, integrating out the independent pair `(ω_e, ω_{e+1})`. -/
private theorem osfp_epoch_cond_pair {P : FederatedPairwiseObj W Z} (hMG : P.M ≤ P.G₀)
    (η : ℝ) {E I : ℕ} (w₀ : W) (e : Fin E)
    (g : OsfpEpochSample P.K P.G₀ P.M I Z → OsfpEpochSample P.K P.G₀ P.M I Z → W → ℝ) :
    pmfExp (P.osfpStageNoisePMF E I hMG) (fun ω =>
      g (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩) (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩)
        (P.osfpRefModel η ω w₀ e)) =
    pmfExp (P.osfpStageNoisePMF E I hMG) (fun ω =>
      pmfExp (P.osfpEpochDist I hMG) fun x =>
        pmfExp (P.osfpEpochDist I hMG) fun y => g x y (P.osfpRefModel η ω w₀ e)) := by
  rw [P.osfpStageNoisePMF_eq]
  let i : Fin (E + 1) := ⟨e.1, Nat.lt_succ_of_lt e.2⟩
  let j : Fin (E + 1) := ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  have hij : i ≠ j := fun h => by
    have hv : e.1 = e.1 + 1 := congrArg Fin.val h
    omega
  rw [pmfExp_pi_cond_update_pair (fun _ : Fin (E + 1) => P.osfpEpochDist I hMG) i j]
  refine congrArg (pmfExp _) (funext fun ω =>
    congrArg (pmfExp _) (funext fun x => congrArg (pmfExp _) (funext fun y => ?_)))
  rw [osfpRefModel_update_pair η ω w₀ e x y, Function.update_of_ne hij,
    Function.update_self, Function.update_self]

/-- Martingale zero-expectation identity for the delayed anchor error at epoch `e`. -/
private theorem osfp_epoch_martingale_eq_zero {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (w₀ : W) (e : Fin E) :
    pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
      ⟪gradient P.globalObj (P.osfpRefModel η ω w₀ e),
        P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
            (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e) -
          gradient P.globalObj (P.osfpRefModel η ω w₀ e)⟫) = 0 := by
  rw [osfp_epoch_cond_pair hA.hMG η w₀ e
    (fun x y w => ⟪gradient P.globalObj w, P.osfpAnchorGrad x y w - gradient P.globalObj w⟫)]
  have hinner : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z,
      pmfExp (P.osfpEpochDist I hA.hMG) (fun x =>
        pmfExp (P.osfpEpochDist I hA.hMG) (fun y =>
          ⟪gradient P.globalObj (P.osfpRefModel η ω w₀ e),
            P.osfpAnchorGrad x y (P.osfpRefModel η ω w₀ e) -
              gradient P.globalObj (P.osfpRefModel η ω w₀ e)⟫)) = 0 := fun ω => by
    simp_rw [← inner_pmfExpVec_right]
    simp only [pmfExpVec_sub, pmfExpVec_const,
      osfp_anchorGrad_unbiased hA hI (P.osfpRefModel η ω w₀ e), sub_self, inner_zero_right]
  simp_rw [hinner]
  exact pmfExp_const _ 0

/-- Expected squared anchor error at epoch `e` bounded by a deterministic variance bound `V`. -/
private theorem osfp_epoch_anchor_var_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D V : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (η : ℝ) {E I : ℕ}
    (w₀ : W) (e : Fin E)
    (hV : ∀ w : W, pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorGrad ωPrev ωCurr w - gradient P.globalObj w‖ ^ 2)) ≤ V) :
    pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
      ‖P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
          (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e) -
        gradient P.globalObj (P.osfpRefModel η ω w₀ e)‖ ^ 2) ≤ V := by
  rw [osfp_epoch_cond_pair hA.hMG η w₀ e
    (fun x y w => ‖P.osfpAnchorGrad x y w - gradient P.globalObj w‖ ^ 2)]
  exact (pmfExp_mono _ fun ω => hV (P.osfpRefModel η ω w₀ e)).trans_eq (pmfExp_const _ V)

/-- Expected slot-averaged variance of anchor slot gradients relative to client gradients
is `≤ 4 σ²`. -/
private theorem osfp_epoch_slot_var_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (η : ℝ) {E I : ℕ}
    (hI : 1 ≤ I) (w₀ : W) (e : Fin E) :
    pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
      (((P.K : ℝ) * (P.M : ℝ) * (I : ℝ))⁻¹) * ∑ slot : OsfpSlot P.K P.M I,
        let ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
        let m := subsetEnum (ωCurr.S slot.1) slot.2.1
        ‖osfpAnchorSlotGrad P η ω w₀ e slot -
          P.clientGrad slot.1 m (P.osfpRefModel η ω w₀ e)‖ ^ 2) ≤ 4 * σ ^ 2 := by
  set n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
  have hnpos : 0 < n := osfp_slot_count_pos hA.hK hA.hM1 hI
  simp only [osfpAnchorSlotGrad]
  rw [osfp_epoch_cond_pair hA.hMG η w₀ e (fun x y w =>
    n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
      let m := subsetEnum (y.S slot.1) slot.2.1
      let p1 := y.π₁ slot
      let p2 := y.π₂ slot
      ‖(P.G1 w (y.z₁ slot.1 m slot.2.2) w (x.z₂ p1.1 (subsetEnum (x.S p1.1) p1.2.1) p1.2.2) +
        P.G2 w (x.z₁ p2.1 (subsetEnum (x.S p2.1) p2.2.1) p2.2.2) w (y.z₂ slot.1 m slot.2.2)) -
        P.clientGrad slot.1 m w‖ ^ 2)]
  refine (pmfExp_mono _ fun ω => ?_).trans_eq (pmfExp_const _ _)
  set wRef := P.osfpRefModel η ω w₀ e
  have hpt : ∀ x y : OsfpEpochSample P.K P.G₀ P.M I Z,
      (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
        let m := subsetEnum (y.S slot.1) slot.2.1
        let p1 := y.π₁ slot
        let p2 := y.π₂ slot
        ‖(P.G1 wRef (y.z₁ slot.1 m slot.2.2) wRef
            (x.z₂ p1.1 (subsetEnum (x.S p1.1) p1.2.1) p1.2.2) +
          P.G2 wRef (x.z₁ p2.1 (subsetEnum (x.S p2.1) p2.2.1) p2.2.2) wRef
            (y.z₂ slot.1 m slot.2.2)) - P.clientGrad slot.1 m wRef‖ ^ 2) ≤
      2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
        let m := subsetEnum (y.S slot.1) slot.2.1
        let p1 := y.π₁ slot
        ‖P.G1 wRef (y.z₁ slot.1 m slot.2.2) wRef
            (x.z₂ p1.1 (subsetEnum (x.S p1.1) p1.2.1) p1.2.2) -
          P.delta1 slot.1 m wRef‖ ^ 2) +
      2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
        let m := subsetEnum (y.S slot.1) slot.2.1
        let p2 := y.π₂ slot
        ‖P.G2 wRef (x.z₁ p2.1 (subsetEnum (x.S p2.1) p2.2.1) p2.2.2) wRef
            (y.z₂ slot.1 m slot.2.2) - P.delta2 slot.1 m wRef‖ ^ 2) := fun x y => by
    have hslot : ∀ slot : OsfpSlot P.K P.M I,
        let m := subsetEnum (y.S slot.1) slot.2.1
        let p1 := y.π₁ slot
        let p2 := y.π₂ slot
        ‖(P.G1 wRef (y.z₁ slot.1 m slot.2.2) wRef
            (x.z₂ p1.1 (subsetEnum (x.S p1.1) p1.2.1) p1.2.2) +
          P.G2 wRef (x.z₁ p2.1 (subsetEnum (x.S p2.1) p2.2.1) p2.2.2) wRef
            (y.z₂ slot.1 m slot.2.2)) - P.clientGrad slot.1 m wRef‖ ^ 2 ≤
        2 * ‖P.G1 wRef (y.z₁ slot.1 m slot.2.2) wRef
              (x.z₂ p1.1 (subsetEnum (x.S p1.1) p1.2.1) p1.2.2) - P.delta1 slot.1 m wRef‖ ^ 2 +
        2 * ‖P.G2 wRef (x.z₁ p2.1 (subsetEnum (x.S p2.1) p2.2.1) p2.2.2) wRef
              (y.z₂ slot.1 m slot.2.2) - P.delta2 slot.1 m wRef‖ ^ 2 := fun slot => by
      dsimp only
      rw [P.clientGrad_eq]
      have hre : ∀ a b c d : W, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ => by abel
      rw [hre]; exact norm_add_sq_le_two_mul _ _
    calc n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, _
        ≤ n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, (2 * _ + 2 * _) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun slot _ => hslot slot)
            (inv_nonneg.mpr hnpos.le)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hm := pmfExp_mono (P.osfpEpochDist I hA.hMG) fun x =>
    pmfExp_mono (P.osfpEpochDist I hA.hMG) fun y => hpt x y
  simp only [pmfExp_add, pmfExp_const_mul] at hm
  have h1 := osfp_slot_G1_var_le hA hI wRef
  have h2 := osfp_slot_G2_var_le hA hI wRef
  simp only [pmfExp_const_mul] at h1 h2 ⊢
  linarith only [hm, h1, h2]

/-- Deterministic client-drift bound `D_e ≤ 4 τ² (n⁻¹ ∑ slot, ‖g_{slot}‖²)`. -/
private theorem osfp_drift_le_slot_sq (P : FederatedPairwiseObj W Z) {η : ℝ} (hη : 0 < η)
    (hK : 1 ≤ P.K) (hM1 : 1 ≤ P.M) {E I : ℕ} (hI : 1 ≤ I)
    (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (w₀ : W) (e : Fin E) :
    let n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
    let τ : ℝ := η * (P.K : ℝ) * (I : ℝ)
    osfpDrift P η ω w₀ e ≤
      4 * τ ^ 2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2) := by
  intro n τ
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hnpos : 0 < n := by positivity
  set st := P.osfpEpochState η ω w₀ e.1
  set ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
  have hgrp : ∀ k : Fin P.K,
      ‖P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 k.1 - st.1‖ ^ 2 ≤
        τ ^ 2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2) :=
    fun k => by
    rw [P.osfpGroupPrefix_sub η hM1 ωCurr st.2.1 st.2.2 st.1 k.1 k.2.le]
    have hcoeff_nn : 0 ≤ η * (P.M : ℝ)⁻¹ := by positivity
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hcoeff_nn, mul_pow]
    have hsum_eq : ∑ k' : Fin P.K, (if k'.1 < k.1 then
          ∑ j : Fin P.M, ∑ t : Fin I,
            let m := subsetEnum (ωCurr.S k') j
            let wk := P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 k'.1
            let wt := P.osfpLocalIter η k' j m (ωCurr.z₁ k' m) (ωCurr.z₂ k' m)
              st.2.1 st.2.2 ωCurr.π₁ ωCurr.π₂ wk t.1
            P.G1Score wt (ωCurr.z₁ k' m t) (st.2.2 (ωCurr.π₁ (k', j, t))) +
            P.G2Score (st.2.1 (ωCurr.π₂ (k', j, t))) wt (ωCurr.z₂ k' m t) else 0) =
        ∑ slot : OsfpSlot P.K P.M I,
          if slot.1.1 < k.1 then osfpSlotGrad P η ω w₀ e slot else 0 := by
      rw [sum_osfpSlot_eq]
      refine Finset.sum_congr rfl fun k' _ => ?_
      by_cases hk : k'.1 < k.1
      · simp only [hk, ↓reduceIte, osfpSlotGrad, P.osfpClientIter_eq, st, ωCurr]
      · simp only [hk, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_eq]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (OsfpSlot P.K P.M I))
      (fun slot => if slot.1.1 < k.1 then osfpSlotGrad P η ω w₀ e slot else 0)
    rw [Finset.card_univ, card_osfpSlot_real] at hcs
    have hdrop : ∑ slot : OsfpSlot P.K P.M I,
          ‖if slot.1.1 < k.1 then osfpSlotGrad P η ω w₀ e slot else 0‖ ^ 2 ≤
        ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2 := by
      refine Finset.sum_le_sum fun slot _ => ?_
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    calc (η * (P.M : ℝ)⁻¹) ^ 2 * ‖∑ slot : OsfpSlot P.K P.M I, _‖ ^ 2
        ≤ (η * (P.M : ℝ)⁻¹) ^ 2 * (n * ∑ slot : OsfpSlot P.K P.M I,
            ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hcs (mul_le_mul_of_nonneg_left hdrop hnpos.le))
            (sq_nonneg _)
      _ = τ ^ 2 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2) := by
          simp only [n, τ]
          field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
  have hloc : ∀ slot : OsfpSlot P.K P.M I,
      ‖P.osfpClientIter η ω w₀ e slot -
          P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1‖ ^ 2 ≤
        η ^ 2 * (I : ℝ) * ∑ t' : Fin I, ‖osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t')‖ ^ 2 := by
    intro slot
    rw [P.osfpClientIter_eq]
    dsimp only
    rw [P.osfpLocalIter_sub η slot.1 slot.2.1 _ _ _ _ _ _ _ _ slot.2.2.1 slot.2.2.2.le,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
    have hsum_loc_eq : (∑ t' : Fin I, if t'.1 < slot.2.2.1 then
          let m := subsetEnum (ωCurr.S slot.1) slot.2.1
          let wk := P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1
          let wt := P.osfpLocalIter η slot.1 slot.2.1 m (ωCurr.z₁ slot.1 m) (ωCurr.z₂ slot.1 m)
            st.2.1 st.2.2 ωCurr.π₁ ωCurr.π₂ wk t'.1
          P.G1Score wt (ωCurr.z₁ slot.1 m t') (st.2.2 (ωCurr.π₁ (slot.1, slot.2.1, t'))) +
          P.G2Score (st.2.1 (ωCurr.π₂ (slot.1, slot.2.1, t'))) wt (ωCurr.z₂ slot.1 m t') else 0) =
        ∑ t' : Fin I, if t'.1 < slot.2.2.1 then
          osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t') else 0 := by
      refine Finset.sum_congr rfl fun t' _ => ?_
      split_ifs
      · simp only [osfpSlotGrad, P.osfpClientIter_eq, st, ωCurr]
      · rfl
    rw [hsum_loc_eq]
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ : Finset (Fin I))
      (fun t' : Fin I => if t'.1 < slot.2.2.1 then
        osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t') else 0)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hdrop : ∑ t' : Fin I,
          ‖if t'.1 < slot.2.2.1 then osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t') else 0‖ ^ 2 ≤
        ∑ t' : Fin I, ‖osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t')‖ ^ 2 := by
      refine Finset.sum_le_sum fun t' _ => ?_
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans hcs (mul_le_mul_of_nonneg_left hdrop hIpos.le)) (sq_nonneg η)
    simpa only [mul_assoc] using hmul
  have hsplit : ∀ slot : OsfpSlot P.K P.M I,
      ‖P.osfpClientIter η ω w₀ e slot - st.1‖ ^ 2 ≤
        2 * ‖P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1 - st.1‖ ^ 2 +
        2 * ‖P.osfpClientIter η ω w₀ e slot -
          P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1‖ ^ 2 := fun slot => by
    have hre : P.osfpClientIter η ω w₀ e slot - st.1 =
        (P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1 - st.1) +
        (P.osfpClientIter η ω w₀ e slot -
          P.osfpGroupPrefix η ωCurr st.2.1 st.2.2 st.1 slot.1.1) := by abel
    rw [hre]
    exact norm_add_sq_le_two_mul _ _
  have hsum_loc : ∑ slot : OsfpSlot P.K P.M I,
        (η ^ 2 * (I : ℝ) * ∑ t' : Fin I, ‖osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t')‖ ^ 2) =
      η ^ 2 * (I : ℝ) ^ 2 * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2 := by
    rw [sum_osfpSlot_eq, sum_osfpSlot_eq]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hloc_le : η ^ 2 * (I : ℝ) ^ 2 ≤ τ ^ 2 := by
    have h1K : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast hK
    have h1K2 : (1 : ℝ) ≤ (P.K : ℝ) ^ 2 := by nlinarith
    have hτ2 : τ ^ 2 = (P.K : ℝ) ^ 2 * (η ^ 2 * (I : ℝ) ^ 2) := by simp only [τ]; ring
    rw [hτ2]
    nlinarith [mul_nonneg (sq_nonneg η) (sq_nonneg (I : ℝ))]
  rw [osfpDrift, P.osfpEpochIter_eq]
  calc n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖P.osfpClientIter η ω w₀ e slot - st.1‖ ^ 2
      ≤ n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
          (2 * (τ ^ 2 * (n⁻¹ * ∑ s : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e s‖ ^ 2)) +
            2 * (η ^ 2 * (I : ℝ) * ∑ t' : Fin I,
              ‖osfpSlotGrad P η ω w₀ e (slot.1, slot.2.1, t')‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun slot _ => ?_)
          (inv_nonneg.mpr hnpos.le)
        exact le_trans (hsplit slot)
          (add_le_add (mul_le_mul_of_nonneg_left (hgrp slot.1) (by norm_num))
            (mul_le_mul_of_nonneg_left (hloc slot) (by norm_num)))
    _ = 2 * τ ^ 2 * (n⁻¹ * ∑ s : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e s‖ ^ 2) +
        2 * (η ^ 2 * (I : ℝ) ^ 2) *
          (n⁻¹ * ∑ s : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e s‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          card_osfpSlot_real, ← Finset.mul_sum, hsum_loc]
        simp only [n]
        field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
    _ ≤ 4 * τ ^ 2 * (n⁻¹ * ∑ s : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e s‖ ^ 2) := by
        have hnn : 0 ≤ n⁻¹ * ∑ s : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e s‖ ^ 2 :=
          mul_nonneg (inv_nonneg.mpr hnpos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        nlinarith

omit [CompleteSpace W] in
/-- Four-term norm-squared inequality `‖a + b + c + d‖² ≤ 4 (‖a‖² + ‖b‖² + ‖c‖² + ‖d‖²)`. -/
private theorem norm_add4_sq_le (a b c d : W) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have hsp : a + b + c + d = (a + b) + (c + d) := by abel
  rw [hsp]
  have h1 := norm_add_sq_le_two_mul (a + b) (c + d)
  have h2 := norm_add_sq_le_two_mul a b
  have h3 := norm_add_sq_le_two_mul c d
  linarith

/-- Shifted previous-drift expectation sum bound `∑ 𝔼[osfpPrevDrift e] ≤ ∑ 𝔼[osfpDrift e]`. -/
private theorem osfp_prevDrift_sum_le {P : FederatedPairwiseObj W Z} (hK : 1 ≤ P.K)
    (hM1 : 1 ≤ P.M) (hMG : P.M ≤ P.G₀) (η : ℝ) (E I : ℕ) (hI : 1 ≤ I) (w₀ : W) :
    let p := P.osfpStageNoisePMF E I hMG
    ∑ e : Fin E, pmfExp p (fun ω => osfpPrevDrift P η ω w₀ e) ≤
      ∑ e : Fin E, pmfExp p (fun ω => osfpDrift P η ω w₀ e) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hpt : ∀ e : Fin E, pmfExp (P.osfpStageNoisePMF E I hMG) (fun ω => osfpPrevDrift P η ω w₀ e) =
      if h0 : e.1 = 0 then 0 else pmfExp (P.osfpStageNoisePMF E I hMG)
        (fun ω => osfpDrift P η ω w₀ ⟨e.1 - 1, by omega⟩) := fun e => by
    by_cases h0 : e.1 = 0 <;> simp only [osfpPrevDrift, h0, ↓reduceDIte, pmfExp_const]
  simp_rw [hpt]
  exact sum_prev_le_sum (fun e => pmfExp (P.osfpStageNoisePMF E I hMG)
      (fun ω => osfpDrift P η ω w₀ e)) fun _ =>
    pmfExp_nonneg _ fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Shifted previous-step expectation sum bound `∑ 𝔼[osfpPrevStep e] ≤ ∑ 𝔼[osfpStep e]`. -/
private theorem osfp_prevStep_sum_le {P : FederatedPairwiseObj W Z} (hMG : P.M ≤ P.G₀)
    (η : ℝ) (E I : ℕ) (w₀ : W) :
    let p := P.osfpStageNoisePMF E I hMG
    ∑ e : Fin E, pmfExp p (fun ω => osfpPrevStep P η ω w₀ e) ≤
      ∑ e : Fin E, pmfExp p (fun ω => osfpStep P η ω w₀ e) := by
  have hpt : ∀ e : Fin E, pmfExp (P.osfpStageNoisePMF E I hMG) (fun ω => osfpPrevStep P η ω w₀ e) =
      if h0 : e.1 = 0 then 0 else pmfExp (P.osfpStageNoisePMF E I hMG)
        (fun ω => osfpStep P η ω w₀ ⟨e.1 - 1, by omega⟩) := fun e => by
    by_cases h0 : e.1 = 0 <;> simp only [osfpPrevStep, h0, ↓reduceDIte, pmfExp_const]
  simp_rw [hpt]
  exact sum_prev_le_sum (fun e => pmfExp (P.osfpStageNoisePMF E I hMG)
    (fun ω => osfpStep P η ω w₀ e)) fun _ => pmfExp_nonneg _ fun _ => sq_nonneg _

/-- Coupled client-drift sum bound `(C)` for OSFP. -/
private theorem osfp_drift_sum_le {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    {η : ℝ} (hη : 0 < η) {E I : ℕ} (hI : 1 ≤ I) (w₀ : W) :
    let LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
    let τ : ℝ := η * (P.K : ℝ) * (I : ℝ)
    let p := P.osfpStageNoisePMF E I hA.hMG
    let Gsum := ∑ e : Fin E, pmfExp p (fun ω =>
      ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2)
    let Dsum := ∑ e : Fin E, pmfExp p (fun ω => osfpDrift P η ω w₀ e)
    let Ssum := ∑ e : Fin E, pmfExp p (fun ω => osfpStep P η ω w₀ e)
    (1 - 48 * LF ^ 2 * τ ^ 2) * Dsum ≤
      64 * LF ^ 2 * τ ^ 2 * Ssum + 32 * τ ^ 2 * Gsum +
      16 * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) := by
  intro LF τ p Gsum Dsum Ssum
  set n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
  have hnpos : 0 < n := osfp_slot_count_pos hA.hK hA.hM1 hI
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hsm := hA.globalObj_isSmooth
  have hDprev := osfp_prevDrift_sum_le hA.hK hA.hM1 hA.hMG η E I hI w₀
  have hSprev := osfp_prevStep_sum_le hA.hMG η E I w₀
  have hepoch : ∀ e : Fin E, pmfExp p (fun ω => osfpDrift P η ω w₀ e) ≤
      16 * τ ^ 2 * (LF ^ 2 * (2 * pmfExp p (fun ω => osfpDrift P η ω w₀ e) +
          2 * pmfExp p (fun ω => osfpPrevStep P η ω w₀ e) +
          pmfExp p (fun ω => osfpPrevDrift P η ω w₀ e)) +
        4 * σ ^ 2 + D ^ 2 +
        2 * pmfExp p (fun ω => ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) +
        2 * LF ^ 2 * pmfExp p (fun ω => osfpPrevStep P η ω w₀ e)) := fun e => by
    have hpt : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z,
        osfpDrift P η ω w₀ e ≤
        16 * τ ^ 2 * (LF ^ 2 * (2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e +
            osfpPrevDrift P η ω w₀ e) +
          (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
            ‖osfpAnchorSlotGrad P η ω w₀ e slot -
              P.clientGrad slot.1 (subsetEnum ((ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩).S slot.1)
                slot.2.1) (P.osfpRefModel η ω w₀ e)‖ ^ 2) +
          D ^ 2 + 2 * ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2 +
          2 * LF ^ 2 * osfpPrevStep P η ω w₀ e) := fun ω => by
      set ωCurr := ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩
      set wRef := P.osfpRefModel η ω w₀ e
      set gRef := gradient P.globalObj wRef
      set ge := gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)
      have hgl : ‖gRef - ge‖ ^ 2 ≤ LF ^ 2 * osfpPrevStep P η ω w₀ e := by
        rw [norm_sub_rev]
        have h2 := mul_self_le_mul_self (norm_nonneg _)
          (hsm.norm_gradient_sub_le (P.osfpEpochIter η ω w₀ e.1) wRef)
        rw [← sq, ← sq, mul_pow, norm_epochIter_sub_ref_sq] at h2
        change ‖ge - gRef‖ ^ 2 ≤ (4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ)) ^ 2 *
          osfpPrevStep P η ω w₀ e at h2
        simpa only [LF, pairwiseSmoothConst_eq] using h2
      have hslot : ∀ slot : OsfpSlot P.K P.M I,
          ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2 ≤
          4 * (‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 +
            ‖osfpAnchorSlotGrad P η ω w₀ e slot -
              P.clientGrad slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef‖ ^ 2 +
            D ^ 2 + (2 * ‖ge‖ ^ 2 + 2 * LF ^ 2 * osfpPrevStep P η ω w₀ e)) := fun slot => by
        set g := osfpSlotGrad P η ω w₀ e slot
        set g0 := osfpAnchorSlotGrad P η ω w₀ e slot
        set cg := P.clientGrad slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef
        have hsp : g = (g - g0) + (g0 - cg) + (cg - gRef) + gRef := by abel
        have h4 : ‖g‖ ^ 2 ≤ 4 * (‖g - g0‖ ^ 2 + ‖g0 - cg‖ ^ 2 + ‖cg - gRef‖ ^ 2 + ‖gRef‖ ^ 2) := by
          conv_lhs => rw [hsp]
          exact norm_add4_sq_le _ _ _ _
        have hhet := hA.hetero slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef
        have hre : gRef = ge + (gRef - ge) := by abel
        have hgRef : ‖gRef‖ ^ 2 ≤ 2 * ‖ge‖ ^ 2 + 2 * ‖gRef - ge‖ ^ 2 := by
          conv_lhs => rw [hre]
          exact norm_add_sq_le_two_mul _ _
        linarith only [h4, hhet, hgRef, hgl]
      have havg : n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2 ≤
          4 * (LF ^ 2 * (2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e +
              osfpPrevDrift P η ω w₀ e) +
            (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
              ‖osfpAnchorSlotGrad P η ω w₀ e slot -
                P.clientGrad slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef‖ ^ 2) +
            D ^ 2 + 2 * ‖ge‖ ^ 2 + 2 * LF ^ 2 * osfpPrevStep P η ω w₀ e) := by
        calc n⁻¹ * ∑ slot : OsfpSlot P.K P.M I, ‖osfpSlotGrad P η ω w₀ e slot‖ ^ 2
            ≤ n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
                4 * (‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 +
                  ‖osfpAnchorSlotGrad P η ω w₀ e slot -
                    P.clientGrad slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef‖ ^ 2 +
                  D ^ 2 + (2 * ‖ge‖ ^ 2 + 2 * LF ^ 2 * osfpPrevStep P η ω w₀ e)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun slot _ => hslot slot)
                (inv_nonneg.mpr hnpos.le)
          _ = 4 * (n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
                  ‖osfpSlotGrad P η ω w₀ e slot - osfpAnchorSlotGrad P η ω w₀ e slot‖ ^ 2 +
                n⁻¹ * ∑ slot : OsfpSlot P.K P.M I,
                  ‖osfpAnchorSlotGrad P η ω w₀ e slot -
                    P.clientGrad slot.1 (subsetEnum (ωCurr.S slot.1) slot.2.1) wRef‖ ^ 2 +
                D ^ 2 + 2 * ‖ge‖ ^ 2 + 2 * LF ^ 2 * osfpPrevStep P η ω w₀ e) := by
              simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, card_osfpSlot_real]
              field_simp [hnpos.ne']; ring
          _ ≤ _ := by linarith only [osfp_slotGrad_sub_anchor_sq_le hA η hI ω w₀ e]
      have hdr := osfp_drift_le_slot_sq P hη hA.hK hA.hM1 hI ω w₀ e
      have hm := mul_le_mul_of_nonneg_left havg (by positivity : 0 ≤ 4 * τ ^ 2)
      linarith only [hdr, hm]
    have hexp := pmfExp_mono p hpt
    simp only [pmfExp_add, pmfExp_const_mul, pmfExp_const] at hexp
    have hsv := osfp_epoch_slot_var_le hA η hI w₀ e
    rw [pmfExp_const_mul] at hsv
    nlinarith only [hexp, hsv, sq_nonneg τ]
  have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hepoch e
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [hsum, mul_le_mul_of_nonneg_left hSprev (by positivity : 0 ≤ 64 * LF ^ 2 * τ ^ 2),
    mul_le_mul_of_nonneg_left hDprev (by positivity : 0 ≤ 16 * LF ^ 2 * τ ^ 2)]

/-- Core one-stage OSFP convergence theorem parameterized by an arbitrary anchor variance bound `V`.
Specializing `V` yields both `osfp_convergence_general` and `osfp_convergence_fullGroup`. -/
private theorem osfp_convergence_of_anchorVar {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D V fInf : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    {η : ℝ} (hη : 0 < η) {E I : ℕ} (hE : 1 ≤ E) (hI : 1 ≤ I) (w₀ : W)
    (hmin : ∀ w : W, fInf ≤ P.globalObj w)
    (hstep : pairwiseSmoothConst Lψ Lh Cψ Ch * (η * (P.K : ℝ) * (I : ℝ)) ≤ 1 / 100)
    (hV_nn : 0 ≤ V)
    (hV : ∀ w : W, pmfExp (P.osfpEpochDist I hA.hMG) (fun ωPrev =>
      pmfExp (P.osfpEpochDist I hA.hMG) (fun ωCurr =>
        ‖P.osfpAnchorGrad ωPrev ωCurr w - gradient P.globalObj w‖ ^ 2)) ≤ V) :
    ((E : ℝ)⁻¹) * ∑ e : Fin E,
      pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
        ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) ≤
      8 * (P.globalObj w₀ - fInf) / (η * (I : ℝ) * (P.K : ℝ) * (E : ℝ)) +
      512 * (pairwiseSmoothConst Lψ Lh Cψ Ch) ^ 2 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 *
        (D ^ 2 + 4 * σ ^ 2) +
      64 * pairwiseSmoothConst Lψ Lh Cψ Ch * η * (I : ℝ) * (P.K : ℝ) * V := by
  set LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  have hEpos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  set n : ℝ := (P.K : ℝ) * (P.M : ℝ) * (I : ℝ)
  set τ : ℝ := η * (P.K : ℝ) * (I : ℝ)
  set p := P.osfpStageNoisePMF E I hA.hMG
  have hnpos : 0 < n := by positivity
  have hτpos : 0 < τ := by positivity
  have hLFnn : 0 ≤ LF := pairwiseSmoothConst_nonneg hA.hCψ_nonneg
  have hsm := hA.globalObj_isSmooth
  set Gsum : ℝ := ∑ e : Fin E, pmfExp p (fun ω =>
    ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2)
  set Dsum : ℝ := ∑ e : Fin E, pmfExp p (fun ω => osfpDrift P η ω w₀ e)
  set Ssum : ℝ := ∑ e : Fin E, pmfExp p (fun ω => osfpStep P η ω w₀ e)
  have hGnn : 0 ≤ Gsum := Finset.sum_nonneg fun _ _ => pmfExp_nonneg _ fun _ => sq_nonneg _
  have hDnn : 0 ≤ Dsum := Finset.sum_nonneg fun _ _ =>
    pmfExp_nonneg _ fun _ => mul_nonneg (inv_nonneg.mpr hnpos.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hSnn : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ => pmfExp_nonneg _ fun _ => sq_nonneg _
  have hDprev := osfp_prevDrift_sum_le hA.hK hA.hM1 hA.hMG η E I hI w₀
  have hSprev := osfp_prevStep_sum_le hA.hMG η E I w₀
  have hgrad_lip_sq : ∀ (ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z) (e : Fin E),
      ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1) -
          gradient P.globalObj (P.osfpRefModel η ω w₀ e)‖ ^ 2 ≤
        LF ^ 2 * osfpPrevStep P η ω w₀ e := fun ω e => by
    have h2 := mul_self_le_mul_self (norm_nonneg _)
      (hsm.norm_gradient_sub_le (P.osfpEpochIter η ω w₀ e.1) (P.osfpRefModel η ω w₀ e))
    rw [← sq, ← sq, mul_pow, norm_epochIter_sub_ref_sq] at h2
    change ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1) -
      gradient P.globalObj (P.osfpRefModel η ω w₀ e)‖ ^ 2 ≤
      (4 * (Lψ : ℝ) * Ch ^ 2 + 2 * Cψ * (Lh : ℝ)) ^ 2 * osfpPrevStep P η ω w₀ e at h2
    simpa only [LF, pairwiseSmoothConst_eq] using h2
  -- (A) Telescoped smoothness descent inequality.
  have hA_desc : (τ / 4) * Gsum ≤
      (P.globalObj w₀ - fInf) + (LF + (5 / 2) * τ * LF ^ 2) * Ssum +
      3 * τ * LF ^ 2 * Dsum + (LF * τ ^ 2 / 2) * (E : ℝ) * V := by
    have hepoch : ∀ e : Fin E,
        pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ (e.1 + 1))) -
          pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ e.1)) ≤
        -(τ / 4) * pmfExp p (fun ω => ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) +
        (LF / 2) * pmfExp p (fun ω => osfpStep P η ω w₀ e) +
        (LF / 2 + (5 / 2) * τ * LF ^ 2) * pmfExp p (fun ω => osfpPrevStep P η ω w₀ e) +
        2 * τ * LF ^ 2 * pmfExp p (fun ω => osfpDrift P η ω w₀ e) +
        τ * LF ^ 2 * pmfExp p (fun ω => osfpPrevDrift P η ω w₀ e) +
        (LF * τ ^ 2 / 2) * V := fun e => by
      have hpt : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z,
          P.globalObj (P.osfpEpochIter η ω w₀ (e.1 + 1)) -
            P.globalObj (P.osfpEpochIter η ω w₀ e.1) ≤
          -(τ / 4) * ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2 +
          (LF / 2) * osfpStep P η ω w₀ e +
          (LF / 2 + (5 / 2) * τ * LF ^ 2) * osfpPrevStep P η ω w₀ e +
          2 * τ * LF ^ 2 * osfpDrift P η ω w₀ e +
          τ * LF ^ 2 * osfpPrevDrift P η ω w₀ e +
          (LF * τ ^ 2 / 2) * ‖P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
              (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e) -
            gradient P.globalObj (P.osfpRefModel η ω w₀ e)‖ ^ 2 -
          τ * ⟪gradient P.globalObj (P.osfpRefModel η ω w₀ e),
            P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
              (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e) -
            gradient P.globalObj (P.osfpRefModel η ω w₀ e)⟫ := fun ω => by
        set we := P.osfpEpochIter η ω w₀ e.1
        set we1 := P.osfpEpochIter η ω w₀ (e.1 + 1)
        set wRef := P.osfpRefModel η ω w₀ e
        set Gbar := osfpEpochGrad P η ω w₀ e
        set G0 := P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
          (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) wRef
        have hd := hsm.descent_le we we1
        have hdisp := osfpEpochIter_succ_sub P η hA.hK hA.hM1 hI ω w₀ e
        rw [hdisp, neg_smul, inner_neg_right, real_inner_smul_right] at hd
        have hstep_eq : ‖-(τ • Gbar)‖ ^ 2 = osfpStep P η ω w₀ e := by
          rw [← neg_smul, ← hdisp, osfpStep]
        rw [hstep_eq] at hd
        -- Split `-τ ⟪∇F(we), Gbar⟫` into 4 terms.
        have hsplit_in : ⟪gradient P.globalObj we, Gbar⟫ =
            ⟪gradient P.globalObj we, Gbar - G0⟫ +
            ⟪gradient P.globalObj we - gradient P.globalObj wRef,
              G0 - gradient P.globalObj wRef⟫ +
            ⟪gradient P.globalObj we, gradient P.globalObj wRef⟫ +
            ⟪gradient P.globalObj wRef, G0 - gradient P.globalObj wRef⟫ := by
          simp only [inner_sub_right, inner_sub_left]; ring
        -- Term 1: `-τ ⟪∇F(we), Gbar - G0⟫ ≤ (τ/4) ‖∇F(we)‖² + τ ‖Gbar - G0‖²`.
        have ht1 : -τ * ⟪gradient P.globalObj we, Gbar - G0⟫ ≤
            (τ / 4) * ‖gradient P.globalObj we‖ ^ 2 + τ * ‖Gbar - G0‖ ^ 2 := by
          have hy := inner_le_young (-gradient P.globalObj we) (Gbar - G0)
            (by norm_num : (0 : ℝ) < 2)
          rw [inner_neg_left, norm_neg] at hy
          linarith only [mul_le_mul_of_nonneg_left hy hτpos.le]
        -- Term 2: Young bound on `-τ ⟪∇F(we) - ∇F(wRef), G0 - ∇F(wRef)⟫`.
        have ht2 : -τ * ⟪gradient P.globalObj we - gradient P.globalObj wRef,
              G0 - gradient P.globalObj wRef⟫ ≤
            (LF / 2) * osfpPrevStep P η ω w₀ e +
            (LF * τ ^ 2 / 2) * ‖G0 - gradient P.globalObj wRef‖ ^ 2 := by
          by_cases hLF0 : LF = 0
          · have hgl0 := hgrad_lip_sq ω e
            rw [hLF0] at hgl0
            have hnorm0 : ‖gradient P.globalObj we - gradient P.globalObj wRef‖ = 0 := by
              nlinarith only [hgl0,
                norm_nonneg (gradient P.globalObj we - gradient P.globalObj wRef)]
            rw [norm_eq_zero.mp hnorm0, inner_zero_left, mul_zero, hLF0]
            simp only [zero_div, zero_mul, add_zero, le_rfl]
          · have hLFpos : 0 < LF := lt_of_le_of_ne hLFnn (Ne.symm hLF0)
            have hy := inner_le_young (-(gradient P.globalObj we - gradient P.globalObj wRef))
              (G0 - gradient P.globalObj wRef) (mul_pos hLFpos hτpos)
            rw [inner_neg_left, norm_neg] at hy
            have hm := mul_le_mul_of_nonneg_left hy hτpos.le
            have h1 : τ * (1 / (2 * (LF * τ))) = 1 / (2 * LF) := by
              field_simp [hLFpos.ne', hτpos.ne']
            have h2 : τ * (LF * τ / 2) = LF * τ ^ 2 / 2 := by ring
            have h3 : (1 / (2 * LF)) * ‖gradient P.globalObj we - gradient P.globalObj wRef‖ ^ 2 ≤
                (LF / 2) * osfpPrevStep P η ω w₀ e := by
              calc (1 / (2 * LF)) * ‖gradient P.globalObj we - gradient P.globalObj wRef‖ ^ 2
                  ≤ (1 / (2 * LF)) * (LF ^ 2 * osfpPrevStep P η ω w₀ e) :=
                    mul_le_mul_of_nonneg_left (hgrad_lip_sq ω e) (by positivity)
                _ = (LF / 2) * osfpPrevStep P η ω w₀ e := by field_simp [hLFpos.ne']
            nlinarith only [hm, h1, h2, h3]
        -- Term 3: `-τ ⟪∇F(we), ∇F(wRef)⟫ ≤ -(τ/2) ‖∇F(we)‖² + (τ/2) LF² S_prev`.
        have ht3 : -τ * ⟪gradient P.globalObj we, gradient P.globalObj wRef⟫ ≤
            -(τ / 2) * ‖gradient P.globalObj we‖ ^ 2 +
            (τ / 2) * LF ^ 2 * osfpPrevStep P η ω w₀ e := by
          have hid : 2 * ⟪gradient P.globalObj we, gradient P.globalObj wRef⟫ =
              ‖gradient P.globalObj we‖ ^ 2 + ‖gradient P.globalObj wRef‖ ^ 2 -
              ‖gradient P.globalObj we - gradient P.globalObj wRef‖ ^ 2 := by
            linarith only [norm_sub_sq_real (gradient P.globalObj we) (gradient P.globalObj wRef)]
          have hgl := hgrad_lip_sq ω e
          nlinarith only [hid, hgl, hτpos, sq_nonneg ‖gradient P.globalObj wRef‖]
        have hbar_mul := mul_le_mul_of_nonneg_left
          (osfp_epochGrad_sub_anchor_sq_le hA η hI ω w₀ e) hτpos.le
        change P.globalObj we1 ≤ P.globalObj we + -(τ * ⟪gradient P.globalObj we, Gbar⟫) +
          LF / 2 * osfpStep P η ω w₀ e at hd
        rw [hsplit_in] at hd
        linarith only [hd, ht1, ht2, ht3, hbar_mul]
      have hexp := pmfExp_mono p hpt
      simp only [pmfExp_sub, pmfExp_add, pmfExp_const_mul] at hexp
      have hmart := osfp_epoch_martingale_eq_zero hA η hI w₀ e
      rw [hmart, mul_zero, sub_zero] at hexp
      have hvar_mul := mul_le_mul_of_nonneg_left
        (osfp_epoch_anchor_var_le hA η w₀ e hV) (by positivity : 0 ≤ LF * τ ^ 2 / 2)
      linarith only [hexp, hvar_mul]
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hepoch e
    have htel : ∑ e : Fin E,
        (pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ (e.1 + 1))) -
          pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ e.1))) =
        pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ E)) - P.globalObj w₀ := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k => pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ (k + 1))) -
          pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ k))),
        Finset.sum_range_sub (fun k => pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ k)))]
      simp only [P.osfpEpochIter_eq, P.osfpEpochState_zero, pmfExp_const]
    have hlow : fInf ≤ pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ E)) := by
      calc fInf = pmfExp p (fun _ => fInf) := (pmfExp_const p fInf).symm
        _ ≤ pmfExp p (fun ω => P.globalObj (P.osfpEpochIter η ω w₀ E)) :=
            pmfExp_mono p fun ω => hmin _
    rw [htel] at hsum
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have h1 := mul_le_mul_of_nonneg_left hSprev (by positivity : 0 ≤ LF / 2 + (5 / 2) * τ * LF ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hDprev (by positivity : 0 ≤ τ * LF ^ 2)
    linarith
  -- (B) Coupled bound on `Ssum`: `(1 - 12 LF² τ²) Ssum ≤ 12 LF² τ² Dsum + 4 τ² Gsum + 4 τ² E V`.
  have hB_step : (1 - 12 * LF ^ 2 * τ ^ 2) * Ssum ≤
      12 * LF ^ 2 * τ ^ 2 * Dsum + 4 * τ ^ 2 * Gsum + 4 * τ ^ 2 * (E : ℝ) * V := by
    have hepoch : ∀ e : Fin E, pmfExp p (fun ω => osfpStep P η ω w₀ e) ≤
        4 * τ ^ 2 * (LF ^ 2 * (2 * pmfExp p (fun ω => osfpDrift P η ω w₀ e) +
            2 * pmfExp p (fun ω => osfpPrevStep P η ω w₀ e) +
            pmfExp p (fun ω => osfpPrevDrift P η ω w₀ e)) +
          V + LF ^ 2 * pmfExp p (fun ω => osfpPrevStep P η ω w₀ e) +
          pmfExp p (fun ω => ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2)) := by
      intro e
      have hpt : ∀ ω : Fin (E + 1) → OsfpEpochSample P.K P.G₀ P.M I Z,
          osfpStep P η ω w₀ e ≤
          4 * τ ^ 2 * (LF ^ 2 * (2 * osfpDrift P η ω w₀ e + 2 * osfpPrevStep P η ω w₀ e +
              osfpPrevDrift P η ω w₀ e) +
            ‖P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
                (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e) -
              gradient P.globalObj (P.osfpRefModel η ω w₀ e)‖ ^ 2 +
            LF ^ 2 * osfpPrevStep P η ω w₀ e +
            ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) := fun ω => by
        rw [osfpStep, osfpEpochIter_succ_sub P η hA.hK hA.hM1 hI ω w₀ e,
          neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hτpos.le, mul_pow]
        set Gbar := osfpEpochGrad P η ω w₀ e
        set G0 := P.osfpAnchorGrad (ω ⟨e.1, Nat.lt_succ_of_lt e.2⟩)
          (ω ⟨e.1 + 1, Nat.succ_lt_succ e.2⟩) (P.osfpRefModel η ω w₀ e)
        set gRef := gradient P.globalObj (P.osfpRefModel η ω w₀ e)
        set ge := gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)
        have h4 : ‖Gbar‖ ^ 2 ≤
            4 * (‖Gbar - G0‖ ^ 2 + ‖G0 - gRef‖ ^ 2 + ‖gRef - ge‖ ^ 2 + ‖ge‖ ^ 2) := by
          have hsp : Gbar = (Gbar - G0) + (G0 - gRef) + (gRef - ge) + ge := by abel
          conv_lhs => rw [hsp]
          exact norm_add4_sq_le (Gbar - G0) (G0 - gRef) (gRef - ge) ge
        have hgl : ‖gRef - ge‖ ^ 2 ≤ LF ^ 2 * osfpPrevStep P η ω w₀ e := by
          rw [norm_sub_rev]; exact hgrad_lip_sq ω e
        have hba := osfp_epochGrad_sub_anchor_sq_le hA η hI ω w₀ e
        have hbd : ‖Gbar‖ ^ 2 ≤ 4 * (LF ^ 2 * (2 * osfpDrift P η ω w₀ e +
            2 * osfpPrevStep P η ω w₀ e + osfpPrevDrift P η ω w₀ e) +
            ‖G0 - gRef‖ ^ 2 + LF ^ 2 * osfpPrevStep P η ω w₀ e + ‖ge‖ ^ 2) := by
          linarith only [h4, hgl, hba]
        have hmul := mul_le_mul_of_nonneg_left hbd (sq_nonneg τ)
        linarith only [hmul]
      have hexp := pmfExp_mono p hpt
      simp only [pmfExp_add, pmfExp_const_mul] at hexp
      have hvar := osfp_epoch_anchor_var_le hA η w₀ e hV
      nlinarith only [hexp, hvar, sq_nonneg τ]
    have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hepoch e
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have h1 := mul_le_mul_of_nonneg_left hSprev (by positivity : 0 ≤ 12 * LF ^ 2 * τ ^ 2)
    have h2 := mul_le_mul_of_nonneg_left hDprev (by positivity : 0 ≤ 4 * LF ^ 2 * τ ^ 2)
    linarith only [hsum, h1, h2]
  -- (C) Coupled bound on `Dsum`.
  have hC_drift := osfp_drift_sum_le hA hη (E := E) hI w₀
  -- (D) Solve the 2×2 system for `Ssum` and `Dsum` under `LF * τ ≤ 1 / 100`.
  set u : ℝ := LF ^ 2 * τ ^ 2
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ 1 / 10000 := by
    have h1 := mul_self_le_mul_self (mul_nonneg hLFnn hτpos.le) hstep
    have hu_eq : u = (LF * τ) ^ 2 := by simp only [u]; ring
    linarith only [h1, hu_eq]
  have hS_from_D : Ssum ≤ 15 * u * Dsum + 5 * τ ^ 2 * Gsum + 5 * τ ^ 2 * (E : ℝ) * V := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hu_le] : (4 / 5 : ℝ) ≤ 1 - 12 * u) hSnn
    have hB' : (1 - 12 * u) * Ssum ≤
        12 * u * Dsum + 4 * τ ^ 2 * Gsum + 4 * τ ^ 2 * (E : ℝ) * V := by
      simpa only [u, mul_assoc] using hB_step
    linarith only [h1, hB']
  have hD_elim : Dsum ≤
      42 * τ ^ 2 * Gsum + 20 * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) +
      2 * τ ^ 2 * (E : ℝ) * V := by
    have hC' : (1 - 48 * u) * Dsum ≤
        64 * u * Ssum + 32 * τ ^ 2 * Gsum + 16 * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) := by
      dsimp only at hC_drift
      simpa only [u, LF, τ, Gsum, Dsum, Ssum, p, mul_assoc] using hC_drift
    have hsub := mul_le_mul_of_nonneg_left hS_from_D (by positivity : 0 ≤ 64 * u)
    have h64_15 : 64 * u * (15 * u * Dsum) ≤ (1 / 10 : ℝ) * Dsum := by
      have hm := mul_le_mul_of_nonneg_right (by nlinarith only [hu_nn, hu_le] :
        64 * u * (15 * u) ≤ 1 / 10) hDnn
      linarith only [hm]
    have hG_nn' : 0 ≤ τ ^ 2 * Gsum := mul_nonneg (sq_nonneg τ) hGnn
    have hV_nn' : 0 ≤ τ ^ 2 * (E : ℝ) * V := by positivity
    have h64_5G : 64 * u * (5 * τ ^ 2 * Gsum) ≤ τ ^ 2 * Gsum := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hu_le] : 320 * u ≤ 1) hG_nn']
    have h64_5V : 64 * u * (5 * τ ^ 2 * (E : ℝ) * V) ≤ τ ^ 2 * (E : ℝ) * V := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hu_le] : 320 * u ≤ 1) hV_nn']
    have h48 := mul_le_mul_of_nonneg_right (by linarith only [hu_le] :
      (4 / 5 : ℝ) ≤ 1 - 48 * u - 1 / 10) hDnn
    linarith only [hC', hsub, h64_15, h64_5G, h64_5V, h48, hG_nn', hV_nn']
  have hS_elim : Ssum ≤
      6 * τ ^ 2 * Gsum + 300 * u * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) +
      6 * τ ^ 2 * (E : ℝ) * V := by
    have hm := mul_le_mul_of_nonneg_left hD_elim (by positivity : 0 ≤ 15 * u)
    have h15_42 : 15 * u * (42 * τ ^ 2 * Gsum) ≤ τ ^ 2 * Gsum := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hu_le] : 630 * u ≤ 1)
        (mul_nonneg (sq_nonneg τ) hGnn)]
    have h15_2 : 15 * u * (2 * τ ^ 2 * (E : ℝ) * V) ≤ τ ^ 2 * (E : ℝ) * V := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hu_le] : 30 * u ≤ 1)
        (by positivity : 0 ≤ τ ^ 2 * (E : ℝ) * V)]
    linarith only [hS_from_D, hm, h15_42, h15_2]
  have hLF_fac : LF + (5 / 2) * τ * LF ^ 2 ≤ (11 / 10 : ℝ) * LF := by
    linarith only [mul_le_mul_of_nonneg_right (by linarith only [hstep] :
      (5 / 2 : ℝ) * (LF * τ) ≤ 1 / 10) hLFnn]
  have hS_term := le_trans (mul_le_mul_of_nonneg_right hLF_fac hSnn)
    (mul_le_mul_of_nonneg_left hS_elim (by positivity : 0 ≤ (11 / 10 : ℝ) * LF))
  have hD_term := mul_le_mul_of_nonneg_left hD_elim (by positivity : 0 ≤ 3 * τ * LF ^ 2)
  have hG_coeff : (11 / 10 : ℝ) * LF * (6 * τ ^ 2 * Gsum) +
      3 * τ * LF ^ 2 * (42 * τ ^ 2 * Gsum) ≤ (τ / 8) * Gsum := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith only [hstep, hu_le] : (66 / 10 : ℝ) * (LF * τ) + 126 * u ≤ 1 / 8)
      (mul_nonneg hτpos.le hGnn)
    have hid : ((66 / 10 : ℝ) * (LF * τ) + 126 * u) * (τ * Gsum) =
        (11 / 10 : ℝ) * LF * (6 * τ ^ 2 * Gsum) + 3 * τ * LF ^ 2 * (42 * τ ^ 2 * Gsum) := by
      simp only [u]; ring
    linarith only [hm, hid]
  have hD_coeff : (11 / 10 : ℝ) * LF * (300 * u * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2)) +
      3 * τ * LF ^ 2 * (20 * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2)) ≤
      64 * LF ^ 2 * τ ^ 3 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith only [hstep] : 330 * (LF * τ) + 60 ≤ 64)
      (by positivity : 0 ≤ LF ^ 2 * τ ^ 3 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2))
    have hid : (330 * (LF * τ) + 60) * (LF ^ 2 * τ ^ 3 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2)) =
        (11 / 10 : ℝ) * LF * (300 * u * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2)) +
        3 * τ * LF ^ 2 * (20 * τ ^ 2 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2)) := by simp only [u]; ring
    linarith only [hm, hid]
  have hV_coeff : (11 / 10 : ℝ) * LF * (6 * τ ^ 2 * (E : ℝ) * V) +
      3 * τ * LF ^ 2 * (2 * τ ^ 2 * (E : ℝ) * V) + (LF * τ ^ 2 / 2) * (E : ℝ) * V ≤
      8 * LF * τ ^ 2 * (E : ℝ) * V := by
    have hm := mul_le_mul_of_nonneg_right
      (by linarith only [hstep] : (66 / 10 : ℝ) + 6 * (LF * τ) + 1 / 2 ≤ 8)
      (by positivity : 0 ≤ LF * τ ^ 2 * (E : ℝ) * V)
    have hid : ((66 / 10 : ℝ) + 6 * (LF * τ) + 1 / 2) * (LF * τ ^ 2 * (E : ℝ) * V) =
        (11 / 10 : ℝ) * LF * (6 * τ ^ 2 * (E : ℝ) * V) +
        3 * τ * LF ^ 2 * (2 * τ ^ 2 * (E : ℝ) * V) + (LF * τ ^ 2 / 2) * (E : ℝ) * V := by ring
    linarith only [hm, hid]
  have hfinal : (τ / 8) * Gsum ≤ (P.globalObj w₀ - fInf) +
      64 * LF ^ 2 * τ ^ 3 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) + 8 * LF * τ ^ 2 * (E : ℝ) * V := by
    linarith only [hA_desc, hS_term, hD_term, hG_coeff, hD_coeff, hV_coeff]
  have hdiv := mul_le_mul_of_nonneg_left hfinal (by positivity : 0 ≤ 8 / (τ * (E : ℝ)))
  have hlhs : (8 / (τ * (E : ℝ))) * ((τ / 8) * Gsum) = ((E : ℝ)⁻¹) * Gsum := by
    field_simp [hτpos.ne', hEpos.ne']
  have hrhs : (8 / (τ * (E : ℝ))) * ((P.globalObj w₀ - fInf) +
        64 * LF ^ 2 * τ ^ 3 * (E : ℝ) * (D ^ 2 + 4 * σ ^ 2) + 8 * LF * τ ^ 2 * (E : ℝ) * V) =
      8 * (P.globalObj w₀ - fInf) / (η * (I : ℝ) * (P.K : ℝ) * (E : ℝ)) +
      512 * LF ^ 2 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (D ^ 2 + 4 * σ ^ 2) +
      64 * LF * η * (I : ℝ) * (P.K : ℝ) * V := by
    simp only [τ]; field_simp [hη.ne', hKpos.ne', hIpos.ne', hEpos.ne']; ring
  linarith only [hdiv, hlhs, hrhs]

end PairwiseEpochHelpers

section MainPairwiseTheorems

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [Fintype Z]

/-- General Theorem 2 (`thm:fed_pairwise`, `main.tex:1031-1040, 1877-2045`) for all
`1 ≤ M ≤ G₀`, making the finite-population client-sampling variance term
`2048 L_F η I finPopFactor G₀ M (C_ψ C_h)²` explicit. -/
theorem osfp_convergence_general {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D fInf : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D)
    {η : ℝ} (hη : 0 < η) {E I : ℕ} (hE : 1 ≤ E) (hI : 1 ≤ I) (w₀ : W)
    (hmin : ∀ w : W, fInf ≤ P.globalObj w)
    (hstep : pairwiseSmoothConst Lψ Lh Cψ Ch * (η * (P.K : ℝ) * (I : ℝ)) ≤ 1 / 100) :
    let LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
    ((E : ℝ)⁻¹) * ∑ e : Fin E,
      pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
        ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) ≤
      8 * (P.globalObj w₀ - fInf) / (η * (I : ℝ) * (P.K : ℝ) * (E : ℝ)) +
      512 * LF ^ 2 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (D ^ 2 + 4 * σ ^ 2) +
      1024 * LF * η * σ ^ 2 / (P.M : ℝ) +
      2048 * LF * η * (I : ℝ) * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 := by
  intro LF
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hIpos : (0 : ℝ) < I := Nat.cast_pos.mpr hI
  set V : ℝ := 16 * σ ^ 2 / ((P.K : ℝ) * (P.M : ℝ) * (I : ℝ)) +
    32 * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 / (P.K : ℝ)
  have hV_nn : 0 ≤ V := by
    have hfp := finPopFactor_nonneg hA.hMG
    positivity
  have h := osfp_convergence_of_anchorVar hA hη hE hI w₀ hmin hstep hV_nn
    (fun w => osfp_anchorGrad_var_le_general hA hI w)
  have halg : 64 * LF * η * (I : ℝ) * (P.K : ℝ) * V =
      1024 * LF * η * σ ^ 2 / (P.M : ℝ) +
      2048 * LF * η * (I : ℝ) * finPopFactor P.G₀ P.M * (Cψ * Ch) ^ 2 := by
    simp only [V]
    field_simp [hKpos.ne', hMpos.ne', hIpos.ne']
    ring
  linarith

/-- Theorem 2 (`thm:fed_pairwise`, `main.tex:1031-1040, 1877-2045`) under full-group participation
(`M = G₀`): Algorithm 3 (OSFP) satisfies the linear-speedup nonconvex convergence bound
`O((F(w₀) - fInf) / (η I K E) + L_F² η² I² K² (D² + σ²) + L_F η σ² / M)`. -/
theorem osfp_convergence_fullGroup {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D fInf : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (hfull : P.M = P.G₀)
    {η : ℝ} (hη : 0 < η) {E I : ℕ} (hE : 1 ≤ E) (hI : 1 ≤ I) (w₀ : W)
    (hmin : ∀ w : W, fInf ≤ P.globalObj w)
    (hstep : pairwiseSmoothConst Lψ Lh Cψ Ch * (η * (P.K : ℝ) * (I : ℝ)) ≤ 1 / 100) :
    let LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
    ((E : ℝ)⁻¹) * ∑ e : Fin E,
      pmfExp (P.osfpStageNoisePMF E I hA.hMG) (fun ω =>
        ‖gradient P.globalObj (P.osfpEpochIter η ω w₀ e.1)‖ ^ 2) ≤
      8 * (P.globalObj w₀ - fInf) / (η * (I : ℝ) * (P.K : ℝ) * (E : ℝ)) +
      512 * LF ^ 2 * η ^ 2 * (I : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (D ^ 2 + 4 * σ ^ 2) +
      1024 * LF * η * σ ^ 2 / (P.M : ℝ) := by
  intro LF
  have h := osfp_convergence_general hA hη hE hI w₀ hmin hstep
  have hzero : finPopFactor P.G₀ P.M = 0 := by rw [hfull]; exact finPopFactor_self P.G₀
  rw [hzero] at h
  simpa only [mul_zero, zero_mul, add_zero] using h

/-- Remark corollary to Theorem 2 (`main.tex:1041-1043, 2043-2045`):
with `η = c₁ ε² M`, `I = c₂ / (M K ε)`, and `E = c₃ / ε³`, the three terms of
`osfp_convergence_fullGroup` all scale as `O(ε²)`, the total iteration complexity is
`E K I = c₂ c₃ / (M ε⁴) = O(1 / (M ε⁴))` (linear speedup in `M`), and the communication cost is
`E K = c₃ K / ε³ = O(K / ε³)`. -/
theorem osfp_iteration_communication_complexity {Δ₀ LF D σ K M ε c₁ c₂ c₃ : ℝ}
    (hK : 0 < K) (hM : 0 < M) (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let η := c₁ * ε ^ 2 * M
    let I := c₂ / (M * K * ε)
    let E := c₃ / ε ^ 3
    8 * Δ₀ / (η * I * K * E) +
      512 * LF ^ 2 * η ^ 2 * I ^ 2 * K ^ 2 * (D ^ 2 + 4 * σ ^ 2) +
      1024 * LF * η * σ ^ 2 / M =
      (8 * Δ₀ / (c₁ * c₂ * c₃) + 512 * LF ^ 2 * c₁ ^ 2 * c₂ ^ 2 * (D ^ 2 + 4 * σ ^ 2) +
        1024 * LF * c₁ * σ ^ 2) * ε ^ 2 ∧
    E * K * I = (c₂ * c₃) / (M * ε ^ 4) ∧
    E * K = c₃ * K / ε ^ 3 := by
  intro η I E
  refine ⟨?_, ?_, ?_⟩
  · simp only [η, I, E]
    field_simp [hK.ne', hM.ne', hε.ne', hc₁.ne', hc₂.ne', hc₃.ne']
  · simp only [I, E]
    field_simp [hK.ne', hM.ne', hε.ne']
  · simp only [E]
    ring

/-- Theorem 3 (`thm:pairwise_PL`, `main.tex:1048-1052, 2049-2089`):
under `PairwiseAssumptions`, full-group participation (`M = G₀`), and the `μ`-PL condition on a set
`S` containing the iterates of Algorithm 4 (`cycpPairwisePMF`), halving the per-stage step-size,
drift, and noise budgets guarantees geometric decay
`𝔼[F(w_s) - fInf] ≤ Δ₀ / 2^s` and `𝔼‖∇ F(w_s)‖² ≤ 2 L_F Δ₀ / 2^s` at every stage `s ≤ Stages`. -/
theorem cycpPairwise_pl_convergence {P : FederatedPairwiseObj W Z} {Lψ Lh : NNReal}
    {Cψ Ch σ D μ fInf Δ₀ : ℝ} (hA : PairwiseAssumptions P Lψ Lh Cψ Ch σ D) (hfull : P.M = P.G₀)
    (hμ : 0 < μ) (hmin : ∀ w : W, fInf ≤ P.globalObj w)
    {S : Set W} (hPL : SatisfiesPLOn S μ P.globalObj fInf)
    (ηs : ℕ → ℝ) (Es Is : ℕ → ℕ) (hE : ∀ s, 1 ≤ Es s) (hI : ∀ s, 1 ≤ Is s)
    (hη : ∀ s, 0 < ηs s) (w₀ : W) (hΔ₀ : P.globalObj w₀ - fInf ≤ Δ₀) (Stages : ℕ)
    (hS_traj : ∀ s < Stages,
      ∀ w ∈ (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ s).support,
      ∀ ω : Fin (Es s + 1) → OsfpEpochSample P.K P.G₀ P.M (Is s) Z,
      ∀ e : Fin (Es s), P.osfpEpochIter (ηs s) ω w e.1 ∈ S)
    (hstep : ∀ s < Stages,
      pairwiseSmoothConst Lψ Lh Cψ Ch * (ηs s * (P.K : ℝ) * (Is s : ℝ)) ≤ 1 / 100)
    (hE_cond : ∀ s < Stages,
      24 ≤ μ * ηs s * (Is s : ℝ) * (P.K : ℝ) * (Es s : ℝ))
    (hdrift_cond : ∀ s < Stages,
      256 * (pairwiseSmoothConst Lψ Lh Cψ Ch) ^ 2 * (ηs s) ^ 2 *
        (Is s : ℝ) ^ 2 * (P.K : ℝ) ^ 2 * (D ^ 2 + 4 * σ ^ 2) / μ ≤ (1 / 6) * (Δ₀ / 2 ^ s))
    (hnoise_cond : ∀ s < Stages,
      512 * pairwiseSmoothConst Lψ Lh Cψ Ch * ηs s * σ ^ 2 / (μ * (P.M : ℝ)) ≤
        (1 / 6) * (Δ₀ / 2 ^ s)) :
    pmfExpInf (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ Stages) (fun w => P.globalObj w - fInf) ≤
      Δ₀ / 2 ^ Stages ∧
    pmfExpInf (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ Stages)
      (fun w => ‖gradient P.globalObj w‖ ^ 2) ≤
      2 * pairwiseSmoothConst Lψ Lh Cψ Ch * (Δ₀ / 2 ^ Stages) := by
  have hKpos : (0 : ℝ) < P.K := Nat.cast_pos.mpr hA.hK
  have hMpos : (0 : ℝ) < P.M := Nat.cast_pos.mpr hA.hM1
  have hsm := hA.globalObj_isSmooth
  set LF : ℝ := pairwiseSmoothConst Lψ Lh Cψ Ch
  have hLFnn : 0 ≤ LF := pairwiseSmoothConst_nonneg hA.hCψ_nonneg
  have hind : ∀ s ≤ Stages,
      pmfExpInf (P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ s) (fun w => P.globalObj w - fInf) ≤
        Δ₀ / 2 ^ s := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [P.cycpPairwisePMF_zero, pmfExpInf_pure]
      simpa only [pow_zero, div_one] using hΔ₀
    | succ k ih =>
      intro hkS
      have hklt : k < Stages := Nat.lt_of_succ_le hkS
      have ihk := ih (Nat.le_of_lt hklt)
      set pk := P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ k
      have hpk_fin := P.support_finite_cycpPairwisePMF ηs Es Is hE hA.hMG w₀ k
      rw [P.cycpPairwisePMF_succ, pmfExpInf_bind_of_finite pk hpk_fin _
        (fun w => P.support_finite_osfpRandOutputPMF _ _ _ _ _ w)]
      have hone : ∀ w ∈ pk.support,
          pmfExpInf (P.osfpRandOutputPMF (ηs k) (Es k) (Is k) (hE k) hA.hMG w)
            (fun u => P.globalObj u - fInf) ≤
          (1 / 6) * (P.globalObj w - fInf) + (1 / 3) * (Δ₀ / 2 ^ k) := fun w hw => by
        rw [P.pmfExpInf_osfpRandOutputPMF]
        have hEpos : (0 : ℝ) < Es k := Nat.cast_pos.mpr (hE k)
        have hIpos : (0 : ℝ) < Is k := Nat.cast_pos.mpr (hI k)
        have hpl_step : ((Es k : ℝ)⁻¹) * ∑ e : Fin (Es k),
              pmfExp (P.osfpStageNoisePMF (Es k) (Is k) hA.hMG)
                (fun ω => P.globalObj (P.osfpEpochIter (ηs k) ω w e.1) - fInf) ≤
            (2 * μ)⁻¹ * (((Es k : ℝ)⁻¹) * ∑ e : Fin (Es k),
              pmfExp (P.osfpStageNoisePMF (Es k) (Is k) hA.hMG)
                (fun ω => ‖gradient P.globalObj (P.osfpEpochIter (ηs k) ω w e.1)‖ ^ 2)) := by
          have hpt : ∀ e : Fin (Es k),
              pmfExp (P.osfpStageNoisePMF (Es k) (Is k) hA.hMG)
                (fun ω => P.globalObj (P.osfpEpochIter (ηs k) ω w e.1) - fInf) ≤
              (2 * μ)⁻¹ * pmfExp (P.osfpStageNoisePMF (Es k) (Is k) hA.hMG)
                (fun ω => ‖gradient P.globalObj (P.osfpEpochIter (ηs k) ω w e.1)‖ ^ 2) :=
            fun e => by
            rw [← pmfExp_const_mul]
            refine pmfExp_mono _ fun ω => ?_
            have hmem : P.osfpEpochIter (ηs k) ω w e.1 ∈ S := hS_traj k hklt w hw ω e
            have hpl := hPL.apply hmem
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          have hsum := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt e
          rw [← Finset.mul_sum] at hsum
          have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hEpos.le)
          linarith
        have hconv := osfp_convergence_fullGroup hA hfull (hη k) (hE k) (hI k) w hmin
          (hstep k hklt)
        have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ (2 * μ)⁻¹)
        have hterm1 : (2 * μ)⁻¹ * (8 * (P.globalObj w - fInf) /
              (ηs k * (Is k : ℝ) * (P.K : ℝ) * (Es k : ℝ))) ≤
            (1 / 6) * (P.globalObj w - fInf) := by
          have hden : 0 < ηs k * (Is k : ℝ) * (P.K : ℝ) * (Es k : ℝ) := by
            have := hη k; positivity
          have hgap : 0 ≤ P.globalObj w - fInf := sub_nonneg.mpr (hmin w)
          have hrew : (2 * μ)⁻¹ * (8 * (P.globalObj w - fInf) /
                (ηs k * (Is k : ℝ) * (P.K : ℝ) * (Es k : ℝ))) =
              (4 / (μ * ηs k * (Is k : ℝ) * (P.K : ℝ) * (Es k : ℝ))) * (P.globalObj w - fInf) := by
            field_simp [hμ.ne', hden.ne']
            ring
          rw [hrew]
          refine mul_le_mul_of_nonneg_right ?_ hgap
          rw [div_le_iff₀ (by have := hη k; positivity)]
          linarith [hE_cond k hklt]
        have hterm2 : (2 * μ)⁻¹ * (512 * LF ^ 2 * (ηs k) ^ 2 * (Is k : ℝ) ^ 2 * (P.K : ℝ) ^ 2 *
              (D ^ 2 + 4 * σ ^ 2)) ≤ (1 / 6) * (Δ₀ / 2 ^ k) := by
          have hrew : (2 * μ)⁻¹ * (512 * LF ^ 2 * (ηs k) ^ 2 * (Is k : ℝ) ^ 2 * (P.K : ℝ) ^ 2 *
                (D ^ 2 + 4 * σ ^ 2)) =
              256 * LF ^ 2 * (ηs k) ^ 2 * (Is k : ℝ) ^ 2 * (P.K : ℝ) ^ 2 *
                (D ^ 2 + 4 * σ ^ 2) / μ := by field_simp [hμ.ne']; ring
          rw [hrew]
          exact hdrift_cond k hklt
        have hterm3 : (2 * μ)⁻¹ * (1024 * LF * ηs k * σ ^ 2 / (P.M : ℝ)) ≤
            (1 / 6) * (Δ₀ / 2 ^ k) := by
          have hrew : (2 * μ)⁻¹ * (1024 * LF * ηs k * σ ^ 2 / (P.M : ℝ)) =
              512 * LF * ηs k * σ ^ 2 / (μ * (P.M : ℝ)) := by
            field_simp [hμ.ne', hMpos.ne']; ring
          rw [hrew]
          exact hnoise_cond k hklt
        linarith
      have havg := pmfExpInf_mono pk hpk_fin hone
      rw [pmfExpInf_add pk hpk_fin, pmfExpInf_const_mul pk hpk_fin,
        pmfExpInf_const pk hpk_fin] at havg
      have hpow : Δ₀ / 2 ^ (k + 1) = (1 / 2) * (Δ₀ / 2 ^ k) := by
        rw [pow_succ]; ring
      linarith
  have hsub := hind Stages le_rfl
  refine ⟨hsub, ?_⟩
  set pS := P.cycpPairwisePMF ηs Es Is hE hA.hMG w₀ Stages
  have hpS_fin := P.support_finite_cycpPairwisePMF ηs Es Is hE hA.hMG w₀ Stages
  have hgrad_le : pmfExpInf pS (fun w => ‖gradient P.globalObj w‖ ^ 2) ≤
      pmfExpInf pS (fun w => 2 * LF * (P.globalObj w - fInf)) :=
    pmfExpInf_mono pS hpS_fin fun w _ => hsm.norm_gradient_sq_le hmin w
  rw [pmfExpInf_const_mul pS hpS_fin] at hgrad_le
  exact le_trans hgrad_le (mul_le_mul_of_nonneg_left hsub (by positivity))

/-- Logarithmic stage count sufficiency for Theorem 3 (`main.tex:2076`):
`Δ₀ / 2^S ≤ ε` whenever `Real.log (Δ₀ / ε) / Real.log 2 ≤ S`. -/
theorem cycpPairwise_pl_stage_count_suffices {Δ₀ ε : ℝ} (hΔ₀ : 0 < Δ₀) (hε : 0 < ε) {S : ℕ}
    (hS : Real.log (Δ₀ / ε) / Real.log 2 ≤ (S : ℝ)) :
    Δ₀ / 2 ^ S ≤ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : Real.log (Δ₀ / ε) ≤ (S : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right hS hlog2.le
    rwa [div_mul_cancel₀ _ hlog2.ne'] at h1
  have hexp : Δ₀ / ε ≤ (2 : ℝ) ^ S := by
    have hpow : (2 : ℝ) ^ S = Real.exp ((S : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rw [← Real.exp_log (div_pos hΔ₀ hε), hpow]
    exact Real.exp_le_exp.mpr hmul
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ S)]
  rw [div_le_iff₀ hε] at hexp
  linarith

/-- Total iteration complexity of Theorem 3 (`main.tex:1051, 2074-2081`):
with `η_s = c_η μ M (Δ₀ / 2^s)` and `E_s K I_s = 24 / (μ η_s)`, the cumulative iteration count over
`S` stages satisfies `∑_{s=0}^{S-1} E_s K I_s ≤ 24 / (c_η μ² M (Δ₀ / 2^S)) = O(1 / (μ² M ε))`. -/
theorem cycpPairwise_pl_iteration_complexity {cη μ M Δ₀ : ℝ}
    (hcη : 0 < cη) (hμ : 0 < μ) (hM : 0 < M) (hΔ₀ : 0 < Δ₀) (S : ℕ) :
    ∑ s ∈ Finset.range S, 24 / (μ * (cη * μ * M * (Δ₀ / 2 ^ s))) ≤
      24 / (cη * μ ^ 2 * M * (Δ₀ / 2 ^ S)) := by
  have hterm : ∀ s : ℕ,
      24 / (μ * (cη * μ * M * (Δ₀ / 2 ^ s))) = (24 / (cη * μ ^ 2 * M * Δ₀)) * (2 : ℝ) ^ s :=
    fun s => by
      field_simp [hcη.ne', hμ.ne', hM.ne', hΔ₀.ne', (by positivity : (0 : ℝ) < 2 ^ s).ne']
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeom : ∑ s ∈ Finset.range S, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ S := by
    have h := mul_geom_sum (2 : ℝ) S
    linarith
  have hm := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 24 / (cη * μ ^ 2 * M * Δ₀))
  have hrhs : (24 / (cη * μ ^ 2 * M * Δ₀)) * (2 : ℝ) ^ S =
      24 / (cη * μ ^ 2 * M * (Δ₀ / 2 ^ S)) := by
    field_simp [hcη.ne', hμ.ne', hM.ne', hΔ₀.ne', (by positivity : (0 : ℝ) < 2 ^ S).ne']
  linarith

/-- Total communication complexity of Theorem 3 (`main.tex:1051, 2074-2088`):
with `η_s = c_η μ M (Δ₀ / 2^s)`, `I_s = c_I / (K √(M η_s))`, and `E_s = 24 / (μ η_s I_s K)`, the
cumulative communication cost over `S` stages satisfies
`∑_{s=0}^{S-1} E_s K ≤ 72 K / (c_I √c_η μ^{3/2} √(Δ₀ / 2^S)) = O(K / (μ^{3/2} ε^{1/2}))`. -/
theorem cycpPairwise_pl_communication_complexity {cη cI μ K M Δ₀ : ℝ}
    (hcη : 0 < cη) (hcI : 0 < cI) (hμ : 0 < μ) (hK : 0 < K) (hM : 0 < M) (hΔ₀ : 0 < Δ₀) (S : ℕ) :
    ∑ s ∈ Finset.range S,
        (24 / (μ * (cη * μ * M * (Δ₀ / 2 ^ s)) *
          (cI / (K * Real.sqrt (M * (cη * μ * M * (Δ₀ / 2 ^ s))))) * K)) * K ≤
      72 * K / (cI * Real.sqrt cη * (μ * Real.sqrt μ) * Real.sqrt (Δ₀ / 2 ^ S)) := by
  have hsqrt_pow2 : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k => by
    induction k with
    | zero => simp only [pow_zero, Real.sqrt_one]
    | succ r ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
  have hterm : ∀ s : ℕ,
      (24 / (μ * (cη * μ * M * (Δ₀ / 2 ^ s)) *
        (cI / (K * Real.sqrt (M * (cη * μ * M * (Δ₀ / 2 ^ s))))) * K)) * K =
      (24 * K / (cI * Real.sqrt cη * (μ * Real.sqrt μ) * Real.sqrt Δ₀)) * (Real.sqrt 2) ^ s := by
    intro s
    have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    have hsq_M : Real.sqrt (M * (cη * μ * M * (Δ₀ / 2 ^ s))) =
        M * Real.sqrt cη * Real.sqrt μ * Real.sqrt Δ₀ / (Real.sqrt 2) ^ s := by
      have hre : M * (cη * μ * M * (Δ₀ / 2 ^ s)) = M ^ 2 * (cη * μ * Δ₀ / 2 ^ s) := by ring
      rw [hre, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul hcη.le, hsqrt_pow2 s]
      ring
    have hsq_2 : ((Real.sqrt 2) ^ s) ^ 2 = (2 : ℝ) ^ s := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [hsq_M]
    field_simp [hcη.ne', hcI.ne', hμ.ne', hK.ne', hM.ne', hΔ₀.ne', h2s.ne',
      (by positivity : Real.sqrt cη ≠ 0), (by positivity : Real.sqrt μ ≠ 0),
      (by positivity : Real.sqrt Δ₀ ≠ 0), (by positivity : (Real.sqrt 2) ^ s ≠ 0)]
    rw [Real.sq_sqrt hcη.le, Real.sq_sqrt hμ.le, Real.sq_sqrt hΔ₀.le, hsq_2]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hgeom : ∑ s ∈ Finset.range S, (Real.sqrt 2) ^ s ≤ 3 * (Real.sqrt 2) ^ S := by
    have hsum : (∑ s ∈ Finset.range S, (Real.sqrt 2) ^ s) * (Real.sqrt 2 - 1) =
        (Real.sqrt 2) ^ S - 1 := by linarith [mul_geom_sum (Real.sqrt 2) S]
    have hgt : (1 / 3 : ℝ) ≤ Real.sqrt 2 - 1 := by
      have h4 : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range S, (Real.sqrt 2) ^ s :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (Real.sqrt_nonneg 2) _
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hgeom
    (by positivity : 0 ≤ 24 * K / (cI * Real.sqrt cη * (μ * Real.sqrt μ) * Real.sqrt Δ₀))
  have hrhs : (24 * K / (cI * Real.sqrt cη * (μ * Real.sqrt μ) * Real.sqrt Δ₀)) *
        (3 * (Real.sqrt 2) ^ S) =
      72 * K / (cI * Real.sqrt cη * (μ * Real.sqrt μ) * Real.sqrt (Δ₀ / 2 ^ S)) := by
    rw [Real.sqrt_div hΔ₀.le, hsqrt_pow2 S]
    field_simp [hcI.ne', hμ.ne', (by positivity : Real.sqrt cη ≠ 0),
      (by positivity : Real.sqrt μ ≠ 0), (by positivity : Real.sqrt Δ₀ ≠ 0),
      (by positivity : (Real.sqrt 2) ^ S ≠ 0)]; ring
  linarith

end MainPairwiseTheorems

end Papers.arxiv_2601_01649
