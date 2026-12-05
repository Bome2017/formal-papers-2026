module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Lipardi, David Mestel, Georgios
   Stamoulis, "Product-State Approximation Algorithms for the Transverse Field Ising Model",
   arXiv:2601.13106, https://arxiv.org/abs/2601.13106. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_13106.Model
public import Papers.arxiv_2601_13106.SocSdp
import CslibFrontier.Foundations.Analysis.Normed.UnitSphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Remarks (Frustration & MaxCut) and Section 3 Warm-Up `0.7154` Algorithm

This module formalizes Remarks 2–3 of Section 2 (cycle frustration and the MaxCut special case,
together with a counterexample to the literal sign `J_e = -1` in Remark 3) and the full Section 3
warm-up two-candidate product-state approximation algorithm of *Product-State Approximation
Algorithms for the Transverse Field Ising Model* (`arXiv:2601.13106`).

## Main definitions

* `weightedMaxCut`: weighted MaxCut value of an undirected graph.
* `fieldProductState`: the transverse-field product state `|+⟩^⊗n` (Field Solution).
* `signedMaxCutSdpVal`: semidefinite relaxation objective for `H_Z` (signed MaxCut).
* `isingRoundedState`: `Z`-basis hyperplane-rounded product state (Ising Solution).
* `warmupRatio`: the warm-up approximation factor `1 - 1 / (4 α_GW) ≈ 0.7154`.

## Main results

* `frustrated_walk_no_gauge`: Section 2, Remark 2 (cycle frustration invariant).
* `maxEigenvalue_antiferro_eq_maxCut`, `ferro_triangle_ne_maxCut`: Section 2, Remark 3 (repaired
  antiferromagnetic `J_e = +1` identity and counterexample for literal `J_e = -1`).
* `expectVal_fieldProductState`, `fieldProductState_lower_bound`: `SOL^F ≥ OPT_Z / 2 + H`.
* `isingRoundedState_expected_lower_bound`, `exists_isingProductState_lower_bound`:
  `SOL^I ≥ α_GW · OPT_Z + H / 2` via Goemans–Williamson hyperplane rounding.
* `warmup_two_candidate_approx`, `warmup_two_candidate_expected_approx`,
  `warmupRatio_bounds`: Theorem 1 (`main.tex:268-323`), achieving
  `1 - 1 / (4 α_GW) ∈ (0.71544, 0.71545)`.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset MeasureTheory ProbabilityTheory Real Set Cslib.Quantum Cslib.BitString
open Cslib.Algorithms.Lean.MaxCut
open scoped RealInnerProductSpace

/-! ### Section 2, Remarks 2 and 3 (Frustration and MaxCut) -/

/-- **Section 2, Remark 2 (cycle frustration invariant)**: if the product of couplings along a
closed walk is `-1`, then no `±1` gauge transformation `σ : V → ℝ` can satisfy
`σ i * σ j * J s(i, j) = 1` on every edge of the walk. -/
theorem frustrated_walk_no_gauge {V : Type*} (J : Sym2 V → ℝ) {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hfrust : (p.edges.map J).prod = -1) :
    ¬ ∃ σ : V → ℝ, (∀ v, σ v = 1 ∨ σ v = -1) ∧
      ∀ e ∈ p.edges,
        Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ e * J e = 1 := by
  rintro ⟨σ, hσ, hgauge⟩
  have hprod_one : (p.edges.map (fun e ↦
      Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ e * J e)).prod = 1 :=
    List.prod_eq_one fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
      exact hgauge e he
  have hprod_split :
      (p.edges.map (fun e ↦
        Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ e * J e)).prod =
      (p.edges.map (fun e ↦
        Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ e)).prod *
      (p.edges.map J).prod := by
    induction p.edges with
    | nil => simp
    | cons e es ih => simp [ih]; ring
  have hwalk_prod : ∀ {a b : V} (q : G.Walk a b),
      (q.edges.map (fun e ↦
        Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ e)).prod = σ a * σ b := by
    intro a b q
    induction q with
    | @nil x =>
      simp only [SimpleGraph.Walk.edges_nil, List.map_nil, List.prod_nil]
      rcases hσ x with h | h <;> rw [h] <;> norm_num
    | @cons x y z _ q ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons, Sym2.lift_mk, ih]
      have hsq : σ y * σ y = 1 := by rcases hσ y with h1 | h1 <;> rw [h1] <;> norm_num
      calc σ x * σ y * (σ y * σ z) = σ x * (σ y * σ y) * σ z := by ring
        _ = σ x * σ z := by rw [hsq, mul_one]
  have hself : σ u * σ u = 1 := by rcases hσ u with h | h <;> rw [h] <;> norm_num
  rw [hprod_split, hwalk_prod p, hself, hfrust] at hprod_one
  norm_num at hprod_one

section MaxCutAndWarmup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted MaxCut value of an undirected edge set with weights `w`. -/
def weightedMaxCut (edges : Finset (Sym2 V)) (w : Sym2 V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun z : V → Bool ↦
    ∑ e ∈ edges,
      if Sym2.lift ⟨fun i j ↦ decide (z i ≠ z j),
        fun _ _ ↦ by simp [ne_comm]⟩ e then w e else 0

/-- **Section 2, Remark 3 (repaired sign)**: when all field weights vanish (`h = 0`) and all
couplings are antiferromagnetic (`J_e = +1`), `λ_max(H_TFIM') = MaxCut(G)`. -/
theorem maxEigenvalue_antiferro_eq_maxCut (inst : TFIMInstance V)
    (hh : ∀ i, inst.h i = 0) (hJ : ∀ e ∈ inst.edges, inst.J e = 1) :
    tfimOpt inst = weightedMaxCut inst.edges inst.w := by
  rw [tfimOpt_eq_tfimOptZ_of_h_eq_zero inst hh, tfimOptZ_eq_sup_classicalZObj, weightedMaxCut]
  congr 1; funext z
  rw [classicalZObj_eq]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [hJ e he, one_mul]
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    cases z i <;> cases z j <;> simp [signVal]

/-- **Counterexample to the literal sign `J_e = -1` in Section 2, Remark 3**: on the unweighted
triangle `K_3` with `h = 0` and `J_e = -1`, `λ_max(H_TFIM') = 3` whereas `MaxCut(K_3) = 2`. -/
theorem ferro_triangle_ne_maxCut :
    let inst : TFIMInstance (Fin 3) := {
      edges := {s(0, 1), s(1, 2), s(0, 2)}
      loopless := by decide
      w := fun _ ↦ 1
      w_nonneg := fun _ _ ↦ zero_le_one
      J := fun _ ↦ -1
      J_sign := fun _ _ ↦ Or.inr rfl
      h := fun _ ↦ 0
      h_nonneg := fun _ ↦ le_rfl
    }
    tfimOpt inst = 3 ∧ weightedMaxCut inst.edges inst.w = 2 ∧
      tfimOpt inst ≠ weightedMaxCut inst.edges inst.w := by
  intro inst
  have hopt : tfimOpt inst = tfimOptZ inst :=
    tfimOpt_eq_tfimOptZ_of_h_eq_zero inst (fun _ ↦ rfl)
  have hne1 : s((0 : Fin 3), 1) ∉ ({s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  have hne2 : s((1 : Fin 3), 2) ∉ ({s(0, 2)} : Finset (Sym2 (Fin 3))) := by decide
  have h3 : tfimOpt inst = 3 := by
    rw [hopt, tfimOptZ_eq_sup_classicalZObj]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun z _ ↦ ?_
      rw [classicalZObj_eq]
      change ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _ ≤ 3
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      simp only [inst, Sym2.lift_mk]
      cases z 0 <;> cases z 1 <;> cases z 2 <;> simp [signVal] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' (classicalZObj inst) (Finset.mem_univ (fun _ ↦ false)))
      rw [classicalZObj_eq]
      change (3 : ℝ) ≤ ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      simp [inst, signVal]; norm_num
  have h2 : weightedMaxCut inst.edges inst.w = 2 := by
    unfold weightedMaxCut
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun z _ ↦ ?_
      change ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _ ≤ 2
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      simp only [inst, Sym2.lift_mk, decide_eq_true_eq]
      cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num
    · let z₀ : Fin 3 → Bool := fun k ↦ decide (k = 0)
      refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ z₀))
      change (2 : ℝ) ≤ ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))), _
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
      simp only [inst, Sym2.lift_mk, z₀]
      norm_num
  exact ⟨h3, h2, by rw [h3, h2]; norm_num⟩

end MaxCutAndWarmup

/-! ### Section 3: The Field Solution `|+⟩^⊗n` -/

/-- The Field Solution product state `ρ^F = |+⟩⟨+|^⊗n` (Bloch vector `(1, 0, 0)` on each qubit). -/
noncomputable def fieldProductState (V : Type*) [Fintype V] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  productState (fun _ : V ↦ blochState 1 0 0)

section WarmupSection

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `fieldProductState V` is a valid product state. -/
theorem isProductState_fieldProductState : IsProductState (fieldProductState V) :=
  isProductState_productState fun _ ↦ (isDensityMatrix_blochState_iff 1 0 0).mpr (by norm_num)

/-- `fieldProductState V` satisfies every field projector `⟨Π_i^X⟩ = 1`. -/
theorem expectVal_fieldProductState_projX (i : V) :
    expectVal (fieldProductState V) (projX i) = 1 := by
  have hσ : ∀ k : V, IsDensityMatrix (blochState 1 0 0) := fun _ ↦
    (isDensityMatrix_blochState_iff 1 0 0).mpr (by norm_num)
  rw [expectVal_projX (isProductState_fieldProductState.isDensityMatrix), fieldProductState,
    expectVal_productState_pauliXAt hσ i, expectVal_blochState_pauliX]
  norm_num

/-- `fieldProductState V` achieves `⟨Π_e^Z⟩ = 1/2` on every edge `e = {i, j}` (`i ≠ j`). -/
theorem expectVal_fieldProductState_projZ (Jij : ℝ) {e : Sym2 V} (he : ¬ e.IsDiag) :
    expectVal (fieldProductState V) (projZ Jij e) = 1 / 2 := by
  have hσ : ∀ k : V, IsDensityMatrix (blochState 1 0 0) := fun _ ↦
    (isDensityMatrix_blochState_iff 1 0 0).mpr (by norm_num)
  rw [expectVal_projZ (isProductState_fieldProductState.isDensityMatrix), fieldProductState]
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using he
    rw [pauliZZ_mk, expectVal_productState_pauliZAt_mul hσ hij, expectVal_blochState_pauliZ]
    ring

/-- Exact energy of the Field Solution: `SOL^F = (1/2) ∑ w_e + H`. -/
theorem expectVal_fieldProductState (inst : TFIMInstance V) :
    expectVal (fieldProductState V) (hamiltonianTFIM' inst) =
      edgeWeightSum inst / 2 + fieldWeightSum inst := by
  rw [expectVal_hamiltonianTFIM', expectVal_hamiltonianZ, expectVal_hamiltonianX,
    edgeWeightSum_eq, fieldWeightSum_eq, Finset.sum_div]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [expectVal_fieldProductState_projZ (inst.J e) (inst.loopless e he)]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expectVal_fieldProductState_projX i, mul_one]

/-- Section 3 lower bound for the Field Solution: `SOL^F ≥ OPT_Z / 2 + H`. -/
theorem fieldProductState_lower_bound (inst : TFIMInstance V) :
    tfimOptZ inst / 2 + fieldWeightSum inst ≤
      expectVal (fieldProductState V) (hamiltonianTFIM' inst) := by
  rw [expectVal_fieldProductState]
  linarith [tfimOptZ_le_edgeWeightSum inst]

/-! ### Section 3: The Ising Solution via signed MaxCut Goemans–Williamson rounding -/

/-- Semidefinite relaxation objective for the Ising part `H_Z` (signed MaxCut). -/
noncomputable def signedMaxCutSdpVal {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (inst : TFIMInstance V) (u : V → F) : ℝ :=
  ∑ e ∈ inst.edges, inst.w e *
    ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ ⟪u i, u j⟫, fun _ _ ↦ real_inner_comm _ _⟩ e) / 2)

/-- Pure `Z`-basis product state from hyperplane rounding unit vectors `u` with Gaussian `g`. -/
noncomputable def isingRoundedState {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (u : V → F) (g : F) : Matrix (V → Bool) (V → Bool) ℂ :=
  productState (fun i ↦ blochState 0 0 (hyperplaneSign u g i))

omit [DecidableEq V] in
/-- `isingRoundedState u g` is a valid product state. -/
theorem isProductState_isingRoundedState {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : V → F) (g : F) :
    IsProductState (isingRoundedState u g) :=
  isProductState_productState fun i ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)

/-- Every `Z`-basis product state satisfies `⟨Π_i^X⟩ = 1/2`. -/
theorem expectVal_isingRoundedState_projX {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : V → F) (g : F) (i : V) :
    expectVal (isingRoundedState u g) (projX i) = 1 / 2 := by
  have hσ : ∀ k, IsDensityMatrix (blochState 0 0 (hyperplaneSign u g k)) := fun k ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)
  rw [expectVal_projX (isProductState_isingRoundedState u g).isDensityMatrix, isingRoundedState,
    expectVal_productState_pauliXAt hσ i, expectVal_blochState_pauliX]
  norm_num

/-- Field contribution of `isingRoundedState u g` equals `H / 2`. -/
theorem expectVal_isingRoundedState_hamiltonianX {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (inst : TFIMInstance V) (u : V → F) (g : F) :
    expectVal (isingRoundedState u g) (hamiltonianX inst) = fieldWeightSum inst / 2 := by
  rw [expectVal_hamiltonianX, fieldWeightSum_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [expectVal_isingRoundedState_projX u g i]
  ring

/-- Ising contribution of `isingRoundedState u g` in terms of hyperplane signs `s_i s_j`. -/
theorem expectVal_isingRoundedState_hamiltonianZ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (inst : TFIMInstance V) (u : V → F) (g : F) :
    expectVal (isingRoundedState u g) (hamiltonianZ inst) =
      ∑ e ∈ inst.edges, inst.w e *
        ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ hyperplaneSign u g i * hyperplaneSign u g j,
          fun _ _ ↦ mul_comm _ _⟩ e) / 2) := by
  have hσ : ∀ k, IsDensityMatrix (blochState 0 0 (hyperplaneSign u g k)) := fun k ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)
  rw [expectVal_hamiltonianZ]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [expectVal_projZ (isProductState_isingRoundedState u g).isDensityMatrix, isingRoundedState]
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using inst.loopless _ he
    rw [pauliZZ_mk, expectVal_productState_pauliZAt_mul hσ hij, expectVal_blochState_pauliZ,
      expectVal_blochState_pauliZ, Sym2.lift_mk]

/-- Integrability of `g ↦ ⟨H_Z⟩_{ρ^I(g)}` under any finite measure. -/
theorem integrable_expectVal_isingRoundedState_hamiltonianZ {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (u : V → F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (isingRoundedState u g) (hamiltonianZ inst)) μ := by
  simp_rw [expectVal_isingRoundedState_hamiltonianZ]
  refine integrable_finsetSum inst.edges fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk]
    exact (((integrable_const (1 : ℝ)).sub
      ((integrable_hyperplaneSign_mul u i j μ).const_mul (inst.J s(i, j)))).div_const 2).const_mul
      (inst.w s(i, j))

/-- Integrability of `g ↦ ⟨H_TFIM'⟩_{ρ^I(g)}` under any finite measure. -/
theorem integrable_expectVal_isingRoundedState {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (u : V → F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (isingRoundedState u g) (hamiltonianTFIM' inst)) μ := by
  simp_rw [expectVal_hamiltonianTFIM', expectVal_isingRoundedState_hamiltonianX]
  exact (integrable_expectVal_isingRoundedState_hamiltonianZ inst u μ).add (integrable_const _)

/-- Expected Ising energy of hyperplane rounding is at least `α_GW` times the signed MaxCut SDP
objective. -/
theorem alphaGW_mul_signedMaxCutSdpVal_le_integral {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) {u : V → F} (hu : ∀ i, ‖u i‖ = 1) :
    alphaGW * signedMaxCutSdpVal inst u ≤
      ∫ g, expectVal (isingRoundedState u g) (hamiltonianZ inst) ∂stdGaussian F := by
  simp_rw [expectVal_isingRoundedState_hamiltonianZ]
  rw [integral_finsetSum inst.edges fun e _ ↦ by
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      exact (((integrable_const (1 : ℝ)).sub
        ((integrable_hyperplaneSign_mul u i j (stdGaussian F)).const_mul
          (inst.J s(i, j)))).div_const 2).const_mul (inst.w s(i, j))]
  rw [signedMaxCutSdpVal, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk]
    have hmul : ∫ g, inst.w s(i, j) *
          ((1 - inst.J s(i, j) * (hyperplaneSign u g i * hyperplaneSign u g j)) / 2)
          ∂stdGaussian F =
        inst.w s(i, j) * ((1 - inst.J s(i, j) * grothendieckK ⟪u i, u j⟫) / 2) := by
      rw [integral_const_mul, integral_div,
        integral_sub (integrable_const 1)
          ((integrable_hyperplaneSign_mul u i j (stdGaussian F)).const_mul _),
        integral_const_mul, grothendieck_identity hu i j]
      simp [probReal_univ]
    rw [hmul]
    set t : ℝ := -inst.J s(i, j) * ⟪u i, u j⟫
    have hcs : |⟪u i, u j⟫| ≤ 1 := by
      simpa [hu i, hu j] using abs_real_inner_le_norm (u i) (u j)
    have ht_abs : |t| ≤ 1 := by
      rw [show t = -inst.J s(i, j) * ⟪u i, u j⟫ from rfl, abs_mul, abs_neg, inst.abs_J he, one_mul]
      exact hcs
    have hK_eq : -inst.J s(i, j) * grothendieckK ⟪u i, u j⟫ = grothendieckK t := by
      rcases inst.J_sign _ he with hJ | hJ <;> simp [t, hJ, grothendieckK_neg]
    have hgw := alphaGW_mul_le_one_add_grothendieckK (abs_le.mp ht_abs).1 (abs_le.mp ht_abs).2
    have h1 : (1 - inst.J s(i, j) * grothendieckK ⟪u i, u j⟫) / 2 = (1 + grothendieckK t) / 2 := by
      linarith
    have h2 : (1 - inst.J s(i, j) * ⟪u i, u j⟫) / 2 = (1 + t) / 2 := by
      simp only [t]; ring
    rw [h1, h2]
    have hw := inst.w_nonneg _ he
    nlinarith

/-- Any optimal vector solution to the signed MaxCut SDP upper-bounds `OPT_Z`. -/
theorem tfimOptZ_le_signedMaxCutSdpVal_of_isMaxOn {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [Nontrivial F] (inst : TFIMInstance V) {u : V → F}
    (hopt : IsMaxOn (signedMaxCutSdpVal inst) { v | ∀ i, ‖v i‖ = 1 } u) :
    tfimOptZ inst ≤ signedMaxCutSdpVal inst u := by
  rw [tfimOptZ_eq_sup_classicalZObj]
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : F)
  let u₀ : F := ‖e₀‖⁻¹ • e₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
  refine Finset.sup'_le _ _ fun z _ ↦ ?_
  let v : V → F := fun i ↦ signVal (z i) • u₀
  have hv : ∀ i, ‖v i‖ = 1 := fun i ↦ by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_signVal, hu₀, mul_one]
  have hval : classicalZObj inst z = signedMaxCutSdpVal inst v := by
    rw [classicalZObj_eq, signedMaxCutSdpVal]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk, v, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
      ring
  rw [hval]
  exact isMaxOn_iff.mp hopt v hv

/-- Existence of an optimal unit-vector solution to the signed MaxCut SDP in any nontrivial
finite-dimensional real inner product space `F`. -/
theorem exists_isMaxOn_signedMaxCutSdpVal {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] (inst : TFIMInstance V) :
    ∃ u : V → F, (∀ i, ‖u i‖ = 1) ∧
      IsMaxOn (signedMaxCutSdpVal inst) { v | ∀ i, ‖v i‖ = 1 } u := by
  have hcont : Continuous (signedMaxCutSdpVal inst (F := F)) := by
    unfold signedMaxCutSdpVal
    classical
    induction inst.edges using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert e s he ih =>
      have h1 : (fun u : V → F ↦ ∑ x ∈ insert e s, inst.w x *
          ((1 - inst.J x * Sym2.lift ⟨fun i j ↦ ⟪u i, u j⟫,
            fun _ _ ↦ real_inner_comm _ _⟩ x) / 2)) =
          fun u ↦ inst.w e * ((1 - inst.J e * Sym2.lift ⟨fun i j ↦ ⟪u i, u j⟫,
            fun _ _ ↦ real_inner_comm _ _⟩ e) / 2) +
            ∑ x ∈ s, inst.w x * ((1 - inst.J x * Sym2.lift ⟨fun i j ↦ ⟪u i, u j⟫,
              fun _ _ ↦ real_inner_comm _ _⟩ x) / 2) :=
        funext fun u ↦ Finset.sum_insert he
      rw [h1]
      refine Continuous.add ?_ ih
      induction e using Sym2.ind with
      | _ i j => simp only [Sym2.lift_mk]; fun_prop
  exact NormedSpace.exists_isMaxOn_unitSphereFun hcont

/-- Section 3 expected lower bound for the Ising Solution:
`E[SOL^I] ≥ α_GW · OPT_Z + H / 2`. -/
theorem isingRoundedState_expected_lower_bound {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [Nontrivial F] (inst : TFIMInstance V) {u : V → F} (hu : ∀ i, ‖u i‖ = 1)
    (hopt : IsMaxOn (signedMaxCutSdpVal inst) { v | ∀ i, ‖v i‖ = 1 } u) :
    alphaGW * tfimOptZ inst + fieldWeightSum inst / 2 ≤
      ∫ g, expectVal (isingRoundedState u g) (hamiltonianTFIM' inst) ∂stdGaussian F := by
  simp_rw [expectVal_hamiltonianTFIM', expectVal_isingRoundedState_hamiltonianX]
  rw [integral_add (integrable_expectVal_isingRoundedState_hamiltonianZ inst u (stdGaussian F))
    (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have h1 := alphaGW_mul_signedMaxCutSdpVal_le_integral inst hu
  have h2 := tfimOptZ_le_signedMaxCutSdpVal_of_isMaxOn inst hopt
  have hα : 0 ≤ alphaGW := le_trans (by norm_num) lt_alphaGW.le
  nlinarith

/-- Existence of a deterministic `Z`-basis product state `ρ^I` satisfying
`SOL^I ≥ α_GW · OPT_Z + H / 2`. -/
theorem exists_isingProductState_lower_bound (inst : TFIMInstance V) :
    ∃ ρI : Matrix (V → Bool) (V → Bool) ℂ,
      IsProductState ρI ∧
        alphaGW * tfimOptZ inst + fieldWeightSum inst / 2 ≤
          expectVal ρI (hamiltonianTFIM' inst) := by
  obtain ⟨u, hu, hopt⟩ := exists_isMaxOn_signedMaxCutSdpVal (F := ℝ) inst
  obtain ⟨g, hg⟩ := exists_integral_le
    (integrable_expectVal_isingRoundedState inst u (stdGaussian ℝ))
  exact ⟨isingRoundedState u g, isProductState_isingRoundedState u g,
    (isingRoundedState_expected_lower_bound inst hu hopt).trans hg⟩

/-! ### Section 3: Theorem 1 (`1 - 1 / (4 α_GW) ≈ 0.7154` approximation ratio) -/

/-- The Section 3 warm-up approximation ratio `1 - 1 / (4 α_GW)`. -/
noncomputable def warmupRatio : ℝ :=
  1 - 1 / (4 * alphaGW)

/-- Certified numerical bounds: `0.71544 < 1 - 1 / (4 α_GW) < 0.71545`. -/
theorem warmupRatio_bounds : (0.71544 : ℝ) < warmupRatio ∧ warmupRatio < 0.71545 := by
  have hlo := lt_alphaGW
  have hhi := alphaGW_lt
  have hpos : 0 < 4 * alphaGW := by linarith
  unfold warmupRatio
  constructor
  · have : 1 / (4 * alphaGW) < 1 / (4 * (0.87856 : ℝ)) :=
      div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
    linarith [show 1 - 1 / (4 * (0.87856 : ℝ)) > 0.71544 by norm_num]
  · have : 1 / (4 * (0.87857 : ℝ)) < 1 / (4 * alphaGW) :=
      div_lt_div_of_pos_left one_pos hpos (by linarith)
    linarith [show 1 - 1 / (4 * (0.87857 : ℝ)) < 0.71545 by norm_num]

/-- Pure algebraic balancing lemma behind Theorem 1: for any `α > 1/2` and `A, B ∈ ℝ`,
`max(α A + B/2, A/2 + B) ≥ (1 - 1/(4α)) (A + B)`. -/
theorem warmup_balancing_ineq {α : ℝ} (hα : 1 / 2 < α) (A B : ℝ) :
    (1 - 1 / (4 * α)) * (A + B) ≤ max (α * A + B / 2) (A / 2 + B) := by
  have hαpos : 0 < α := by linarith
  set lam : ℝ := 1 / (2 * α)
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hcomb : (1 - 1 / (4 * α)) * (A + B) =
      lam * (α * A + B / 2) + (1 - lam) * (A / 2 + B) := by
    simp only [lam]
    field_simp
    ring
  rw [hcomb]
  have h1 : α * A + B / 2 ≤ max (α * A + B / 2) (A / 2 + B) := le_max_left _ _
  have h2 : A / 2 + B ≤ max (α * A + B / 2) (A / 2 + B) := le_max_right _ _
  nlinarith

/-- **Section 3, Theorem 1 (`main.tex:268-323`, expected form)**: taking the better of the Field
Solution and the rounded Ising Solution achieves expected energy at least
`(1 - 1 / (4 α_GW)) · OPT`. -/
theorem warmup_two_candidate_expected_approx {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [Nontrivial F] (inst : TFIMInstance V) {u : V → F} (hu : ∀ i, ‖u i‖ = 1)
    (hopt : IsMaxOn (signedMaxCutSdpVal inst) { v | ∀ i, ‖v i‖ = 1 } u) :
    warmupRatio * tfimOpt inst ≤
      max (∫ g, expectVal (isingRoundedState u g) (hamiltonianTFIM' inst) ∂stdGaussian F)
        (expectVal (fieldProductState V) (hamiltonianTFIM' inst)) := by
  have hα : 1 / 2 < alphaGW := by linarith [lt_alphaGW]
  have hratio_nonneg : 0 ≤ warmupRatio := le_trans (by norm_num) warmupRatio_bounds.1.le
  have hopt_le := tfimOpt_le_tfimOptZ_add_fieldWeightSum inst
  have hbal := warmup_balancing_ineq hα (tfimOptZ inst) (fieldWeightSum inst)
  have hI := isingRoundedState_expected_lower_bound inst hu hopt
  have hF := fieldProductState_lower_bound inst
  calc warmupRatio * tfimOpt inst
      ≤ warmupRatio * (tfimOptZ inst + fieldWeightSum inst) :=
        mul_le_mul_of_nonneg_left hopt_le hratio_nonneg
    _ ≤ max (alphaGW * tfimOptZ inst + fieldWeightSum inst / 2)
          (tfimOptZ inst / 2 + fieldWeightSum inst) := hbal
    _ ≤ max (∫ g, expectVal (isingRoundedState u g) (hamiltonianTFIM' inst) ∂stdGaussian F)
          (expectVal (fieldProductState V) (hamiltonianTFIM' inst)) := max_le_max hI hF

/-- **Section 3, Theorem 1 (`main.tex:268-323`, deterministic product-state guarantee)**:
for every TFIM instance there exists a product state achieving energy at least
`(1 - 1 / (4 α_GW)) · OPT` (and ratio `≥ 1 - 1 / (4 α_GW) > 0.71544` whenever `OPT > 0`). -/
theorem warmup_two_candidate_approx (inst : TFIMInstance V) :
    ∃ ρ : Matrix (V → Bool) (V → Bool) ℂ,
      IsProductState ρ ∧ warmupRatio * tfimOpt inst ≤ expectVal ρ (hamiltonianTFIM' inst) := by
  obtain ⟨ρI, hρI, hI⟩ := exists_isingProductState_lower_bound inst
  have hF := fieldProductState_lower_bound inst
  have hα : 1 / 2 < alphaGW := by linarith [lt_alphaGW]
  have hratio_nonneg : 0 ≤ warmupRatio := le_trans (by norm_num) warmupRatio_bounds.1.le
  have hmax : warmupRatio * tfimOpt inst ≤
      max (expectVal ρI (hamiltonianTFIM' inst))
        (expectVal (fieldProductState V) (hamiltonianTFIM' inst)) := by
    calc warmupRatio * tfimOpt inst
        ≤ warmupRatio * (tfimOptZ inst + fieldWeightSum inst) :=
          mul_le_mul_of_nonneg_left (tfimOpt_le_tfimOptZ_add_fieldWeightSum inst) hratio_nonneg
      _ ≤ max (alphaGW * tfimOptZ inst + fieldWeightSum inst / 2)
            (tfimOptZ inst / 2 + fieldWeightSum inst) :=
          warmup_balancing_ineq hα (tfimOptZ inst) (fieldWeightSum inst)
      _ ≤ max (expectVal ρI (hamiltonianTFIM' inst))
            (expectVal (fieldProductState V) (hamiltonianTFIM' inst)) := max_le_max hI hF
  rcases le_total (expectVal ρI (hamiltonianTFIM' inst))
      (expectVal (fieldProductState V) (hamiltonianTFIM' inst)) with hle | hle
  · rw [max_eq_right hle] at hmax
    exact ⟨fieldProductState V, isProductState_fieldProductState, hmax⟩
  · rw [max_eq_left hle] at hmax
    exact ⟨ρI, hρI, hmax⟩

end WarmupSection

end Papers.arxiv_2601_13106
