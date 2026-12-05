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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2601_13106.Model
public import Papers.arxiv_2601_13106.NumericalBounds
public import Papers.arxiv_2601_13106.SocSdp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: The `0.786` Two-Candidate SOC-SDP Rounding Algorithm (Algorithms A and B)

This module formalizes Section 5 (`main.tex:447-765`) of *Product-State Approximation Algorithms
for the Transverse Field Ising Model* (`arXiv:2601.13106`):

* **Algorithm A (`algAState`)**: pure-`Z` hyperplane rounding achieving `α_GW` on Ising terms
  (Lemma 5) and `1/2` on field terms (Lemma 4), combined in Theorem 2 (`algA_approx`).
* **Algorithm B (`algBState`)**: mixed `X`/`Z` product-state rounding matching the SOC-SDP field
  marginals exactly (Lemma 6) and achieving `β` on Ising terms (Lemmas 7–9), combined in
  Theorem 3 (`algB_approx`).
* **Two-candidate combination (`gammaAB`)**: returning the better of Algorithms A and B achieves
  approximation ratio `γ = 1/2 + (1/2) (α_GW - 1/2) / (α_GW + 1/2 - β) ∈ (0.78601, 0.78602)`
  (Theorem 4, `two_candidate_rounding_expected_approx`, `two_candidate_rounding_approx`).

## Main definitions

* `algAState`: product state produced by Algorithm 1 (pure-`Z` hyperplane rounding).
* `algBState`: product state produced by Algorithm 2 (mixed `X`/`Z` rounding).
* `gammaAB`: the worst-case two-candidate approximation ratio `γ ≈ 0.786016`.

## Main results

* `algA_field_contribution`, `algA_edge_contribution`, `algA_approx`: Lemmas 4–5 and Theorem 2.
* `algB_field_contribution`, `algB_edge_expectation`, `alpha_mul_ge_t_sq`,
  `algB_edge_contribution`, `algB_approx`: Lemmas 6–9 and Theorem 3.
* `gammaAB_bounds`, `two_candidate_balancing_ineq`, `two_candidate_rounding_expected_sdp`,
  `two_candidate_rounding_expected_approx`, `two_candidate_rounding_approx`: Theorem 4.
-/

public section

namespace Papers.arxiv_2601_13106

open Matrix Finset MeasureTheory ProbabilityTheory Real Set Cslib.Quantum
open scoped RealInnerProductSpace

section RoundingABSection

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Section 5.1: Algorithm A (Pure-`Z` Rounding) — Lemmas 4–5 and Theorem 2 -/

/-- **Algorithm 1 (`alg:A`, `main.tex:462-474`)**: pure-`Z` product state produced by hyperplane
rounding unit vectors `u` with Gaussian vector `g`. -/
noncomputable def algAState (u : V → F) (g : F) : Matrix (V → Bool) (V → Bool) ℂ :=
  productState (fun i ↦ blochState 0 0 (hyperplaneSign u g i))

omit [DecidableEq V] in
/-- Formula for `algAState u g`. -/
theorem algAState_eq (u : V → F) (g : F) :
    algAState u g = productState (fun i ↦ blochState 0 0 (hyperplaneSign u g i)) := by rfl

omit [DecidableEq V] in
/-- `algAState u g` is a valid product state. -/
theorem isProductState_algAState (u : V → F) (g : F) : IsProductState (algAState u g) :=
  isProductState_productState fun i ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)

/-- **Lemma 4 (`alg_A_fields`, `main.tex:507-517`, per-vertex)**: `Tr(Π_i^X ρ^(A)) = 1/2`. -/
theorem algA_projX (u : V → F) (g : F) (i : V) :
    expectVal (algAState u g) (projX i) = 1 / 2 := by
  have hσ : ∀ k, IsDensityMatrix (blochState 0 0 (hyperplaneSign u g k)) := fun k ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)
  rw [expectVal_projX (isProductState_algAState u g).isDensityMatrix, algAState_eq,
    expectVal_productState_pauliXAt hσ i, expectVal_blochState_pauliX]
  norm_num

/-- **Lemma 4 (`alg_A_fields`, `main.tex:507-517`, summed)**: the total field contribution of
Algorithm A equals `(1/2) ∑ h_i ≥ (1/2) · SDP_X`. -/
theorem algA_field_contribution (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (g : F) :
    expectVal (algAState sol.u g) (hamiltonianX inst) = fieldWeightSum inst / 2 ∧
      (1 / 2 : ℝ) * sdpFieldObj inst sol ≤ expectVal (algAState sol.u g) (hamiltonianX inst) := by
  have heq : expectVal (algAState sol.u g) (hamiltonianX inst) = fieldWeightSum inst / 2 := by
    rw [expectVal_hamiltonianX, fieldWeightSum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [algA_projX sol.u g i]; ring
  refine ⟨heq, ?_⟩
  rw [heq, fieldWeightSum_eq, Finset.sum_div, sdpFieldObj_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sdpFieldTerm_eq]
  have hx := (sol.x_mem i).2
  have hh := inst.h_nonneg i
  nlinarith

/-- Per-edge integrability of `g ↦ w_e ⟨Π_e^Z⟩_{ρ^(A)(g)}`. -/
theorem integrable_algA_edge [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (u : V → F) (e : Sym2 V) (he : e ∈ inst.edges)
    (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ inst.w e * expectVal (algAState u g) (projZ (inst.J e) e)) μ := by
  have hσ : ∀ g k, IsDensityMatrix (blochState 0 0 (hyperplaneSign u g k)) := fun g k ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using inst.loopless _ he
    have hfun : (fun g ↦ inst.w s(i, j) *
          expectVal (algAState u g) (projZ (inst.J s(i, j)) s(i, j))) =
        fun g ↦ inst.w s(i, j) *
          ((1 - inst.J s(i, j) * (hyperplaneSign u g i * hyperplaneSign u g j)) / 2) := by
      funext g
      rw [expectVal_projZ (isProductState_algAState u g).isDensityMatrix, pauliZZ_mk, algAState_eq,
        expectVal_productState_pauliZAt_mul (hσ g) hij, expectVal_blochState_pauliZ,
        expectVal_blochState_pauliZ]
    rw [hfun]
    exact (((integrable_const (1 : ℝ)).sub
      ((integrable_hyperplaneSign_mul u i j μ).const_mul (inst.J s(i, j)))).div_const 2).const_mul
      (inst.w s(i, j))

/-- Integrability of `g ↦ ⟨H_Z⟩_{ρ^(A)(g)}` under any finite measure. -/
theorem integrable_expectVal_algAState_hamiltonianZ [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (u : V → F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algAState u g) (hamiltonianZ inst)) μ := by
  simp_rw [expectVal_hamiltonianZ]
  exact integrable_finsetSum inst.edges fun e he ↦ integrable_algA_edge inst u e he μ

/-- Integrability of `g ↦ ⟨H_TFIM'⟩_{ρ^(A)(g)}` under any finite measure. -/
theorem integrable_expectVal_algAState [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (u : V → F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algAState u g) (hamiltonianTFIM' inst)) μ := by
  have hX : ∀ g, expectVal (algAState u g) (hamiltonianX inst) = fieldWeightSum inst / 2 :=
    fun g ↦ by
      rw [expectVal_hamiltonianX, fieldWeightSum_eq, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [algA_projX u g i]; ring
  simp_rw [expectVal_hamiltonianTFIM', hX]
  exact (integrable_expectVal_algAState_hamiltonianZ inst u μ).add (integrable_const _)

/-- **Lemma 5 (`alg_A_edges`, `main.tex:519-543`, per-edge)**: for every edge `e ∈ E`,
`E[w_e Tr(Π_e^Z ρ^(A))] = w_e (1 + K(t_e)) / 2 ≥ α_GW · SDP_E[e]`. -/
theorem algA_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {e : Sym2 V} (he : e ∈ inst.edges) :
    (∫ g, inst.w e * expectVal (algAState sol.u g) (projZ (inst.J e) e) ∂stdGaussian F =
        inst.w e * ((1 + grothendieckK (sdpEdgeT inst sol e)) / 2)) ∧
      alphaGW * sdpEdgeTerm inst sol e ≤
        ∫ g, inst.w e * expectVal (algAState sol.u g) (projZ (inst.J e) e) ∂stdGaussian F := by
  have hσ : ∀ g k, IsDensityMatrix (blochState 0 0 (hyperplaneSign sol.u g k)) := fun g k ↦
    (isDensityMatrix_blochState_iff _ _ _).mpr (by rw [hyperplaneSign_sq]; norm_num)
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := by simpa using inst.loopless _ he
    have hfun : (fun g ↦ inst.w s(i, j) *
          expectVal (algAState sol.u g) (projZ (inst.J s(i, j)) s(i, j))) =
        fun g ↦ inst.w s(i, j) *
          ((1 - inst.J s(i, j) * (hyperplaneSign sol.u g i * hyperplaneSign sol.u g j)) / 2) := by
      funext g
      rw [expectVal_projZ (isProductState_algAState sol.u g).isDensityMatrix, pauliZZ_mk,
        algAState_eq, expectVal_productState_pauliZAt_mul (hσ g) hij, expectVal_blochState_pauliZ,
        expectVal_blochState_pauliZ]
    have hEq : ∫ g, inst.w s(i, j) *
          expectVal (algAState sol.u g) (projZ (inst.J s(i, j)) s(i, j)) ∂stdGaussian F =
        inst.w s(i, j) * ((1 + grothendieckK (sdpEdgeT inst sol s(i, j))) / 2) := by
      rw [hfun, integral_const_mul, integral_div,
        integral_sub (integrable_const 1)
          ((integrable_hyperplaneSign_mul sol.u i j (stdGaussian F)).const_mul _),
        integral_const_mul, grothendieck_identity sol.norm_u i j]
      simp only [integral_const, probReal_univ, one_smul]
      have hK : -inst.J s(i, j) * grothendieckK ⟪sol.u i, sol.u j⟫ =
          grothendieckK (sdpEdgeT inst sol s(i, j)) := by
        rw [sdpEdgeT_mk]
        rcases inst.J_sign _ he with hJ | hJ <;> simp [hJ, grothendieckK_neg]
      congr 1; linarith
    refine ⟨hEq, ?_⟩
    rw [hEq, sdpEdgeTerm_eq]
    have ht := sdpEdgeT_mem_Icc inst sol he
    have hgw := alphaGW_mul_le_one_add_grothendieckK ht.1 ht.2
    have hw := inst.w_nonneg _ he
    nlinarith

/-- **Lemma 5 (`alg_A_edges`, summed)**: the total expected Ising contribution of Algorithm A
is at least `α_GW · SDP_E`. -/
theorem algA_total_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    alphaGW * sdpEdgeObj inst sol ≤
      ∫ g, expectVal (algAState sol.u g) (hamiltonianZ inst) ∂stdGaussian F := by
  simp_rw [expectVal_hamiltonianZ]
  rw [integral_finsetSum inst.edges fun e he ↦ integrable_algA_edge inst sol.u e he (stdGaussian F),
    sdpEdgeObj_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ (algA_edge_contribution inst sol he).2

/-- **Theorem 2 (`thm:A`, `main.tex:548-554`)**: the product state `ρ^(A)` output by Algorithm A
satisfies `E[Tr(H_TFIM' ρ^(A))] ≥ α_GW · SDP_E + (1/2) · SDP_X`. -/
theorem algA_approx [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    alphaGW * sdpEdgeObj inst sol + (1 / 2 : ℝ) * sdpFieldObj inst sol ≤
      ∫ g, expectVal (algAState sol.u g) (hamiltonianTFIM' inst) ∂stdGaussian F := by
  have hX : ∀ g, expectVal (algAState sol.u g) (hamiltonianX inst) = fieldWeightSum inst / 2 :=
    fun g ↦ (algA_field_contribution inst sol g).1
  simp_rw [expectVal_hamiltonianTFIM', hX]
  rw [integral_add
    (integrable_expectVal_algAState_hamiltonianZ inst sol.u (stdGaussian F))
    (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  have hE := algA_total_edge_contribution inst sol
  have hF := (algA_field_contribution inst sol 0).2
  rw [hX 0] at hF
  linarith

/-! ### Section 5.2: Algorithm B (Mixed `X`, `ZZ` Rounding) — Lemmas 6–9 and Theorem 3 -/

/-- **Algorithm 2 (`alg:B`, `main.tex:563-578`)**: mixed `X`/`Z` pure product state matching
the SOC-SDP field marginals `x_i` and using the remaining budget `α_i = √(1 - x_i²)` for `Z`. -/
noncomputable def algBState {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  productState (fun i ↦
    blochState (sol.x i) 0 (Real.sqrt (1 - sol.x i ^ 2) * hyperplaneSign sol.u g i))

/-- Formula for `algBState sol g`. -/
theorem algBState_eq {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F) :
    algBState sol g = productState (fun i ↦
      blochState (sol.x i) 0 (Real.sqrt (1 - sol.x i ^ 2) * hyperplaneSign sol.u g i)) := by rfl

/-- Single-qubit Bloch vector norm in Algorithm B equals `1` (pure qubit state, `main.tex:578`). -/
theorem algBState_bloch_norm_sq {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F)
    (i : V) :
    sol.x i ^ 2 + 0 ^ 2 + (Real.sqrt (1 - sol.x i ^ 2) * hyperplaneSign sol.u g i) ^ 2 = 1 := by
  have hx : 0 ≤ 1 - sol.x i ^ 2 := by
    have h := sol.x_mem i; nlinarith [h.1, h.2]
  rw [mul_pow, Real.sq_sqrt hx, hyperplaneSign_sq]
  ring

/-- Every single-qubit factor in Algorithm B is a valid density matrix. -/
theorem isDensityMatrix_algBState_factor {inst : TFIMInstance V} (sol : SocSdpSolution inst F)
    (g : F) (i : V) :
    IsDensityMatrix
      (blochState (sol.x i) 0 (Real.sqrt (1 - sol.x i ^ 2) * hyperplaneSign sol.u g i)) :=
  (isDensityMatrix_blochState_iff _ _ _).mpr (algBState_bloch_norm_sq sol g i).le

/-- `algBState sol g` is a valid product state. -/
theorem isProductState_algBState {inst : TFIMInstance V} (sol : SocSdpSolution inst F) (g : F) :
    IsProductState (algBState sol g) :=
  isProductState_productState (isDensityMatrix_algBState_factor sol g)

/-- **Lemma 6 (`alg_B_fields`, `main.tex:584-597`, per-vertex)**: Algorithm B matches every SOC-SDP
field marginal: `Tr(Π_i^X ρ^(B)) = (1 + x_i) / 2` and `h_i Tr(Π_i^X ρ^(B)) = SDP_X[i]`. -/
theorem algB_projX (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (g : F) (i : V) :
    expectVal (algBState sol g) (projX i) = (1 + sol.x i) / 2 ∧
      inst.h i * expectVal (algBState sol g) (projX i) = sdpFieldTerm inst sol i := by
  have h1 : expectVal (algBState sol g) (projX i) = (1 + sol.x i) / 2 := by
    rw [expectVal_projX (isProductState_algBState sol g).isDensityMatrix, algBState,
      expectVal_productState_pauliXAt (isDensityMatrix_algBState_factor sol g) i,
      expectVal_blochState_pauliX]
  exact ⟨h1, by rw [h1, sdpFieldTerm_eq]⟩

/-- **Lemma 6 (`alg_B_fields`, summed)**: the total field contribution of Algorithm B equals
`SDP_X` deterministically for every Gaussian sample `g`. -/
theorem algB_field_contribution (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (g : F) :
    expectVal (algBState sol g) (hamiltonianX inst) = sdpFieldObj inst sol := by
  rw [expectVal_hamiltonianX, sdpFieldObj_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (algB_projX inst sol g i).2

/-- Pointwise formula for `Tr(Π_{ij}^Z ρ^(B)(g))` on an edge `{i, j}`. -/
theorem algB_projZ_eq (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (g : F)
    {i j : V} (hij : s(i, j) ∈ inst.edges) :
    expectVal (algBState sol g) (projZ (inst.J s(i, j)) s(i, j)) =
      (1 - inst.J s(i, j) *
        (Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
          (hyperplaneSign sol.u g i * hyperplaneSign sol.u g j))) / 2 := by
  have hne : i ≠ j := by simpa using inst.loopless _ hij
  rw [expectVal_projZ (isProductState_algBState sol g).isDensityMatrix, pauliZZ_mk, algBState,
    expectVal_productState_pauliZAt_mul (isDensityMatrix_algBState_factor sol g) hne,
    expectVal_blochState_pauliZ, expectVal_blochState_pauliZ]
  ring

/-- Integrability of `g ↦ Tr(Π_e^Z ρ^(B)(g))` under any finite measure. -/
theorem integrable_algB_projZ [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {e : Sym2 V} (he : e ∈ inst.edges)
    (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algBState sol g) (projZ (inst.J e) e)) μ := by
  induction e using Sym2.ind with
  | _ i j =>
    simp_rw [algB_projZ_eq inst sol _ he]
    exact ((integrable_const (1 : ℝ)).sub
      (((integrable_hyperplaneSign_mul sol.u i j μ).const_mul _).const_mul _)).div_const 2

/-- Integrability of `g ↦ ⟨H_Z⟩_{ρ^(B)(g)}` under any finite measure. -/
theorem integrable_expectVal_algBState_hamiltonianZ [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algBState sol g) (hamiltonianZ inst)) μ := by
  simp_rw [expectVal_hamiltonianZ]
  exact integrable_finsetSum inst.edges fun e he ↦
    (integrable_algB_projZ inst sol he μ).const_mul (inst.w e)

/-- Integrability of `g ↦ ⟨H_TFIM'⟩_{ρ^(B)(g)}` under any finite measure. -/
theorem integrable_expectVal_algBState [MeasurableSpace F] [BorelSpace F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) (μ : Measure F) [IsFiniteMeasure μ] :
    Integrable (fun g ↦ expectVal (algBState sol g) (hamiltonianTFIM' inst)) μ := by
  simp_rw [expectVal_hamiltonianTFIM', algB_field_contribution]
  exact (integrable_expectVal_algBState_hamiltonianZ inst sol μ).add (integrable_const _)

/-- **Lemma 7 (`Bedges`, `main.tex:599-613`)**: for every edge `{i, j} ∈ E`,
`E[Tr(Π_{ij}^Z ρ^(B))] = (1 + α_i α_j K(t_{ij})) / 2`. -/
theorem algB_edge_expectation [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {i j : V} (hij : s(i, j) ∈ inst.edges) :
    ∫ g, expectVal (algBState sol g) (projZ (inst.J s(i, j)) s(i, j)) ∂stdGaussian F =
      (1 + Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
        grothendieckK (sdpEdgeT inst sol s(i, j))) / 2 := by
  simp_rw [algB_projZ_eq inst sol _ hij]
  rw [integral_div, integral_sub (integrable_const 1)
    (((integrable_hyperplaneSign_mul sol.u i j (stdGaussian F)).const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, grothendieck_identity sol.norm_u i j]
  simp only [integral_const, probReal_univ, one_smul]
  have hK : -inst.J s(i, j) * grothendieckK ⟪sol.u i, sol.u j⟫ =
      grothendieckK (sdpEdgeT inst sol s(i, j)) := by
    rw [sdpEdgeT_mk]
    rcases inst.J_sign _ hij with hJ | hJ <;> simp [hJ, grothendieckK_neg]
  have hmul : -inst.J s(i, j) *
      (Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
        grothendieckK ⟪sol.u i, sol.u j⟫) =
      Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
        grothendieckK (sdpEdgeT inst sol s(i, j)) := by
    calc -inst.J s(i, j) *
          (Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
            grothendieckK ⟪sol.u i, sol.u j⟫)
        = Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) *
            (-inst.J s(i, j) * grothendieckK ⟪sol.u i, sol.u j⟫) := by ring
      _ = _ := by rw [hK]
  linarith

/-- **Lemma 8 (`alpha_t`, `main.tex:617-624`)**: for every edge `{i, j} ∈ E`,
`α_i α_j = √(1 - x_i²) √(1 - x_j²) ≥ t_{ij}²`. -/
theorem alpha_mul_ge_t_sq (inst : TFIMInstance V) (sol : SocSdpSolution inst F)
    {i j : V} (hij : s(i, j) ∈ inst.edges) :
    sdpEdgeT inst sol s(i, j) ^ 2 ≤
      Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) := by
  have hji : s(j, i) ∈ inst.edges := by simpa [Sym2.eq_swap] using hij
  have hsi : sol.x i ^ 2 + ⟪sol.u i, sol.u j⟫ ^ 2 ≤ 1 := sol.soc hij
  have hsj : sol.x j ^ 2 + ⟪sol.u j, sol.u i⟫ ^ 2 ≤ 1 := sol.soc hji
  rw [real_inner_comm] at hsj
  have ht_sq : sdpEdgeT inst sol s(i, j) ^ 2 = ⟪sol.u i, sol.u j⟫ ^ 2 := by
    rw [sdpEdgeT_mk, mul_pow, neg_sq, inst.J_sq hij, one_mul]
  have h1 : |sdpEdgeT inst sol s(i, j)| ≤ Real.sqrt (1 - sol.x i ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ht_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2 : |sdpEdgeT inst sol s(i, j)| ≤ Real.sqrt (1 - sol.x j ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ht_sq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  simpa [← sq, sq_abs] using hprod

/-- **Lemma 9 (`alg_B_edges`, `main.tex:640-659`, per-edge)**: for every edge `e ∈ E`,
`E[Tr(Π_e^Z ρ^(B))] ≥ β · (1 + t_e) / 2` and `E[w_e Tr(Π_e^Z ρ^(B))] ≥ β · SDP_E[e]`. -/
theorem algB_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) {e : Sym2 V} (he : e ∈ inst.edges) :
    betaConst * ((1 + sdpEdgeT inst sol e) / 2) ≤
        ∫ g, expectVal (algBState sol g) (projZ (inst.J e) e) ∂stdGaussian F ∧
      betaConst * sdpEdgeTerm inst sol e ≤
        ∫ g, inst.w e * expectVal (algBState sol g) (projZ (inst.J e) e) ∂stdGaussian F := by
  have hunw : betaConst * ((1 + sdpEdgeT inst sol e) / 2) ≤
      ∫ g, expectVal (algBState sol g) (projZ (inst.J e) e) ∂stdGaussian F := by
    induction e using Sym2.ind with
    | _ i j =>
      rw [algB_edge_expectation inst sol he]
      set t : ℝ := sdpEdgeT inst sol s(i, j)
      have ht := sdpEdgeT_mem_Icc inst sol he
      rcases le_or_gt 0 t with ht0 | ht0
      · have hK0 : 0 ≤ grothendieckK t := grothendieckK_nonneg ht0
        have hα := alpha_mul_ge_t_sq inst sol he
        have hbeta := betaConst_le_ratioB ⟨ht0, ht.2⟩
        rw [ratioB_eq, le_div_iff₀ (by linarith)] at hbeta
        have hmul : t ^ 2 * grothendieckK t ≤
            Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) * grothendieckK t :=
          mul_le_mul_of_nonneg_right hα hK0
        linarith
      · have hK0 : grothendieckK t ≤ 0 := grothendieckK_nonpos ht0.le
        have hself : t ≤ grothendieckK t := self_le_grothendieckK ht.1 ht0.le
        have hαi : Real.sqrt (1 - sol.x i ^ 2) ≤ 1 :=
          Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (sol.x i)])
        have hαj : Real.sqrt (1 - sol.x j ^ 2) ≤ 1 :=
          Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (sol.x j)])
        have hα1 : Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) ≤ 1 := by
          have := mul_le_mul hαi hαj (Real.sqrt_nonneg _) zero_le_one
          linarith
        have hmul : grothendieckK t ≤
            Real.sqrt (1 - sol.x i ^ 2) * Real.sqrt (1 - sol.x j ^ 2) * grothendieckK t := by
          nlinarith
        have hβ1 : betaConst ≤ 1 := betaConst_le_one
        have hpos : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
        nlinarith
  refine ⟨hunw, ?_⟩
  rw [integral_const_mul, sdpEdgeTerm_eq]
  have hw := inst.w_nonneg e he
  nlinarith

/-- **Lemma 9 (`alg_B_edges`, summed)**: the total expected Ising contribution of Algorithm B
is at least `β · SDP_E`. -/
theorem algB_total_edge_contribution [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    betaConst * sdpEdgeObj inst sol ≤
      ∫ g, expectVal (algBState sol g) (hamiltonianZ inst) ∂stdGaussian F := by
  simp_rw [expectVal_hamiltonianZ]
  rw [integral_finsetSum inst.edges fun e he ↦
    (integrable_algB_projZ inst sol he (stdGaussian F)).const_mul (inst.w e),
    sdpEdgeObj_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦ (algB_edge_contribution inst sol he).2

/-- **Theorem 3 (`thm:B`, `main.tex:663-668`)**: the product state `ρ^(B)` output by Algorithm B
satisfies `E[Tr(H_TFIM' ρ^(B))] ≥ β · SDP_E + SDP_X`. -/
theorem algB_approx [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    betaConst * sdpEdgeObj inst sol + sdpFieldObj inst sol ≤
      ∫ g, expectVal (algBState sol g) (hamiltonianTFIM' inst) ∂stdGaussian F := by
  simp_rw [expectVal_hamiltonianTFIM', algB_field_contribution]
  rw [integral_add
    (integrable_expectVal_algBState_hamiltonianZ inst sol (stdGaussian F))
    (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [algB_total_edge_contribution inst sol]

/-! ### Section 5.3: Combining Algorithms A and B — Theorem 4 (`0.786` Approximation) -/

/-- **Theorem 4 (`thm:A+B`, `main.tex:679`)**: worst-case two-candidate approximation ratio
`γ = 1/2 + (1/2) · (α_GW - 1/2) / (α_GW + 1/2 - β) ≈ 0.786016`. -/
noncomputable def gammaAB : ℝ :=
  1 / 2 + (1 / 2) * (alphaGW - 1 / 2) / (alphaGW + 1 / 2 - betaConst)

/-- Formula for `gammaAB`. -/
theorem gammaAB_eq :
    gammaAB = 1 / 2 + (1 / 2) * (alphaGW - 1 / 2) / (alphaGW + 1 / 2 - betaConst) := by rfl

/-- Certified numerical bounds `0.78601 < γ < 0.78602` (`main.tex:679, 750`). -/
theorem gammaAB_bounds : (0.78601 : ℝ) < gammaAB ∧ gammaAB < 0.78602 := by
  have hα_lo := lt_alphaGW
  have hα_hi := alphaGW_lt
  have hβ_lo := lt_betaConst
  have hβ_hi := betaConst_lt
  have hden : 0 < alphaGW + 1 / 2 - betaConst := by linarith
  have hrew : gammaAB = (alphaGW - betaConst / 2) / (alphaGW + 1 / 2 - betaConst) := by
    rw [gammaAB_eq, eq_div_iff hden.ne', add_mul, div_mul_cancel₀ _ hden.ne']
    ring
  rw [hrew]
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

/-- Exact algebraic balancing inequality for Algorithms A and B (`main.tex:720-755`):
for all `E, X ∈ ℝ`, `γ (E + X) ≤ max (α_GW E + X / 2) (β E + X)`. -/
theorem two_candidate_balancing_ineq (E X : ℝ) :
    gammaAB * (E + X) ≤ max (alphaGW * E + (1 / 2 : ℝ) * X) (betaConst * E + X) := by
  have hα_lo := lt_alphaGW
  have hβ_hi := betaConst_lt
  have hden : 0 < alphaGW + 1 / 2 - betaConst := by linarith
  set wA : ℝ := (1 - betaConst) / (alphaGW + 1 / 2 - betaConst)
  have hwA0 : 0 ≤ wA := div_nonneg (by linarith) hden.le
  have hwA1 : wA ≤ 1 := by
    rw [div_le_one hden]; linarith
  have hcomb : gammaAB * (E + X) =
      wA * (alphaGW * E + (1 / 2 : ℝ) * X) + (1 - wA) * (betaConst * E + X) := by
    apply mul_right_cancel₀ hden.ne'
    simp only [gammaAB_eq, wA]
    have h1 : (1 / 2 + 1 / 2 * (alphaGW - 1 / 2) / (alphaGW + 1 / 2 - betaConst)) * (E + X) *
        (alphaGW + 1 / 2 - betaConst) =
        ((1 / 2) * (alphaGW + 1 / 2 - betaConst) + (1 / 2) * (alphaGW - 1 / 2)) * (E + X) := by
      rw [mul_right_comm, add_mul, div_mul_cancel₀ _ hden.ne']
    have h1w : (1 - (1 - betaConst) / (alphaGW + 1 / 2 - betaConst)) *
        (alphaGW + 1 / 2 - betaConst) = alphaGW + 1 / 2 - betaConst - (1 - betaConst) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
    have h2 : ((1 - betaConst) / (alphaGW + 1 / 2 - betaConst) * (alphaGW * E + 1 / 2 * X) +
        (1 - (1 - betaConst) / (alphaGW + 1 / 2 - betaConst)) * (betaConst * E + X)) *
        (alphaGW + 1 / 2 - betaConst) =
        (1 - betaConst) * (alphaGW * E + 1 / 2 * X) +
          ((alphaGW + 1 / 2 - betaConst) - (1 - betaConst)) * (betaConst * E + X) := by
      rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hden.ne', mul_right_comm, h1w]
    rw [h1, h2]
    ring
  rw [hcomb]
  have h1 : alphaGW * E + (1 / 2 : ℝ) * X ≤
      max (alphaGW * E + (1 / 2 : ℝ) * X) (betaConst * E + X) := le_max_left _ _
  have h2 : betaConst * E + X ≤
      max (alphaGW * E + (1 / 2 : ℝ) * X) (betaConst * E + X) := le_max_right _ _
  nlinarith

/-- **Theorem 4 (`thm:A+B`, SDP form)**: for any feasible SOC-SDP solution `sol`, the better of
Algorithm A and Algorithm B achieves expected energy at least `γ · SDP` (both in max-of-expectations
and expected-max forms). -/
theorem two_candidate_rounding_expected_sdp [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] (inst : TFIMInstance V) (sol : SocSdpSolution inst F) :
    gammaAB * sdpObj inst sol ≤
        max (∫ g, expectVal (algAState sol.u g) (hamiltonianTFIM' inst) ∂stdGaussian F)
          (∫ g, expectVal (algBState sol g) (hamiltonianTFIM' inst) ∂stdGaussian F) ∧
      gammaAB * sdpObj inst sol ≤
        ∫ g, max (expectVal (algAState sol.u g) (hamiltonianTFIM' inst))
          (expectVal (algBState sol g) (hamiltonianTFIM' inst)) ∂stdGaussian F := by
  have h1 : gammaAB * sdpObj inst sol ≤
      max (∫ g, expectVal (algAState sol.u g) (hamiltonianTFIM' inst) ∂stdGaussian F)
        (∫ g, expectVal (algBState sol g) (hamiltonianTFIM' inst) ∂stdGaussian F) := by
    rw [sdpObj_eq]
    exact (two_candidate_balancing_ineq (sdpEdgeObj inst sol) (sdpFieldObj inst sol)).trans
      (max_le_max (algA_approx inst sol) (algB_approx inst sol))
  refine ⟨h1, h1.trans ?_⟩
  have hIA : Integrable
      (fun g ↦ expectVal (algAState sol.u g) (hamiltonianTFIM' inst)) (stdGaussian F) :=
    integrable_expectVal_algAState inst sol.u (stdGaussian F)
  have hIB : Integrable
      (fun g ↦ expectVal (algBState sol g) (hamiltonianTFIM' inst)) (stdGaussian F) :=
    integrable_expectVal_algBState inst sol (stdGaussian F)
  exact max_le
    (integral_mono hIA (hIA.sup hIB) fun g ↦ le_max_left _ _)
    (integral_mono hIB (hIA.sup hIB) fun g ↦ le_max_right _ _)

/-- **Theorem 4 (`thm:A+B`, `main.tex:677-765`, expected guarantee against `OPT`)**: running
Algorithms A and B on an optimal SOC-SDP solution and returning the better output achieves
expected energy at least `γ · OPT` (with `γ ∈ (0.78601, 0.78602)`). -/
theorem two_candidate_rounding_expected_approx (inst : TFIMInstance V) :
    ∃ sol : SocSdpSolution inst (EuclideanSpace ℝ V),
      gammaAB * tfimOpt inst ≤
        ∫ g, max (expectVal (algAState sol.u g) (hamiltonianTFIM' inst))
          (expectVal (algBState sol g) (hamiltonianTFIM' inst))
          ∂stdGaussian (EuclideanSpace ℝ V) := by
  obtain ⟨sol, hsol⟩ := exists_optimal_socSdpSolution inst
  refine ⟨sol, ?_⟩
  have hγ : 0 ≤ gammaAB := le_trans (by norm_num) gammaAB_bounds.1.le
  calc gammaAB * tfimOpt inst
      ≤ gammaAB * sdpOpt inst := mul_le_mul_of_nonneg_left (tfimOpt_le_sdpOpt inst) hγ
    _ = gammaAB * sdpObj inst sol := by rw [hsol]
    _ ≤ _ := (two_candidate_rounding_expected_sdp inst sol).2

/-- **Theorem 4 (`thm:A+B`, deterministic product-state guarantee)**: for every TFIM instance
there exists a product state achieving energy at least `γ · OPT` (`γ ∈ (0.78601, 0.78602)`). -/
theorem two_candidate_rounding_approx (inst : TFIMInstance V) :
    ∃ ρ : Matrix (V → Bool) (V → Bool) ℂ,
      IsProductState ρ ∧ gammaAB * tfimOpt inst ≤ expectVal ρ (hamiltonianTFIM' inst) := by
  obtain ⟨sol, hsol⟩ := two_candidate_rounding_expected_approx inst
  have hIA := integrable_expectVal_algAState inst sol.u (stdGaussian (EuclideanSpace ℝ V))
  have hIB := integrable_expectVal_algBState inst sol (stdGaussian (EuclideanSpace ℝ V))
  obtain ⟨g, hg⟩ := exists_integral_le (hIA.sup hIB)
  have hbound : gammaAB * tfimOpt inst ≤
      max (expectVal (algAState sol.u g) (hamiltonianTFIM' inst))
        (expectVal (algBState sol g) (hamiltonianTFIM' inst)) := hsol.trans hg
  rcases le_total (expectVal (algAState sol.u g) (hamiltonianTFIM' inst))
      (expectVal (algBState sol g) (hamiltonianTFIM' inst)) with hle | hle
  · rw [max_eq_right hle] at hbound
    exact ⟨algBState sol g, isProductState_algBState sol g, hbound⟩
  · rw [max_eq_left hle] at hbound
    exact ⟨algAState sol.u g, isProductState_algAState sol.u g, hbound⟩

end RoundingABSection

end Papers.arxiv_2601_13106
