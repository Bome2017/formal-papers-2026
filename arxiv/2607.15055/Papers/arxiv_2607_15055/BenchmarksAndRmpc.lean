module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léa Ninite, Adrien Banse, Guillaume O.
   Berger, Raphaël M. Jungers, "Robust Optimal Control of Arbitrarily Switched Systems: A
   Path-Complete Framework", arXiv:2607.15055, https://arxiv.org/abs/2607.15055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SwitchedLqr
public import Papers.arxiv_2607_15055.GeneralUpperBounds
public import Papers.arxiv_2607_15055.LqrSynthesis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical Benchmarks and Robust MPC with Terminal Costs

Formalization of Section 6 (`\label{sec:numerical_exp}`, lines 937–1097) of
Ninite–Banse–Berger–Jungers (2026) over `PaperLib.Optimization.Control.SwitchedLqr`,
`PaperLib.Optimization.Control.SwitchedBellman`, and `Mathlib` under standard Lean axioms.

## Main declarations

- **Quadratic certificates, degree-2 homogeneity, and unit-circle reduction (Section 6.1,
  Footnote 4)**: `pathCompleteQuadValue`, `primalDeBruijnQuadValue` ($V_c^\ell$),
  `dualDeBruijnQuadValue` ($V_{cc}^\ell$), degree-2 positive homogeneity (`_smul`),
  `unitCircleVec`, `exists_polar_unitCircleVec`, and
  `pathCompleteQuadValue_eq_dotProduct_mul_unitCircle` (with primal and dual De Bruijn
  specializations).
- **Synthetic 2D switched benchmark (Section 6.1)**: `synthA1`, `synthA2`, `synthA`, `synthB`,
  `synthQ`, `synthR`, orthogonality `synthA1_transpose_mul_self` / `synthA1_mulVec_dotProduct_self`,
  and the certified common-quadratic LQR bound `synth_common_lqr_certificate` (with unit-circle
  bound `≤ 42`).
- **Building temperature regulation and empirical cost lower bound (Section 6.2,
  `\label{eq:Jmc}`)**: `buildingDim`, `buildingModes`, `buildingRefTemp`, `buildingInitTemp`,
  `buildingInitDeviation` (`buildingInitDeviation_eq`), `buildingSimHorizon`, `buildingNumTrials`,
  scenario-tree cardinalities (`card_scenarioPaths`, `card_buildingScenarioPaths`,
  `buildingScenarioTree_var_count`), and `monteCarloAvgCost` with
  `monteCarloAvgCost_le_toReal_closedLoopValue` and `monteCarloAvgCost_le_pathCompleteValue`.
- **Causal scenario-tree robust MPC with terminal costs (Section 6.2,
  `[Proposition 2.34]{Rawlings}`)**: `rmpcOptValueReal`, `rmpcOptValueReal_succ_le`,
  `rmpcOptValueReal_le_vf`, `rmpcOptValueReal_recursive_decrease`,
  `rmpcOptValueReal_bellman_ineq_inf`, specializations to the single-node SDP quadratic terminal
  cost (`rmpcOptValueReal_singleNodeSDP_recursive_decrease`) and the dual De Bruijn terminal cost
  (`rmpcOptValueReal_dualDeBruijn_recursive_decrease`), and the 4-mode `Fin 3` building witness
  `building_rmpc_witness`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2607.15055v1`, lines 937–1097):
- Quadratic templates, primal/dual De Bruijn certificates $V_c^\ell, V_{cc}^\ell$, degree-2
  positive homogeneity (`footnote 4`, line 964), and unit-circle evaluation: Section 1.
- Synthetic 2D benchmark (`lines 944–971`): Section 2.
- Building temperature regulation setup, scenario-tree size (`line 989`), and empirical Monte
  Carlo average cost (`\label{eq:Jmc}`, lines 1013–1018): Section 3.
- Robust MPC terminal-cost recursive optimal cost decrease (`lines 991–1000`): Section 4.
-/

public section

open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2607_15055

/-! ### Section 1: Quadratic Certificates, Degree-2 Homogeneity, and Unit-Circle Evaluation -/

section QuadraticCertificatesAndHomogeneity

/-- Pointwise min-max quadratic value function `V(x) = min_{A ∈ nodes} max_{α ∈ A} xᵀ P_α x`. -/
def pathCompleteQuadValue {n : ℕ} {S : Type*} (nodes : Finset (Finset S))
    (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  pathCompleteValue nodes hne hnodes (fun α ↦ quadraticForm (P α)) x

theorem pathCompleteQuadValue_def {n : ℕ} {S : Type*} (nodes : Finset (Finset S))
    (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    pathCompleteQuadValue nodes hne hnodes P x =
      pathCompleteValue nodes hne hnodes (fun α ↦ quadraticForm (P α)) x := by rfl

/-- Identification of `pathCompleteQuadValue` with `Matrix.quadMinMax`. -/
theorem pathCompleteQuadValue_eq_quadMinMax {n : ℕ} {S : Type*} (nodes : Finset (Finset S))
    (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    pathCompleteQuadValue nodes hne hnodes P x =
      Matrix.quadMinMax nodes hne id hnodes P x := by
  rw [pathCompleteQuadValue_def, pathCompleteValue_def, Matrix.quadMinMax_def]; rfl

/-- Nonnegativity of `pathCompleteQuadValue` when each `P α` is positive semidefinite. -/
theorem pathCompleteQuadValue_nonneg {n : ℕ} {S : Type*} (nodes : Finset (Finset S))
    (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    {P : S → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosSemidef) (x : Fin n → ℝ) :
    0 ≤ pathCompleteQuadValue nodes hne hnodes P x := by
  rw [pathCompleteQuadValue_eq_quadMinMax]
  exact Matrix.quadMinMax_nonneg nodes hne id hnodes hP x

/-- Degree-2 positive homogeneity of `pathCompleteQuadValue` (`footnote 4`, line 964):
`V(t • x) = t ^ 2 * V(x)` for all `t : ℝ` and `x : Fin n → ℝ`. -/
theorem pathCompleteQuadValue_smul {n : ℕ} {S : Type*} (nodes : Finset (Finset S))
    (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    pathCompleteQuadValue nodes hne hnodes P (t • x) =
      t ^ 2 * pathCompleteQuadValue nodes hne hnodes P x := by
  rw [pathCompleteQuadValue_eq_quadMinMax, pathCompleteQuadValue_eq_quadMinMax,
    Matrix.quadMinMax_smul]

/-- Certified upper bound `V_c^ℓ(x) = min_{α} xᵀ P_α x` induced by a primal De Bruijn graph of
order `ℓ` (`line 969`). -/
def primalDeBruijnQuadValue {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  completeValue (fun α ↦ quadraticForm (P α)) x

theorem primalDeBruijnQuadValue_def {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    primalDeBruijnQuadValue ℓ P x = completeValue (fun α ↦ quadraticForm (P α)) x := by rfl

/-- Identification of `primalDeBruijnQuadValue` with `Matrix.quadMinMax` over
`Digraph.singletonNodes (Fin ℓ → Fin M)`. -/
theorem primalDeBruijnQuadValue_eq_quadMinMax {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    primalDeBruijnQuadValue ℓ P x =
      Matrix.quadMinMax (Digraph.singletonNodes (Fin ℓ → Fin M))
        Digraph.singletonNodes_nonempty id
        (fun A hA ↦ by
          obtain ⟨α, rfl⟩ := Digraph.mem_singletonNodes_iff.mp hA
          exact ⟨α, Finset.mem_singleton_self α⟩) P x := by
  rw [primalDeBruijnQuadValue_def, completeValue_def, Matrix.quadMinMax_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun A _ ↦ ?_
    obtain ⟨α, hα⟩ := Digraph.mem_singletonNodes_iff.mp A.2
    have hsup : (A.1.sup' (by rw [← hα]; exact Finset.singleton_nonempty α)
        fun β ↦ x ⬝ᵥ (P β *ᵥ x)) = x ⬝ᵥ (P α *ᵥ x) := by
      simp only [← hα, Finset.sup'_singleton]
    dsimp only [id_eq]; rw [hsup]
    exact Finset.inf'_le (fun β ↦ quadraticForm (P β) x) (Finset.mem_univ α)
  · refine Finset.le_inf' _ _ fun α _ ↦ ?_
    let A : ↥(Digraph.singletonNodes (Fin ℓ → Fin M)) :=
      ⟨{α}, Digraph.mem_singletonNodes_iff.mpr ⟨α, rfl⟩⟩
    exact le_trans (Finset.inf'_le _ (Finset.mem_attach _ A))
      (le_of_eq (Finset.sup'_singleton (fun β ↦ x ⬝ᵥ (P β *ᵥ x))))

/-- Degree-2 positive homogeneity of `primalDeBruijnQuadValue` (`V_c^ℓ(t • x) = t^2 V_c^ℓ(x)`). -/
theorem primalDeBruijnQuadValue_smul {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    primalDeBruijnQuadValue ℓ P (t • x) = t ^ 2 * primalDeBruijnQuadValue ℓ P x := by
  rw [primalDeBruijnQuadValue_eq_quadMinMax, primalDeBruijnQuadValue_eq_quadMinMax,
    Matrix.quadMinMax_smul]

/-- Certified upper bound `V_{cc}^ℓ(x) = max_{α} xᵀ P_α x` induced by a dual De Bruijn graph of
order `ℓ` (`line 969` and `line 998`). -/
def dualDeBruijnQuadValue {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  cocompleteValue (fun α ↦ quadraticForm (P α)) x

theorem dualDeBruijnQuadValue_def {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dualDeBruijnQuadValue ℓ P x = cocompleteValue (fun α ↦ quadraticForm (P α)) x := by rfl

/-- Identification of `dualDeBruijnQuadValue` with `Matrix.quadMinMax` over
`Digraph.univNodes (Fin ℓ → Fin M)`. -/
theorem dualDeBruijnQuadValue_eq_quadMinMax {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dualDeBruijnQuadValue ℓ P x =
      Matrix.quadMinMax (Digraph.univNodes (Fin ℓ → Fin M))
        Digraph.univNodes_nonempty id
        (fun A hA ↦ by rw [Digraph.mem_univNodes_iff.mp hA]; exact Finset.univ_nonempty) P x := by
  rw [dualDeBruijnQuadValue_def, cocompleteValue_def, Matrix.quadMinMax_def]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' (α := ℝ) (s := (Digraph.univNodes (Fin ℓ → Fin M)).attach)
      (Digraph.univNodes_nonempty (S := Fin ℓ → Fin M)).attach _ fun A _ ↦ ?_
    have hAu : A.1 = Finset.univ := Digraph.mem_univNodes_iff.mp A.2
    refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
    exact Finset.le_sup' (fun β ↦ x ⬝ᵥ (P β *ᵥ x)) (by rw [hAu]; exact Finset.mem_univ α)
  · exact Finset.inf'_le (fun A : ↥(Digraph.univNodes (Fin ℓ → Fin M)) ↦
        (id A.1).sup' (by rw [Digraph.mem_univNodes_iff.mp A.2]; exact Finset.univ_nonempty)
          fun α ↦ x ⬝ᵥ (P α *ᵥ x))
      (Finset.mem_attach _ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩)

/-- Nonnegativity of `dualDeBruijnQuadValue` when each `P α` is positive semidefinite. -/
theorem dualDeBruijnQuadValue_nonneg {M n : ℕ} [NeZero M] (ℓ : ℕ)
    {P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ dualDeBruijnQuadValue ℓ P x := by
  rw [dualDeBruijnQuadValue_eq_quadMinMax]
  exact Matrix.quadMinMax_nonneg _ _ _ _ hP x

/-- Degree-2 positive homogeneity of `dualDeBruijnQuadValue`
(`V_{cc}^ℓ(t • x) = t^2 V_{cc}^ℓ(x)`). -/
theorem dualDeBruijnQuadValue_smul {M n : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    dualDeBruijnQuadValue ℓ P (t • x) = t ^ 2 * dualDeBruijnQuadValue ℓ P x := by
  rw [dualDeBruijnQuadValue_eq_quadMinMax, dualDeBruijnQuadValue_eq_quadMinMax,
    Matrix.quadMinMax_smul]

/-- Unit-circle parameterization `θ ↦ (cos θ, sin θ)ᵀ` in `ℝ²` (`line 964`, `line 969`). -/
noncomputable def unitCircleVec (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

theorem unitCircleVec_def (θ : ℝ) : unitCircleVec θ = ![Real.cos θ, Real.sin θ] := by rfl

@[simp, grind =]
theorem unitCircleVec_zero (θ : ℝ) : unitCircleVec θ 0 = Real.cos θ := by rfl

@[simp, grind =]
theorem unitCircleVec_one (θ : ℝ) : unitCircleVec θ 1 = Real.sin θ := by rfl

/-- Every point `unitCircleVec θ` lies on the Euclidean unit circle in `ℝ²`. -/
theorem unitCircleVec_dotProduct_self (θ : ℝ) :
    unitCircleVec θ ⬝ᵥ unitCircleVec θ = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, unitCircleVec_zero, unitCircleVec_one, ← sq]
  exact Real.cos_sq_add_sin_sq θ

/-- `unitCircleVec θ` is nonzero for every angle `θ : ℝ`. -/
theorem unitCircleVec_ne_zero (θ : ℝ) : unitCircleVec θ ≠ 0 := by
  intro h0
  have h1 := unitCircleVec_dotProduct_self θ
  rw [h0, dotProduct_zero] at h1
  norm_num at h1

/-- Polar decomposition on `ℝ²`: every vector `x : Fin 2 → ℝ` has the form
`x = Real.sqrt (x ⬝ᵥ x) • unitCircleVec θ` for some `θ : ℝ`. -/
theorem exists_polar_unitCircleVec (x : Fin 2 → ℝ) :
    ∃ θ : ℝ, x = Real.sqrt (x ⬝ᵥ x) • unitCircleVec θ := by
  by_cases hx : x = 0
  · refine ⟨0, ?_⟩
    simp [hx]
  · have hdot : x ⬝ᵥ x = (x 0) ^ 2 + (x 1) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, ← sq]
    have hdot_pos : 0 < x ⬝ᵥ x := by
      rw [hdot]
      by_cases h0 : x 0 = 0
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx <| by ext i; fin_cases i; exacts [h0, h1]
        positivity
      · positivity
    let r : ℝ := Real.sqrt (x ⬝ᵥ x)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hdot_pos
    have hr_sq : r ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
      rw [← hdot]; exact Real.sq_sqrt hdot_pos.le
    have hu_sq : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = 1 := by
      field_simp [hr_pos.ne']
      linarith
    have hle1 : x 0 / r ≤ 1 := by nlinarith [sq_nonneg (x 1 / r)]
    have hge1 : -1 ≤ x 0 / r := by nlinarith [sq_nonneg (x 1 / r)]
    by_cases hx1 : 0 ≤ x 1
    · refine ⟨Real.arccos (x 0 / r), ?_⟩
      ext i; fin_cases i
      · change x 0 = r * unitCircleVec (Real.arccos (x 0 / r)) 0
        rw [unitCircleVec_zero, Real.cos_arccos hge1 hle1]
        exact (mul_div_cancel₀ (x 0) hr_pos.ne').symm
      · change x 1 = r * unitCircleVec (Real.arccos (x 0 / r)) 1
        rw [unitCircleVec_one, Real.sin_arccos]
        have hsub : 1 - (x 0 / r) ^ 2 = (x 1 / r) ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq (div_nonneg hx1 hr_pos.le)]
        exact (mul_div_cancel₀ (x 1) hr_pos.ne').symm
    · push Not at hx1
      refine ⟨-Real.arccos (x 0 / r), ?_⟩
      ext i; fin_cases i
      · change x 0 = r * unitCircleVec (-Real.arccos (x 0 / r)) 0
        rw [unitCircleVec_zero, Real.cos_neg, Real.cos_arccos hge1 hle1]
        exact (mul_div_cancel₀ (x 0) hr_pos.ne').symm
      · change x 1 = r * unitCircleVec (-Real.arccos (x 0 / r)) 1
        rw [unitCircleVec_one, Real.sin_neg, Real.sin_arccos]
        have hsub : 1 - (x 0 / r) ^ 2 = (x 1 / r) ^ 2 := by linarith
        rw [hsub, Real.sqrt_sq_eq_abs, abs_of_neg (div_neg_of_neg_of_pos hx1 hr_pos), neg_neg]
        exact (mul_div_cancel₀ (x 1) hr_pos.ne').symm

/-- Unit-circle evaluation reduction (`footnote 4`, line 964): when `x = r • unitCircleVec θ`,
`pathCompleteQuadValue` at `x` equals `(x ⬝ᵥ x) * pathCompleteQuadValue ... (unitCircleVec θ)`. -/
theorem pathCompleteQuadValue_eq_dotProduct_mul_unitCircle {S : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin 2) (Fin 2) ℝ) (r θ : ℝ) (x : Fin 2 → ℝ)
    (hx : x = r • unitCircleVec θ) :
    pathCompleteQuadValue nodes hne hnodes P x =
      (x ⬝ᵥ x) * pathCompleteQuadValue nodes hne hnodes P (unitCircleVec θ) := by
  have hdot : x ⬝ᵥ x = r ^ 2 := by
    rw [hx, smul_dotProduct, dotProduct_smul, unitCircleVec_dotProduct_self, smul_eq_mul,
      smul_eq_mul]; ring
  nth_rw 1 [hx]; rw [pathCompleteQuadValue_smul, hdot]

/-- Unit-circle reduction for `primalDeBruijnQuadValue` (`V_c^ℓ`). -/
theorem primalDeBruijnQuadValue_eq_dotProduct_mul_unitCircle {M : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin 2) (Fin 2) ℝ) (r θ : ℝ) (x : Fin 2 → ℝ)
    (hx : x = r • unitCircleVec θ) :
    primalDeBruijnQuadValue ℓ P x =
      (x ⬝ᵥ x) * primalDeBruijnQuadValue ℓ P (unitCircleVec θ) := by
  have hdot : x ⬝ᵥ x = r ^ 2 := by
    rw [hx, smul_dotProduct, dotProduct_smul, unitCircleVec_dotProduct_self, smul_eq_mul,
      smul_eq_mul]; ring
  nth_rw 1 [hx]; rw [primalDeBruijnQuadValue_smul, hdot]

/-- Unit-circle reduction for `dualDeBruijnQuadValue` (`V_{cc}^ℓ`). -/
theorem dualDeBruijnQuadValue_eq_dotProduct_mul_unitCircle {M : ℕ} [NeZero M] (ℓ : ℕ)
    (P : (Fin ℓ → Fin M) → Matrix (Fin 2) (Fin 2) ℝ) (r θ : ℝ) (x : Fin 2 → ℝ)
    (hx : x = r • unitCircleVec θ) :
    dualDeBruijnQuadValue ℓ P x =
      (x ⬝ᵥ x) * dualDeBruijnQuadValue ℓ P (unitCircleVec θ) := by
  have hdot : x ⬝ᵥ x = r ^ 2 := by
    rw [hx, smul_dotProduct, dotProduct_smul, unitCircleVec_dotProduct_self, smul_eq_mul,
      smul_eq_mul]; ring
  nth_rw 1 [hx]; rw [dualDeBruijnQuadValue_smul, hdot]

end QuadraticCertificatesAndHomogeneity

/-! ### Section 2: Synthetic 2D Benchmark (`lines 944–971`) -/

section SyntheticBenchmark

/-- First system matrix `A₁ = [[0, 1], [-1, 0]]` of Section 6.1 (`line 947`). -/
def synthA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)

theorem synthA1_def :
    synthA1 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by rfl

@[simp, grind =]
theorem synthA1_apply (i j : Fin 2) :
    synthA1 i j = if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0) := by rfl

/-- Second system matrix `A₂ = [[-0.1, 0], [0, -0.95]]` of Section 6.1 (`line 953`). -/
noncomputable def synthA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -1 / 10 else 0) else (if j = 0 then 0 else -19 / 20)

theorem synthA2_def :
    synthA2 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -1 / 10 else 0) else (if j = 0 then 0 else -19 / 20) := by rfl

@[simp, grind =]
theorem synthA2_apply (i j : Fin 2) :
    synthA2 i j =
      if i = 0 then (if j = 0 then -1 / 10 else 0) else (if j = 0 then 0 else -19 / 20) := by rfl

/-- Two-mode state transition family `(A₁, A₂)` of Section 6.1. -/
noncomputable def synthA (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if i = 0 then synthA1 else synthA2

theorem synthA_def : synthA = fun i : Fin 2 ↦ if i = 0 then synthA1 else synthA2 := by rfl

@[simp, grind =]
theorem synthA_zero : synthA 0 = synthA1 := by rfl

@[simp, grind =]
theorem synthA_one : synthA 1 = synthA2 := by rfl

/-- Input matrices `B₁ = B₂ = [[1], [0]]` of Section 6.1 (`line 958`). -/
def synthB (_ : Fin 2) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ if r = 0 then 1 else 0

theorem synthB_def :
    synthB = fun (_ : Fin 2) ↦ Matrix.of fun r _ ↦ if r = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem synthB_apply (i r : Fin 2) (c : Fin 1) :
    synthB i r c = if r = 0 then 1 else 0 := by rfl

/-- Standing state cost weight `Q = I₂` (`line 938`). -/
def synthQ : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem synthQ_def : synthQ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Standing input cost weight `R = I₁` (`line 938`). -/
def synthR : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem synthR_def : synthR = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- `synthA1` is orthogonal (`A₁ᵀ A₁ = I₂`), so zero-input mode-1 evolution preserves Euclidean
norm without contracting. -/
theorem synthA1_transpose_mul_self : synthA1ᵀ * synthA1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Quadratic norm preservation `(A₁ x)ᵀ (A₁ x) = xᵀ x` for every `x : Fin 2 → ℝ`. -/
theorem synthA1_mulVec_dotProduct_self (x : Fin 2 → ℝ) :
    (synthA1 *ᵥ x) ⬝ᵥ (synthA1 *ᵥ x) = x ⬝ᵥ x := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

/-- Positive definiteness of `synthQ` and `synthR`. -/
theorem synthQ_posDef : synthQ.PosDef := Matrix.PosDef.one

theorem synthR_posDef : synthR.PosDef := Matrix.PosDef.one

private lemma posDef_fin_two_of_symm_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have hquad : M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10]; ring
  have hmul : M 0 0 * 0 < M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) := by
    rw [mul_zero, hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx <| by ext i; fin_cases i; exacts [h0, hx1]
      have hsq : 0 < (M 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      rw [hx1, mul_zero, add_zero]
      linarith [hsq, show (0 : ℝ) ≤ (M 0 0 * M 1 1 - M 0 1 ^ 2) * 0 ^ 2 by norm_num]
    · linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]
  exact lt_of_mul_lt_mul_left hmul h00.le

/-- Certified common quadratic certificate `P = diag(42, 40)` for `(synthA, synthB, synthQ,
synthR)`. -/
def synthCommonP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 42 else 40) else 0

theorem synthCommonP_def :
    synthCommonP =
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 42 else 40) else 0 := by rfl

/-- Certified linear state-feedback gain `K = [[0, -1/4]]` stabilizing both modes of
`(synthA, synthB)`. -/
noncomputable def synthCommonK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 0 else -1 / 4

theorem synthCommonK_def :
    synthCommonK = Matrix.of fun _ j ↦ if j = 0 then 0 else -1 / 4 := by rfl

private lemma synthCommonP_posDef : synthCommonP.PosDef := by
  have hP_symm : synthCommonP.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [synthCommonP]
  exact posDef_fin_two_of_symm_entries hP_symm
    (by simp [synthCommonP]) (by simp [synthCommonP])

private lemma synthCommon_res_posSemidef (i : Fin 2) :
    (Matrix.lqrBellmanResidual (synthA i) (synthB i) synthQ synthR
      synthCommonP synthCommonP synthCommonK).PosSemidef := by
  have hP_symm : synthCommonP.IsSymm := synthCommonP_posDef.1.isSymm
  have hRes_symm : (Matrix.lqrBellmanResidual (synthA i) (synthB i) synthQ synthR
      synthCommonP synthCommonP synthCommonK).IsSymm :=
    Matrix.isSymm_lqrBellmanResidual _ _ _ hP_symm hP_symm Matrix.isSymm_one Matrix.isSymm_one
  refine (posDef_fin_two_of_symm_entries hRes_symm ?_ ?_).posSemidef
  · fin_cases i <;>
      · simp only [Matrix.lqrBellmanResidual_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, synthA, synthA1, synthA2, synthB_apply,
          synthCommonP, synthCommonK, synthQ, synthR, Matrix.one_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.sum_univ_one]
        norm_num
  · fin_cases i <;>
      · simp only [Matrix.lqrBellmanResidual_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, synthA, synthA1, synthA2, synthB_apply,
          synthCommonP, synthCommonK, synthQ, synthR, Matrix.one_apply, Matrix.of_apply,
          Fin.sum_univ_two, Fin.sum_univ_one]
        norm_num

private lemma synthCommon_bellman_quad (i : Fin 2) (y : Fin 2 → ℝ) :
    (y ⬝ᵥ (synthQ *ᵥ y) + (synthCommonK *ᵥ y) ⬝ᵥ (synthR *ᵥ (synthCommonK *ᵥ y))) +
      (synthA i *ᵥ y + synthB i *ᵥ (synthCommonK *ᵥ y)) ⬝ᵥ
        (synthCommonP *ᵥ (synthA i *ᵥ y + synthB i *ᵥ (synthCommonK *ᵥ y))) ≤
      y ⬝ᵥ (synthCommonP *ᵥ y) := by
  have hq := (synthCommon_res_posSemidef i).dotProduct_mulVec_nonneg y
  rwa [star_trivial, Matrix.dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hq

/-- **Certified LQR upper bound on the synthetic 2D benchmark**: `(synthCommonP, synthCommonK)`
satisfies the switched LQR Bellman inequality for both modes (`i = 0, 1`), certifying
`(J^φ(x₀)).toReal ≤ 42 x₀(0)^2 + 40 x₀(1)^2` for all `x₀ : Fin 2 → ℝ`, and `≤ 42` everywhere on
the unit circle `unitCircleVec θ`. -/
theorem synth_common_lqr_certificate (x₀ : Fin 2 → ℝ) (θ : ℝ) :
    synthCommonP.PosDef ∧
      (∀ i : Fin 2,
        (Matrix.lqrBellmanResidual (synthA i) (synthB i) synthQ synthR
          synthCommonP synthCommonP synthCommonK).PosSemidef) ∧
      (Dynamics.closedLoopValue (fun i y u ↦ synthA i *ᵥ y + synthB i *ᵥ u)
        (realCostENN fun y u ↦ y ⬝ᵥ (synthQ *ᵥ y) + u ⬝ᵥ (synthR *ᵥ u))
        (fun y ↦ synthCommonK *ᵥ y) x₀).toReal ≤ x₀ ⬝ᵥ (synthCommonP *ᵥ x₀) ∧
      (Dynamics.closedLoopValue (fun i y u ↦ synthA i *ᵥ y + synthB i *ᵥ u)
        (realCostENN fun y u ↦ y ⬝ᵥ (synthQ *ᵥ y) + u ⬝ᵥ (synthR *ᵥ u))
        (fun y ↦ synthCommonK *ᵥ y) (unitCircleVec θ)).toReal ≤ 42 := by
  have hP_pos := synthCommonP_posDef
  have hbound : ∀ z : Fin 2 → ℝ,
      (Dynamics.closedLoopValue (fun i y u ↦ synthA i *ᵥ y + synthB i *ᵥ u)
        (realCostENN fun y u ↦ y ⬝ᵥ (synthQ *ᵥ y) + u ⬝ᵥ (synthR *ᵥ u))
        (fun y ↦ synthCommonK *ᵥ y) z).toReal ≤ z ⬝ᵥ (synthCommonP *ᵥ z) := by
    intro z
    rw [realCostENN_def]
    refine Dynamics.toReal_closedLoopValue_le_of_bellmanIneq
      (fun i y u ↦ synthA i *ᵥ y + synthB i *ᵥ u)
      (fun y u ↦ y ⬝ᵥ (synthQ *ᵥ y) + u ⬝ᵥ (synthR *ᵥ u))
      (fun y ↦ synthCommonK *ᵥ y)
      (fun y ↦ y ⬝ᵥ (synthCommonP *ᵥ y))
      (fun y ↦ add_nonneg (by simpa only [star_trivial] using
          synthQ_posDef.posSemidef.dotProduct_mulVec_nonneg y)
        (by simpa only [star_trivial] using
          synthR_posDef.posSemidef.dotProduct_mulVec_nonneg (synthCommonK *ᵥ y)))
      (fun y ↦ by simpa only [star_trivial] using hP_pos.posSemidef.dotProduct_mulVec_nonneg y)
      (fun y i ↦ synthCommon_bellman_quad i y) z
  have hunit_le : unitCircleVec θ ⬝ᵥ (synthCommonP *ᵥ unitCircleVec θ) ≤ 42 := by
    have heval : unitCircleVec θ ⬝ᵥ (synthCommonP *ᵥ unitCircleVec θ) =
        42 * (Real.cos θ) ^ 2 + 40 * (Real.sin θ) ^ 2 := by
      simp [synthCommonP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [heval]
    nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
  exact ⟨hP_pos, synthCommon_res_posSemidef, hbound x₀,
    le_trans (hbound (unitCircleVec θ)) hunit_le⟩

end SyntheticBenchmark

/-! ### Section 3: Building Temperature Regulation Setup and Empirical Cost Lower Bound -/

section BuildingBenchmarkAndMonteCarlo

/-- State and input dimension `n = m = 3` of the three-zone building benchmark (`line 978`). -/
def buildingDim : ℕ := 3

/-- Number of switching modes `M = 4` (`2²` door configurations, `line 976`). -/
def buildingModes : ℕ := 4

/-- Constant reference temperature `T_ref = 24 °C` (`line 978`, `line 1002`). -/
def buildingRefTemp : ℝ := 24

/-- Initial zone temperatures `(29, 19, 29)ᵀ °C` (`line 1002`). -/
def buildingInitTemp : Fin 3 → ℝ := ![29, 19, 29]

/-- Initial temperature deviation `x₀ = (5, -5, 5)ᵀ` (`line 1004`). -/
def buildingInitDeviation : Fin 3 → ℝ := ![5, -5, 5]

/-- Exact relation `x₀ = T_init - T_ref` (`lines 1002–1005`). -/
theorem buildingInitDeviation_eq :
    buildingInitDeviation = fun i ↦ buildingInitTemp i - buildingRefTemp := by
  ext i; fin_cases i <;> simp [buildingInitDeviation, buildingInitTemp, buildingRefTemp] <;>
    norm_num

/-- Closed-loop simulation horizon `T = 300` (`line 1009`). -/
def buildingSimHorizon : ℕ := 300

/-- Number of Monte Carlo trials `50` (`line 1009`). -/
def buildingNumTrials : ℕ := 50

/-- Number of `N`-step switching scenarios over `M` modes is `M ^ N`. -/
theorem card_scenarioPaths (M N : ℕ) : Fintype.card (Fin N → Fin M) = M ^ N := by
  simp

/-- Number of `N`-step switching scenarios in the 4-mode building benchmark is `4 ^ N`. -/
theorem card_buildingScenarioPaths (N : ℕ) :
    Fintype.card (Fin N → Fin buildingModes) = 4 ^ N := by
  rw [buildingModes]; simp

/-- Scenario-tree decision node count identity `3 * ∑_{k < N} 4^k + 1 = 4^N`, matching the
`≈ (1/3) 4^N` decision-variable count in `line 989`. -/
theorem buildingScenarioTree_var_count (N : ℕ) :
    3 * (∑ k ∈ Finset.range N, 4 ^ k) + 1 = 4 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    omega

/-- Empirical Monte Carlo average cumulative cost over `K` sampled switching sequences and
simulation horizon `T` (`\label{eq:Jmc}`, line 1015). -/
noncomputable def monteCarloAvgCost {M n m K : ℕ}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (σs : Fin K → ℕ → Fin M) (x₀ : Fin n → ℝ) (T : ℕ) : ℝ :=
  (∑ i : Fin K, finiteHorizonCost f c φ (σs i) x₀ T) / (K : ℝ)

theorem monteCarloAvgCost_def {M n m K : ℕ}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (σs : Fin K → ℕ → Fin M) (x₀ : Fin n → ℝ) (T : ℕ) :
    monteCarloAvgCost f c φ σs x₀ T =
      (∑ i : Fin K, finiteHorizonCost f c φ (σs i) x₀ T) / (K : ℝ) := by rfl

/-- Nonnegativity of `monteCarloAvgCost` for nonnegative stage costs. -/
theorem monteCarloAvgCost_nonneg {M n m K : ℕ}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (σs : Fin K → ℕ → Fin M) (x₀ : Fin n → ℝ) (T : ℕ) :
    0 ≤ monteCarloAvgCost f c φ σs x₀ T := by
  rw [monteCarloAvgCost_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ finiteHorizonCost_nonneg f c φ (σs i) x₀ hc T)
    (Nat.cast_nonneg K)

/-- **Empirical finite-horizon lower bound (`line 1018`)**: whenever `J^φ(x₀)` is finite, the
empirical Monte Carlo average cost `J_avg_T` over any nonempty finite ensemble `{σ_i}_{i < K}` is a
lower bound on `(J^φ(x₀)).toReal`. -/
theorem monteCarloAvgCost_le_toReal_closedLoopValue {M n m K : ℕ} [NeZero K]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (σs : Fin K → ℕ → Fin M) (x₀ : Fin n → ℝ) (T : ℕ)
    (hfin : Dynamics.closedLoopValue f (realCostENN c) φ x₀ ≠ ⊤) :
    monteCarloAvgCost f c φ σs x₀ T ≤
      (Dynamics.closedLoopValue f (realCostENN c) φ x₀).toReal := by
  rw [monteCarloAvgCost_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  rw [div_le_iff₀ hK_pos]
  have hsum : (∑ i : Fin K, finiteHorizonCost f c φ (σs i) x₀ T) ≤
      ∑ _ : Fin K, (Dynamics.closedLoopValue f (realCostENN c) φ x₀).toReal :=
    Finset.sum_le_sum fun i _ ↦ finiteHorizonCost_le_toReal_closedLoopValue f c φ (σs i) x₀ T hfin
  simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum

/-- **Sandwich inequality `J_avg_T ≤ (J^φ(x₀)).toReal ≤ V(x₀)` (`line 1018`)** for any
path-complete certified upper bound `(V, π)` over a reachability graph `(nodes, H)` of a
path-complete digraph `G`. -/
theorem monteCarloAvgCost_le_pathCompleteValue {M n m K : ℕ} [NeZero M] [NeZero K]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    (Tset : Set ((Fin n → ℝ) → ℝ)) (hT : Tset ⊆ nonnegStateFun n)
    (V : S → (Fin n → ℝ) → ℝ) (hVT : ∀ α : S, V α ∈ Tset)
    (π : ↥nodes → (Fin n → ℝ) → (Fin m → ℝ)) (hineq : GraphBellmanIneq f c G nodes V π)
    (σs : Fin K → ℕ → Fin M) (x₀ : Fin n → ℝ) (T : ℕ) :
    let Astar := pathCompletePolicyMinimizer nodes hH.1 hH.2.1 V
    let φ := pathCompletePolicy π Astar
    monteCarloAvgCost f c φ σs x₀ T ≤
        (Dynamics.closedLoopValue f (realCostENN c) φ x₀).toReal ∧
      (Dynamics.closedLoopValue f (realCostENN c) φ x₀).toReal ≤
        pathCompleteValue nodes hH.1 hH.2.1 V x₀ := by
  intro Astar φ
  have hthm := upperBound_general_minimizer f c hc hH Tset hT V hVT π hineq x₀
  have hV_nn : 0 ≤ pathCompleteValue nodes hH.1 hH.2.1 V x₀ :=
    (mem_nonnegStateFun_iff _).mp
      (nonneg_pathCompleteValue nodes hH.1 hH.2.1 V fun α ↦ hT (hVT α)) x₀
  have hfin : Dynamics.closedLoopValue f (realCostENN c) φ x₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hthm.2.1
  exact ⟨monteCarloAvgCost_le_toReal_closedLoopValue f c φ σs x₀ T hfin,
    ENNReal.toReal_le_of_le_ofReal hV_nn hthm.2.1⟩

end BuildingBenchmarkAndMonteCarlo

/-! ### Section 4: Causal Scenario-Tree Robust MPC with Terminal Cost (`lines 991–1000`) -/

section RobustMpcTerminalCost

/-- Optimal `N`-step causal scenario-tree robust MPC value function `V_N(x)` with real-valued
stage cost `c` and terminal cost `Vf : (Fin n → ℝ) → ℝ` (`line 991`). -/
noncomputable def rmpcOptValueReal {M n m : ℕ}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Vf : (Fin n → ℝ) → ℝ) (N : ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  Dynamics.rmpcOptValue f (realCostENN c) (fun z ↦ ENNReal.ofReal (Vf z)) N x

theorem rmpcOptValueReal_def {M n m : ℕ}
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (Vf : (Fin n → ℝ) → ℝ) (N : ℕ) (x : Fin n → ℝ) :
    rmpcOptValueReal f c Vf N x =
      Dynamics.rmpcOptValue f (realCostENN c) (fun z ↦ ENNReal.ofReal (Vf z)) N x := by rfl

/-- Lifting a real-valued `RobustBellmanIneq` (`Vf ∈ nonnegStateFun n`) to the extended-real
Bellman inequality on `ENNReal.ofReal ∘ Vf`. -/
theorem robustBellmanIneq_ennReal_of_real {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (Vf : (Fin n → ℝ) → ℝ)
    (hVf : Vf ∈ nonnegStateFun n) (hrb : RobustBellmanIneq f c φ Vf) (z : Fin n → ℝ) :
    realCostENN c z (φ z) + (⨆ i : Fin M, ENNReal.ofReal (Vf (f i z (φ z)))) ≤
      ENNReal.ofReal (Vf z) := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max (fun i : Fin M ↦ Vf (f i z (φ z)))
  have hsup : (⨆ i : Fin M, ENNReal.ofReal (Vf (f i z (φ z)))) ≤
      ENNReal.ofReal (Vf (f i₀ z (φ z))) :=
    iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hi₀ i)
  rw [realCostENN_apply]
  refine le_trans (add_le_add le_rfl hsup) ?_
  rw [← ENNReal.ofReal_add (hc z (φ z)) ((mem_nonnegStateFun_iff Vf).mp hVf _)]
  exact ENNReal.ofReal_le_ofReal ((robustBellmanIneq_iff_forall f c φ Vf).mp hrb z i₀)

/-- **Horizon monotonicity for robust MPC**: when `Vf ∈ nonnegStateFun n` satisfies
`RobustBellmanIneq f c φ Vf`, `rmpcOptValueReal` is nonincreasing in the prediction horizon `N`. -/
theorem rmpcOptValueReal_succ_le {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (Vf : (Fin n → ℝ) → ℝ)
    (hVf : Vf ∈ nonnegStateFun n) (hrb : RobustBellmanIneq f c φ Vf)
    (N : ℕ) (x : Fin n → ℝ) :
    rmpcOptValueReal f c Vf (N + 1) x ≤ rmpcOptValueReal f c Vf N x :=
  Dynamics.rmpcOptValue_succ_le_of_bellmanIneq f (realCostENN c)
    (fun z ↦ ENNReal.ofReal (Vf z)) φ (robustBellmanIneq_ennReal_of_real f c hc φ Vf hVf hrb) N x

/-- **Terminal-cost upper bound (`line 1000`)**: for every prediction horizon `N`,
`rmpcOptValueReal f c Vf N x ≤ ENNReal.ofReal (Vf x)` (and hence finite with `.toReal ≤ Vf x`). -/
theorem rmpcOptValueReal_le_vf {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (Vf : (Fin n → ℝ) → ℝ)
    (hVf : Vf ∈ nonnegStateFun n) (hrb : RobustBellmanIneq f c φ Vf)
    (N : ℕ) (x : Fin n → ℝ) :
    rmpcOptValueReal f c Vf N x ≤ ENNReal.ofReal (Vf x) ∧
      rmpcOptValueReal f c Vf N x ≠ ⊤ ∧
      (rmpcOptValueReal f c Vf N x).toReal ≤ Vf x := by
  have hle := Dynamics.rmpcOptValue_le_vf_of_bellmanIneq f (realCostENN c)
    (fun z ↦ ENNReal.ofReal (Vf z)) φ (robustBellmanIneq_ennReal_of_real f c hc φ Vf hVf hrb) N x
  exact ⟨hle, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
    ENNReal.toReal_le_of_le_ofReal ((mem_nonnegStateFun_iff Vf).mp hVf x) hle⟩

/-- **Recursive optimal cost decrease (`line 991`, `[Proposition 2.34]{Rawlings}`)**: if
`Vf ∈ nonnegStateFun n` satisfies `RobustBellmanIneq f c φ Vf` and `πOpt` attains the `(N + 1)`-step
robust MPC value at `x`, then its initial input `u₀ = πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0`
satisfies `c(x, u₀) + V_{N+1}(f_i(x, u₀)) ≤ V_{N+1}(x)` for every mode `i : Fin M` (both in
`ℝ≥0∞` and as `.toReal` real inequalities). -/
theorem rmpcOptValueReal_recursive_decrease {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (Vf : (Fin n → ℝ) → ℝ)
    (hVf : Vf ∈ nonnegStateFun n) (hrb : RobustBellmanIneq f c φ Vf)
    (N : ℕ) (x : Fin n → ℝ) (πOpt : Dynamics.CausalTreePolicy (Fin M) (Fin m → ℝ) (N + 1))
    (hopt : Dynamics.rmpcWorstCaseCost f (realCostENN c) (fun z ↦ ENNReal.ofReal (Vf z))
      (N + 1) x πOpt = rmpcOptValueReal f c Vf (N + 1) x) (i : Fin M) :
    let u₀ := πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0
    realCostENN c x u₀ + rmpcOptValueReal f c Vf (N + 1) (f i x u₀) ≤
        rmpcOptValueReal f c Vf (N + 1) x ∧
      c x u₀ + (rmpcOptValueReal f c Vf (N + 1) (f i x u₀)).toReal ≤
        (rmpcOptValueReal f c Vf (N + 1) x).toReal := by
  intro u₀
  have henn := Dynamics.rmpcOptValue_recursive_decrease f (realCostENN c)
    (fun z ↦ ENNReal.ofReal (Vf z)) φ
    (robustBellmanIneq_ennReal_of_real f c hc φ Vf hVf hrb) N x πOpt hopt i
  have hfin_x : rmpcOptValueReal f c Vf (N + 1) x ≠ ⊤ :=
    (rmpcOptValueReal_le_vf f c hc φ Vf hVf hrb (N + 1) x).2.1
  have hfin_next : rmpcOptValueReal f c Vf (N + 1) (f i x u₀) ≠ ⊤ :=
    (rmpcOptValueReal_le_vf f c hc φ Vf hVf hrb (N + 1) (f i x u₀)).2.1
  have htr := ENNReal.toReal_mono hfin_x henn
  rw [realCostENN_apply, ← rmpcOptValueReal_def,
    ENNReal.toReal_add ENNReal.ofReal_ne_top hfin_next,
    ENNReal.toReal_ofReal (hc x u₀)] at htr
  exact ⟨henn, htr⟩

/-- **Unconditional infimal recursive Bellman inequality for `rmpcOptValueReal`**: without assuming
attainment of the outer infimum, `⨅ u, (c(x, u) + ⨆ i, V_{N+1}(f_i(x, u))) ≤ V_{N+1}(x)`. -/
theorem rmpcOptValueReal_bellman_ineq_inf {M n m : ℕ} [NeZero M]
    (f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (hc : ∀ y u, 0 ≤ c y u)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (Vf : (Fin n → ℝ) → ℝ)
    (hVf : Vf ∈ nonnegStateFun n) (hrb : RobustBellmanIneq f c φ Vf)
    (N : ℕ) (x : Fin n → ℝ) :
    ⨅ u : Fin m → ℝ, (realCostENN c x u + ⨆ i : Fin M, rmpcOptValueReal f c Vf (N + 1) (f i x u)) ≤
      rmpcOptValueReal f c Vf (N + 1) x :=
  Dynamics.rmpcOptValue_bellman_ineq_inf f (realCostENN c)
    (fun z ↦ ENNReal.ofReal (Vf z)) φ (robustBellmanIneq_ennReal_of_real f c hc φ Vf hVf hrb) N x

/-- **Single-node SDP quadratic terminal cost (`line 994`)**: for `Vf(x) = xᵀ P x` certified by
`lqrBellmanResidual (A i) (B i) Q R P P K ≥ 0`, robust MPC enjoys recursive optimal cost decrease
and the infimal Bellman inequality at every horizon `N + 1`. -/
theorem rmpcOptValueReal_singleNodeSDP_recursive_decrease {M n m : ℕ} [NeZero M]
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hRes : ∀ i : Fin M, (Matrix.lqrBellmanResidual (A i) (B i) Q R P P K).PosSemidef)
    (N : ℕ) (x : Fin n → ℝ) :
    let f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) := fun i y u ↦ A i *ᵥ y + B i *ᵥ u
    let c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun y u ↦ y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)
    let Vf : (Fin n → ℝ) → ℝ := quadraticForm P
    rmpcOptValueReal f c Vf (N + 1) x ≤ ENNReal.ofReal (Vf x) ∧
      (⨅ u : Fin m → ℝ,
        (realCostENN c x u + ⨆ i : Fin M, rmpcOptValueReal f c Vf (N + 1) (f i x u)) ≤
          rmpcOptValueReal f c Vf (N + 1) x) ∧
      ∀ (πOpt : Dynamics.CausalTreePolicy (Fin M) (Fin m → ℝ) (N + 1)),
        Dynamics.rmpcWorstCaseCost f (realCostENN c) (fun z ↦ ENNReal.ofReal (Vf z))
          (N + 1) x πOpt = rmpcOptValueReal f c Vf (N + 1) x →
        ∀ i : Fin M,
          let u₀ := πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0
          realCostENN c x u₀ + rmpcOptValueReal f c Vf (N + 1) (f i x u₀) ≤
            rmpcOptValueReal f c Vf (N + 1) x := by
  intro f c Vf
  have hc : ∀ y u, 0 ≤ c y u := fun y u ↦
    add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg y)
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)
  have hVf : Vf ∈ nonnegStateFun n := quadraticForm_mem_nonnegStateFun hP
  have hrb : RobustBellmanIneq f c (fun y ↦ K *ᵥ y) Vf := by
    rw [robustBellmanIneq_iff_forall]; intro y i
    have hq := (hRes i).dotProduct_mulVec_nonneg y
    rw [star_trivial, Matrix.dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hq
    exact hq
  exact ⟨(rmpcOptValueReal_le_vf f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb (N + 1) x).1,
    rmpcOptValueReal_bellman_ineq_inf f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb N x,
    fun πOpt hopt i ↦
      (rmpcOptValueReal_recursive_decrease f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb N x πOpt hopt i).1⟩

/-- **Dual De Bruijn terminal cost (`line 998`)**: for `Vf(x) = max_{α} xᵀ P_α x =
dualDeBruijnQuadValue ℓ P x` certified along the edges of `Digraph.dualDeBruijnGraph (Fin M) ℓ`,
robust MPC enjoys recursive optimal cost decrease and the infimal Bellman inequality at every
horizon `N + 1`. -/
theorem rmpcOptValueReal_dualDeBruijn_recursive_decrease {M n m : ℕ} [NeZero M] (ℓ : ℕ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {P : (Fin ℓ → Fin M) → Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : ∀ α, (P α).PosSemidef)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (hRes : ∀ (α β : Fin ℓ → Fin M) (i : Fin M),
      (Digraph.dualDeBruijnGraph (Fin M) ℓ i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) K).PosSemidef)
    (N : ℕ) (x : Fin n → ℝ) :
    let f : Fin M → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) := fun i y u ↦ A i *ᵥ y + B i *ᵥ u
    let c : (Fin n → ℝ) → (Fin m → ℝ) → ℝ := fun y u ↦ y ⬝ᵥ (Q *ᵥ y) + u ⬝ᵥ (R *ᵥ u)
    let Vf : (Fin n → ℝ) → ℝ := dualDeBruijnQuadValue ℓ P
    rmpcOptValueReal f c Vf (N + 1) x ≤ ENNReal.ofReal (Vf x) ∧
      (⨅ u : Fin m → ℝ,
        (realCostENN c x u + ⨆ i : Fin M, rmpcOptValueReal f c Vf (N + 1) (f i x u)) ≤
          rmpcOptValueReal f c Vf (N + 1) x) ∧
      ∀ (πOpt : Dynamics.CausalTreePolicy (Fin M) (Fin m → ℝ) (N + 1)),
        Dynamics.rmpcWorstCaseCost f (realCostENN c) (fun z ↦ ENNReal.ofReal (Vf z))
          (N + 1) x πOpt = rmpcOptValueReal f c Vf (N + 1) x →
        ∀ i : Fin M,
          let u₀ := πOpt ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0
          realCostENN c x u₀ + rmpcOptValueReal f c Vf (N + 1) (f i x u₀) ≤
            rmpcOptValueReal f c Vf (N + 1) x := by
  intro f c Vf
  have hc : ∀ y u, 0 ≤ c y u := fun y u ↦
    add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg y)
      (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)
  have hVf : Vf ∈ nonnegStateFun n :=
    (mem_nonnegStateFun_iff Vf).mpr (dualDeBruijnQuadValue_nonneg ℓ hP)
  have hG_cc : Digraph.IsCocomplete (Digraph.dualDeBruijnGraph (Fin M) ℓ) :=
    dualDeBruijnGraph_isCocomplete M ℓ
  let hH := hG_cc.isReachabilityGraph_univ
  let πuniv : ↥(Digraph.univNodes (Fin ℓ → Fin M)) → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun _ y ↦ K *ᵥ y
  let Astar : (Fin n → ℝ) → ↥(Digraph.univNodes (Fin ℓ → Fin M)) :=
    fun _ ↦ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩
  have hval_eq : ∀ y : Fin n → ℝ,
      pathCompleteValue (Digraph.univNodes (Fin ℓ → Fin M)) hH.1 hH.2.1
        (fun α ↦ quadraticForm (P α)) y = Vf y := by
    intro y; refine le_antisymm ?_ ?_
    · dsimp only [Vf]; rw [pathCompleteValue_def, dualDeBruijnQuadValue_def, cocompleteValue_def]
      exact Finset.inf'_le (fun A : ↥(Digraph.univNodes (Fin ℓ → Fin M)) ↦
          A.1.sup' (hH.2.1 A.1 A.2) fun α ↦ quadraticForm (P α) y)
        (Finset.mem_attach _ ⟨Finset.univ, Digraph.mem_univNodes_iff.mpr rfl⟩)
    · rw [pathCompleteValue_def]; refine Finset.le_inf' _ _ fun A _ ↦ ?_
      have hAu : A.1 = Finset.univ := Digraph.mem_univNodes_iff.mp A.2
      dsimp only [Vf]; rw [dualDeBruijnQuadValue_def, cocompleteValue_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
      exact Finset.le_sup' (fun β ↦ quadraticForm (P β) y) (by rw [hAu]; exact Finset.mem_univ α)
  have hAstar : ∀ y : Fin n → ℝ,
      ((Astar y).1.sup' (hH.2.1 _ (Astar y).2) fun α ↦ quadraticForm (P α) y) =
        pathCompleteValue (Digraph.univNodes (Fin ℓ → Fin M)) hH.1 hH.2.1
          (fun α ↦ quadraticForm (P α)) y := fun y ↦ by
    rw [hval_eq y]; dsimp only [Vf]; rw [dualDeBruijnQuadValue_def, cocompleteValue_def]
  have hineq : GraphBellmanIneq f c (Digraph.dualDeBruijnGraph (Fin M) ℓ)
      (Digraph.univNodes (Fin ℓ → Fin M)) (fun α ↦ quadraticForm (P α)) πuniv := by
    rw [graphBellmanIneq_iff]; intro y _ α β i _ hαβ
    have hq := (hRes α β i hαβ).dotProduct_mulVec_nonneg y
    rw [star_trivial, Matrix.dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hq
    exact hq
  have hrb_pc := robustBellmanIneq_of_graphBellmanIneq f c hH
    (fun α ↦ quadraticForm (P α)) πuniv hineq Astar hAstar
  have hrb : RobustBellmanIneq f c (fun y ↦ K *ᵥ y) Vf := by
    rw [robustBellmanIneq_iff_forall]; intro y i
    have hstep := (robustBellmanIneq_iff_forall f c _ _).mp hrb_pc y i
    rw [pathCompletePolicy_apply, hval_eq y, hval_eq (f i y _)] at hstep
    exact hstep
  exact ⟨(rmpcOptValueReal_le_vf f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb (N + 1) x).1,
    rmpcOptValueReal_bellman_ineq_inf f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb N x,
    fun πOpt hopt i ↦
      (rmpcOptValueReal_recursive_decrease f c hc (fun y ↦ K *ᵥ y) Vf hVf hrb N x πOpt hopt i).1⟩

/-! #### Non-Vacuity Witness: 4-Mode 3-Zone Building Thermal Coupling RMPC -/

/-- Three-zone thermally coupled building mode matrix (`buildingDim = 3`, `buildingModes = 4`):
mode `0` has both internal doors closed, mode `1` opens door `(0, 1)`, mode `2` opens door
`(1, 2)`, and mode `3` opens both doors. -/
noncomputable def buildingCoupledA (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    let d1 : ℝ := if i = 1 ∨ i = 3 then 1 / 10 else 0
    let d2 : ℝ := if i = 2 ∨ i = 3 then 1 / 10 else 0
    if r = 0 then (if c = 0 then 1 / 2 - d1 else if c = 1 then d1 else 0)
    else if r = 1 then (if c = 0 then d1 else if c = 1 then 1 / 2 - d1 - d2 else d2)
    else (if c = 1 then d2 else if c = 2 then 1 / 2 - d2 else 0)

theorem buildingCoupledA_def (i : Fin 4) :
    buildingCoupledA i = Matrix.of fun r c ↦
      let d1 : ℝ := if i = 1 ∨ i = 3 then 1 / 10 else 0
      let d2 : ℝ := if i = 2 ∨ i = 3 then 1 / 10 else 0
      if r = 0 then (if c = 0 then 1 / 2 - d1 else if c = 1 then d1 else 0)
      else if r = 1 then (if c = 0 then d1 else if c = 1 then 1 / 2 - d1 - d2 else d2)
      else (if c = 1 then d2 else if c = 2 then 1 / 2 - d2 else 0) := by rfl

private lemma buildingCoupled_bellman_quad (i : Fin 4) (y : Fin 3 → ℝ) :
    (y ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) +
        (((-1 / 2 : ℝ) • y) ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((-1 / 2 : ℝ) • y)))) +
      quadraticForm ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (buildingCoupledA i *ᵥ y + (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((-1 / 2 : ℝ) • y)) ≤
      quadraticForm ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) y := by
  fin_cases i
  · simp only [buildingCoupledA, quadraticForm_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  · simp only [buildingCoupledA, quadraticForm_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    have hsq : 0 ≤ 67 / 100 * (y 0) ^ 2 + 1 / 25 * (y 0 + y 1) ^ 2 +
        67 / 100 * (y 1) ^ 2 + 3 / 4 * (y 2) ^ 2 := by positivity
    linarith
  · simp only [buildingCoupledA, quadraticForm_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    have hsq : 0 ≤ 3 / 4 * (y 0) ^ 2 + 67 / 100 * (y 1) ^ 2 +
        1 / 25 * (y 1 + y 2) ^ 2 + 67 / 100 * (y 2) ^ 2 := by positivity
    linarith
  · simp only [buildingCoupledA, quadraticForm_apply, dotProduct, Matrix.mulVec, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.sum_univ_three]
    norm_num
    have hsq : 0 ≤ 63 / 100 * (y 0) ^ 2 + 3 / 50 * (y 0 + y 1) ^ 2 +
        1 / 50 * (y 0 - y 2) ^ 2 + 3 / 50 * (y 1 + y 2) ^ 2 +
        51 / 100 * (y 1) ^ 2 + 63 / 100 * (y 2) ^ 2 := by positivity
    have hid : y 0 * (2 * y 0) + y 1 * (2 * y 1) + y 2 * (2 * y 2) -
        (y 0 * y 0 + y 1 * y 1 + y 2 * y 2 +
          (1 / 2 * y 0 * (1 / 2 * y 0) + 1 / 2 * y 1 * (1 / 2 * y 1) +
            1 / 2 * y 2 * (1 / 2 * y 2)) +
          ((2 / 5 * y 0 + 1 / 10 * y 1 + -(1 / 2 * y 0)) *
              (2 * (2 / 5 * y 0 + 1 / 10 * y 1 + -(1 / 2 * y 0))) +
            (1 / 10 * y 0 + 3 / 10 * y 1 + 1 / 10 * y 2 + -(1 / 2 * y 1)) *
              (2 * (1 / 10 * y 0 + 3 / 10 * y 1 + 1 / 10 * y 2 + -(1 / 2 * y 1))) +
            (1 / 10 * y 1 + 2 / 5 * y 2 + -(1 / 2 * y 2)) *
              (2 * (1 / 10 * y 1 + 2 / 5 * y 2 + -(1 / 2 * y 2))))) =
        63 / 100 * (y 0) ^ 2 + 3 / 50 * (y 0 + y 1) ^ 2 +
          1 / 50 * (y 0 - y 2) ^ 2 + 3 / 50 * (y 1 + y 2) ^ 2 +
          51 / 100 * (y 1) ^ 2 + 63 / 100 * (y 2) ^ 2 := by ring
    linarith

private lemma buildingCoupledA_mulVec_ones (i : Fin 4) :
    buildingCoupledA i *ᵥ (![1, 1, 1] : Fin 3 → ℝ) = ![1 / 2, 1 / 2, 1 / 2] := by
  ext r
  fin_cases i <;> fin_cases r <;>
    simp [buildingCoupledA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Concrete 4-mode `Fin 3` building RMPC witness**: on the 3-zone thermally coupled building
system (`buildingCoupledA`, `B_i = I₃`, `Q = R = I₃`) with quadratic terminal cost
`Vf(x) = xᵀ (2 I₃) x`:
1. `RobustBellmanIneq` holds for `φ(x) = (-1/2) • x`, bounding `rmpcOptValueReal` at
   `buildingInitDeviation = ![5, -5, 5]` by `ENNReal.ofReal 150` and guaranteeing the infimal
   Bellman inequality at every horizon `N + 1`.
2. At uniform deviation `x₁ = ![1, 1, 1]`, the 1-step causal policy `πOpt _ _ = (-1/3) • x₁`
   attains `rmpcOptValueReal ... 1 x₁ = ENNReal.ofReal (7 / 2) < ENNReal.ofReal 6 = ENNReal.ofReal
   (Vf x₁)` and satisfies `rmpcOptValueReal_recursive_decrease` across all 4 door modes. -/
theorem building_rmpc_witness (N : ℕ) :
    let f : Fin 4 → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun i y u ↦ buildingCoupledA i *ᵥ y + (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u
    let c : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun y u ↦ y ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) +
        u ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u)
    let Vf : (Fin 3 → ℝ) → ℝ := quadraticForm ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    let x₁ : Fin 3 → ℝ := ![1, 1, 1]
    let πOpt : Dynamics.CausalTreePolicy (Fin 4) (Fin 3 → ℝ) 1 :=
      fun _ _ ↦ (-1 / 3 : ℝ) • x₁
    rmpcOptValueReal f c Vf (N + 1) buildingInitDeviation ≤ ENNReal.ofReal 150 ∧
      (⨅ u : Fin 3 → ℝ,
        (realCostENN c buildingInitDeviation u +
          ⨆ i : Fin 4, rmpcOptValueReal f c Vf (N + 1) (f i buildingInitDeviation u)) ≤
          rmpcOptValueReal f c Vf (N + 1) buildingInitDeviation) ∧
      rmpcOptValueReal f c Vf 1 x₁ = ENNReal.ofReal (7 / 2) ∧
      rmpcOptValueReal f c Vf 1 x₁ < ENNReal.ofReal (Vf x₁) ∧
      ∀ i : Fin 4,
        let u₀ := πOpt ⟨0, zero_lt_one⟩ Fin.elim0
        realCostENN c x₁ u₀ + rmpcOptValueReal f c Vf 1 (f i x₁ u₀) ≤
          rmpcOptValueReal f c Vf 1 x₁ := by
  intro f c Vf x₁ πOpt
  have hc : ∀ y u, 0 ≤ c y u := fun y u ↦
    add_nonneg (by simpa only [star_trivial] using
        (Matrix.PosDef.one (R := ℝ) (n := Fin 3)).posSemidef.dotProduct_mulVec_nonneg y)
      (by simpa only [star_trivial] using
        (Matrix.PosDef.one (R := ℝ) (n := Fin 3)).posSemidef.dotProduct_mulVec_nonneg u)
  have hVf : Vf ∈ nonnegStateFun 3 := quadraticForm_mem_nonnegStateFun
    ((Matrix.PosDef.one (R := ℝ) (n := Fin 3)).posSemidef.smul (by norm_num))
  have hrb : RobustBellmanIneq f c (fun y ↦ (-1 / 2 : ℝ) • y) Vf := by
    rw [robustBellmanIneq_iff_forall]; exact fun y i ↦ buildingCoupled_bellman_quad i y
  have hVf_init : Vf buildingInitDeviation = 150 := by
    simp [Vf, buildingInitDeviation, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  have hinit_le := (rmpcOptValueReal_le_vf f c hc (fun y ↦ (-1 / 2 : ℝ) • y) Vf hVf hrb
    (N + 1) buildingInitDeviation).1
  rw [hVf_init] at hinit_le
  have hinit_inf := rmpcOptValueReal_bellman_ineq_inf f c hc (fun y ↦ (-1 / 2 : ℝ) • y)
    Vf hVf hrb N buildingInitDeviation
  have hcost_piOpt : ∀ w : Fin 1 → Fin 4,
      Dynamics.rmpcHorizonCost f (realCostENN c)
        (fun z ↦ ENNReal.ofReal (Vf z)) 1 x₁ πOpt w = ENNReal.ofReal (7 / 2) := fun w ↦ by
    rw [Dynamics.rmpcHorizonCost_def, Fin.sum_univ_one]
    change realCostENN c (Dynamics.causalTreeState f x₁ πOpt w 0) _ +
      ENNReal.ofReal (Vf (Dynamics.causalTreeState f x₁ πOpt w 1)) = _
    rw [Dynamics.causalTreeState_zero,
      Dynamics.causalTreeState_succ_of_lt _ _ _ _ zero_lt_one,
      Dynamics.causalTreeState_zero, realCostENN_apply,
      ← ENNReal.ofReal_add (hc _ _) ((mem_nonnegStateFun_iff Vf).mp hVf _)]
    congr 1
    dsimp only [f]
    rw [buildingCoupledA_mulVec_ones]
    simp [c, Vf, πOpt, x₁, dotProduct, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
      Fin.sum_univ_three]
    norm_num
  have hwc_piOpt : Dynamics.rmpcWorstCaseCost f (realCostENN c)
      (fun z ↦ ENNReal.ofReal (Vf z)) 1 x₁ πOpt = ENNReal.ofReal (7 / 2) := by
    rw [Dynamics.rmpcWorstCaseCost_def]; simp_rw [hcost_piOpt, iSup_const]
  have hopt_x1 : rmpcOptValueReal f c Vf 1 x₁ = ENNReal.ofReal (7 / 2) := by
    refine le_antisymm ?_ ?_
    · rw [← hwc_piOpt, rmpcOptValueReal_def, Dynamics.rmpcOptValue_def]
      exact iInf_le _ πOpt
    · rw [rmpcOptValueReal_def, Dynamics.rmpcOptValue_def]
      refine le_iInf fun π ↦ ?_
      let u₀ : Fin 3 → ℝ := π ⟨0, zero_lt_one⟩ Fin.elim0
      have h0_le : Dynamics.rmpcHorizonCost f (realCostENN c)
          (fun z ↦ ENNReal.ofReal (Vf z)) 1 x₁ π (fun _ ↦ 0) ≤
          Dynamics.rmpcWorstCaseCost f (realCostENN c)
            (fun z ↦ ENNReal.ofReal (Vf z)) 1 x₁ π := by
        rw [Dynamics.rmpcWorstCaseCost_def]; exact le_iSup _ _
      refine le_trans ?_ h0_le
      rw [Dynamics.rmpcHorizonCost_def, Fin.sum_univ_one]
      change _ ≤ realCostENN c (Dynamics.causalTreeState f x₁ π (fun _ ↦ 0) 0) (π 0 _) +
        ENNReal.ofReal (Vf (Dynamics.causalTreeState f x₁ π (fun _ ↦ 0) 1))
      rw [Dynamics.causalTreeState_zero,
        Dynamics.causalTreeState_succ_of_lt _ _ _ _ zero_lt_one,
        Dynamics.causalTreeState_zero, realCostENN_apply,
        ← ENNReal.ofReal_add (hc _ _) ((mem_nonnegStateFun_iff Vf).mp hVf _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpi_all : ∀ (k : Fin 1) (h : Fin k.1 → Fin 4), π k h = u₀ := fun k h ↦ by
        obtain rfl : k = ⟨0, zero_lt_one⟩ := Subsingleton.elim _ _
        exact congrArg (π _) (Subsingleton.elim _ _)
      simp_rw [hpi_all]
      dsimp only [f, x₁]
      rw [buildingCoupledA_mulVec_ones]
      simp [c, Vf, dotProduct, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_three]
      norm_num
      nlinarith [sq_nonneg (u₀ 0 + 1 / 3), sq_nonneg (u₀ 1 + 1 / 3), sq_nonneg (u₀ 2 + 1 / 3)]
  have hVf_x1 : Vf x₁ = 6 := by
    simp [Vf, x₁, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  have hdec := fun i : Fin 4 ↦
    (rmpcOptValueReal_recursive_decrease f c hc (fun y ↦ (-1 / 2 : ℝ) • y) Vf hVf hrb
      0 x₁ πOpt (hwc_piOpt.trans hopt_x1.symm) i).1
  exact ⟨hinit_le, hinit_inf, hopt_x1, by
    rw [hopt_x1, hVf_x1]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num),
    hdec⟩

end RobustMpcTerminalCost

end Papers.arxiv_2607_15055
