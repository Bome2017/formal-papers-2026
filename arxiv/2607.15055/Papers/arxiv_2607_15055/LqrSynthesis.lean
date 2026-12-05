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

/-!
# Matrix Inequalities and Alternating Optimization in the Switched LQR Setting

Formalization of Section 5 (`\label{sec:tractable}`), Appendix A (`\label{app:stabilizing_policy}`),
and Appendix B (`\label{sec:SDP_formu}`) of Ninite–Banse–Berger–Jungers (2026), built on
`PaperLib.Optimization.Control.SwitchedLqr`, `PaperLib.Optimization.Control.SwitchedBellman`,
and `Papers.arxiv_2607_15055.GeneralUpperBounds` under standard Lean axioms.

## Main declarations

- **Switched LQR building blocks**: `switchedLinearDyn`, `linearFeedback`, `quadraticCost`
  (`quadraticCost_nonneg`), `quadraticForm` (`quadraticForm_mem_nonnegStateFun`),
  `pwlPathCompletePolicy`, and `pwlCompletePolicy`.
- **PMI formulation and LQR Theorem 1**: `PathCompleteLqrBmiFeasible`, unconservative
  equivalence `graphBellmanIneq_lqr_iff_pathCompleteLqrBmiFeasible`, automatic strict positive
  definiteness `posDef_of_pathCompleteLqrBmiFeasible` and
  `posDef_forall_of_pathCompleteLqrBmiFeasible`, and LQR Theorem 1 certified upper bounds
  `lqrUpperBound_general` and `lqrUpperBound_general_minimizer`.
- **$P$-step and $K$-step SDP reformulations**: `PStepFeasible`, `PStepTraceSchurFeasible`
  (`pStepTraceSchurFeasible_iff`, `sum_trace_inv_le_of_pStepTraceSchurFeasible`),
  `KStepBmiFeasible`, and Appendix B $3 \times 3$ Schur-complement LMI `KStepSchurLmiFeasible`
  (`kStepSchurLmiFeasible_iff_kStepBmiFeasible`, `kStepBmiFeasible_gamma_pos`,
  `kStepBmiFeasible_mono`, `kStepSchurLmiFeasible_mono`).
- **Algorithm 1 (`\label{alg:alternating_optimization}`)**: `AlternatingOptStep` and
  `AlternatingOptSeq`, proving invariance of `PathCompleteLqrBmiFeasible`, per-iterate Theorem 1
  value-function certification (`alternatingOptSeq_certified_upperBound`), and monotone
  nonincrease (strict decrease when $\gamma_{k+1} < 1$) of $\sum_{\alpha \in \mathcal{S}}
  \mathrm{trace}(P_\alpha^{(k)})$.
- **Appendix A (`\label{app:stabilizing_policy}`)**: `StabilizingLqrFeasible`, $2 \times 2$
  Schur-complement LMI `StabilizationSchurLmiFeasible` (`stabilizationSchurLmiFeasible_iff`),
  exponential convergence to the origin (`tendsto_zero_of_stabilizingLqrFeasible`), and rescaling
  initialization `exists_pos_smul_pathCompleteLqrBmiFeasible_of_stabilizing`.
- **Section 5.2 (`\label{sec:LMIs}`)**: complete-graph LMI `CompleteLqrLmiFeasible`
  (`completeLqrLmiFeasible_iff_dual`, `completeLqrLmiFeasible_iff_primal`), inverse recovery
  (`completeLqr_recover_P`, `completeLqr_recover_K`), and single-SDP upper bound
  `completeLqr_lmi_upperBound`.
- **Multi-node non-vacuity witness**: `switchedLqr_twoNode_complete_witness` on `S = Fin 2`,
  `M = 2`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2607.15055v1`, lines 758–936 and
1102–1146):
- Switched linear dynamics, feedback policies, quadratic costs, and templates
  (`\label{eq:switched_Ax_Bu_controlled}`–`\label{eq:quadratic_template_controlled}`): Section 1.
- Polynomial matrix inequalities (`\label{eq:BMI}`) and Theorem 1 LQR specialization: Section 2.
- $P$-step (`\label{eq:P_step}`), trace Schur-complement SDP (footnote 3), $K$-step
  (`\label{eq:K_step}`), and Appendix B $3 \times 3$ Schur-complement LMI (`\label{sec:SDP_formu}`):
  Section 3.
- Alternating optimization (`\label{alg:alternating_optimization}`): Section 4.
- Stabilization initialization (`\label{app:stabilizing_policy}`, `\label{eq:stabilization_LMIs}`):
  Section 5.
- Complete-graph LMI formulation (`\label{sec:LMIs}`, `\label{eq:PWL_policy}`–
  `\label{eq:lmi_controlled}`): Section 6.
- Concrete `S = Fin 2`, `M = 2` verification witness: Section 7.
-/

public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2607_15055

/-! ### Section 1: Switched LQR Building Blocks -/

section LqrBuildingBlocks

/-- Switched linear state dynamics `x_{k+1} = A_i x_k + B_i u_k`
(`\label{eq:switched_Ax_Bu_controlled}`). -/
@[expose] def switchedLinearDyn {M n m : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin M → Matrix (Fin n) (Fin m) ℝ) (i : Fin M) (x : Fin n → ℝ)
    (u : Fin m → ℝ) : Fin n → ℝ :=
  A i *ᵥ x + B i *ᵥ u

theorem switchedLinearDyn_def {M n m : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin M → Matrix (Fin n) (Fin m) ℝ) :
    switchedLinearDyn A B = fun i x u ↦ A i *ᵥ x + B i *ᵥ u := rfl

@[simp, grind =]
lemma switchedLinearDyn_apply {M n m : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin M → Matrix (Fin n) (Fin m) ℝ) (i : Fin M) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    switchedLinearDyn A B i x u = A i *ᵥ x + B i *ᵥ u := rfl

/-- Linear state-feedback law `π_A(x) = K_A x` (`\label{eq:pwl_policy_general}`). -/
@[expose] def linearFeedback {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  K *ᵥ x

theorem linearFeedback_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) :
    linearFeedback K = fun x ↦ K *ᵥ x := rfl

@[simp, grind =]
lemma linearFeedback_apply {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    linearFeedback K x = K *ᵥ x := rfl

/-- Piecewise-linear feedback controller `φ(x) = K_{A⋆(x)} x` over reachability-graph nodes
(`\label{eq:pwl_policy_general}`). -/
@[expose] def pwlPathCompletePolicy {n m : ℕ} {S : Type*} {nodes : Finset (Finset S)}
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) (Astar : (Fin n → ℝ) → ↥nodes)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  K (Astar x) *ᵥ x

theorem pwlPathCompletePolicy_def {n m : ℕ} {S : Type*} {nodes : Finset (Finset S)}
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) (Astar : (Fin n → ℝ) → ↥nodes) :
    pwlPathCompletePolicy K Astar = fun x ↦ K (Astar x) *ᵥ x := rfl

@[simp, grind =]
lemma pwlPathCompletePolicy_apply {n m : ℕ} {S : Type*} {nodes : Finset (Finset S)}
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) (Astar : (Fin n → ℝ) → ↥nodes)
    (x : Fin n → ℝ) :
    pwlPathCompletePolicy K Astar x = K (Astar x) *ᵥ x := rfl

theorem pwlPathCompletePolicy_eq_pathCompletePolicy {n m : ℕ} {S : Type*}
    {nodes : Finset (Finset S)} (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (Astar : (Fin n → ℝ) → ↥nodes) :
    pwlPathCompletePolicy K Astar =
      pathCompletePolicy (fun a ↦ linearFeedback (K a)) Astar := by
  funext x
  rw [pwlPathCompletePolicy_apply, pathCompletePolicy_apply, linearFeedback_apply]

/-- Piecewise-linear feedback controller `φ(x) = K_{κ(x)} x` in the complete-graph case
(`\label{eq:PWL_policy}`). -/
@[expose] def pwlCompletePolicy {n m : ℕ} {S : Type*} (K : S → Matrix (Fin m) (Fin n) ℝ)
    (κ : (Fin n → ℝ) → S) (x : Fin n → ℝ) : Fin m → ℝ :=
  K (κ x) *ᵥ x

theorem pwlCompletePolicy_def {n m : ℕ} {S : Type*} (K : S → Matrix (Fin m) (Fin n) ℝ)
    (κ : (Fin n → ℝ) → S) :
    pwlCompletePolicy K κ = fun x ↦ K (κ x) *ᵥ x := rfl

@[simp, grind =]
lemma pwlCompletePolicy_apply {n m : ℕ} {S : Type*} (K : S → Matrix (Fin m) (Fin n) ℝ)
    (κ : (Fin n → ℝ) → S) (x : Fin n → ℝ) :
    pwlCompletePolicy K κ x = K (κ x) *ᵥ x := rfl

theorem pwlCompletePolicy_eq_completeMinPolicy {n m : ℕ} {S : Type*}
    (K : S → Matrix (Fin m) (Fin n) ℝ) (κ : (Fin n → ℝ) → S) :
    pwlCompletePolicy K κ = completeMinPolicy (fun α ↦ linearFeedback (K α)) κ := by
  funext x
  rw [pwlCompletePolicy_apply, completeMinPolicy_apply, linearFeedback_apply]

/-- Quadratic stage cost `c(x, u) = xᵀ Q x + uᵀ R u` (`\label{eq:quadratic_cost_controlled}`). -/
@[expose] def quadraticCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

theorem quadraticCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) :
    quadraticCost Q R = fun x u ↦ x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl

@[simp, grind =]
lemma quadraticCost_apply {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    quadraticCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) := rfl

/-- Nonnegativity of `quadraticCost` whenever `Q` and `R` are positive semidefinite. -/
theorem quadraticCost_nonneg {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    0 ≤ quadraticCost Q R x u :=
  add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)

/-- Quadratic state template `V_α(x) = xᵀ P_α x` (`\label{eq:quadratic_template_controlled}`). -/
@[expose] def quadraticForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

theorem quadraticForm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadraticForm P = fun x ↦ x ⬝ᵥ (P *ᵥ x) := rfl

@[simp, grind =]
lemma quadraticForm_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadraticForm P x = x ⬝ᵥ (P *ᵥ x) := rfl

/-- Nonnegativity of `quadraticForm P` when `P.PosSemidef`. -/
theorem quadraticForm_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x : Fin n → ℝ) :
    0 ≤ quadraticForm P x := by
  simpa only [quadraticForm_apply, star_trivial] using hP.dotProduct_mulVec_nonneg x

/-- Membership of `quadraticForm P` in `nonnegStateFun n` when `P.PosSemidef`. -/
theorem quadraticForm_mem_nonnegStateFun {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) :
    quadraticForm P ∈ nonnegStateFun n :=
  (mem_nonnegStateFun_iff _).mpr (quadraticForm_nonneg hP)

/-- Identification of `pathCompleteValue` on quadratic forms `x ↦ xᵀ P_α x` with
`Matrix.quadMinMax`. -/
theorem pathCompleteValue_quadraticForm_eq_quadMinMax {n : ℕ} {S : Type*}
    (nodes : Finset (Finset S)) (hne : nodes.Nonempty) (hnodes : ∀ A ∈ nodes, A.Nonempty)
    (P : S → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    pathCompleteValue nodes hne hnodes (fun α ↦ quadraticForm (P α)) x =
      Matrix.quadMinMax nodes hne id hnodes P x := by
  rw [pathCompleteValue_def, Matrix.quadMinMax_def]
  rfl

end LqrBuildingBlocks

/-! ### Section 2: PMI Formulation (`\label{eq:BMI}`) and LQR Theorem 1 -/

section PathCompleteBmiDefs

variable {M n m : ℕ} {S : Type*}
  (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (G : Fin M → Digraph S) (nodes : Finset (Finset S))
  (P : S → Matrix (Fin n) (Fin n) ℝ) (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)

/-- Feasibility of the switched LQR polynomial matrix inequalities (`\label{eq:BMI}`):
`P_α ⪰ Q + K_Aᵀ R K_A + (A_i + B_i K_A)ᵀ P_β (A_i + B_i K_A)` for every `A ∈ nodes` and
every edge `(α, β, i)` with `α ∈ A`. -/
@[expose] def PathCompleteLqrBmiFeasible : Prop :=
  ∀ (a : ↥nodes) (α β : S) (i : Fin M),
    α ∈ a.1 → (G i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef

theorem pathCompleteLqrBmiFeasible_def :
    PathCompleteLqrBmiFeasible A B Q R G nodes P K =
      (∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef) := rfl

@[grind =]
theorem pathCompleteLqrBmiFeasible_iff :
    PathCompleteLqrBmiFeasible A B Q R G nodes P K ↔
      ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K a)).PosSemidef :=
  Iff.rfl

end PathCompleteBmiDefs

section PathCompleteBmiTheorems

/-- **Unconservative equivalence (`main.tex`, lines 762, 800–812)**: for symmetric `P_α`, `Q`,
and `R`, the pointwise functional Bellman inequalities `GraphBellmanIneq` on quadratic forms
and linear feedback laws are equivalent to the matrix inequalities `PathCompleteLqrBmiFeasible`. -/
theorem graphBellmanIneq_lqr_iff_pathCompleteLqrBmiFeasible {M n m : ℕ} {S : Type*}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (G : Fin M → Digraph S) (nodes : Finset (Finset S))
    {P : S → Matrix (Fin n) (Fin n) ℝ} (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (hP : ∀ α, (P α).IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    GraphBellmanIneq (switchedLinearDyn A B) (quadraticCost Q R) G nodes
        (fun α ↦ quadraticForm (P α)) (fun a ↦ linearFeedback (K a)) ↔
      PathCompleteLqrBmiFeasible A B Q R G nodes P K := by
  rw [graphBellmanIneq_iff, pathCompleteLqrBmiFeasible_iff]
  refine ⟨fun h a α β i hα hαβ ↦ ?_, fun h x a α β i hα hαβ ↦ ?_⟩
  · rw [Matrix.posSemidef_lqrBellmanResidual_iff_forall (hP α) (hP β) hQ hR]
    intro x
    simpa [switchedLinearDyn_apply, linearFeedback_apply, quadraticCost_apply,
      quadraticForm_apply, add_assoc] using h x a α β i hα hαβ
  · have hpt := (Matrix.posSemidef_lqrBellmanResidual_iff_forall (hP α) (hP β) hQ hR).mp
      (h a α β i hα hαβ) x
    simpa [switchedLinearDyn_apply, linearFeedback_apply, quadraticCost_apply,
      quadraticForm_apply, add_assoc] using hpt

/-- **Automatic strict positive definiteness**: if `PathCompleteLqrBmiFeasible` holds with
`Q.PosDef`, `R.PosSemidef`, `∀ γ, (P γ).PosSemidef`, and node `α` has at least one covering
outgoing edge in `(nodes, G)`, then `P α` is strictly positive definite. -/
theorem posDef_of_pathCompleteLqrBmiFeasible {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hbmi : PathCompleteLqrBmiFeasible A B Q R G nodes P K)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP_psd : ∀ γ, (P γ).PosSemidef)
    {α : S} (hedge : ∃ (a : ↥nodes) (β : S) (i : Fin M), α ∈ a.1 ∧ (G i).Adj α β) :
    (P α).PosDef := by
  obtain ⟨a, β, i, hα, hαβ⟩ := hedge
  exact Matrix.posDef_of_posSemidef_lqrBellmanResidual (hbmi a α β i hα hαβ) hQ hR (hP_psd β)

/-- Uniform strict positive definiteness `∀ α, (P α).PosDef` when every node `α` has at least
one covering outgoing edge in `(nodes, G)`. -/
theorem posDef_forall_of_pathCompleteLqrBmiFeasible {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hbmi : PathCompleteLqrBmiFeasible A B Q R G nodes P K)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP_psd : ∀ γ, (P γ).PosSemidef)
    (hcov : ∀ α : S, ∃ (a : ↥nodes) (β : S) (i : Fin M), α ∈ a.1 ∧ (G i).Adj α β) :
    ∀ α : S, (P α).PosDef :=
  fun α ↦ posDef_of_pathCompleteLqrBmiFeasible hbmi hQ hR hP_psd (hcov α)

/-- **LQR specialization of Theorem 1**: along any reachability graph `(nodes, H)` of a
path-complete digraph `G`, any solution `(P, K)` to `PathCompleteLqrBmiFeasible` with
`Q.PosSemidef`, `R.PosSemidef`, and `∀ α, (P α).PosSemidef` yields the certified upper bound
`J⋆(x) ≤ J^φ(x) ≤ Matrix.quadMinMax nodes hH.1 id hH.2.1 P x` for every `x : Fin n → ℝ`. -/
theorem lqrUpperBound_general {M n m : ℕ} [NeZero M]
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    {P : S → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosSemidef)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (hbmi : PathCompleteLqrBmiFeasible A B Q R G nodes P K)
    (Astar : (Fin n → ℝ) → ↥nodes)
    (hAstar : ∀ y : Fin n → ℝ,
      ((Astar y).1.sup' (hH.2.1 _ (Astar y).2) fun α ↦ quadraticForm (P α) y) =
        Matrix.quadMinMax nodes hH.1 id hH.2.1 P y)
    (x : Fin n → ℝ) :
    Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x ≤
        Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x ∧
      Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x ≤
        ENNReal.ofReal (Matrix.quadMinMax nodes hH.1 id hH.2.1 P x) ∧
      (Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x).toReal ≤
        (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x).toReal ∧
      (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x).toReal ≤
        Matrix.quadMinMax nodes hH.1 id hH.2.1 P x := by
  have hineq : GraphBellmanIneq (switchedLinearDyn A B) (quadraticCost Q R) G nodes
      (fun α ↦ quadraticForm (P α)) (fun a ↦ linearFeedback (K a)) :=
    (graphBellmanIneq_lqr_iff_pathCompleteLqrBmiFeasible A B G nodes K
      (fun α ↦ (hP α).1.isSymm) hQ.1.isSymm hR.1.isSymm).mpr hbmi
  have hthm := upperBound_general (switchedLinearDyn A B) (quadraticCost Q R)
    (quadraticCost_nonneg hQ hR) hH (nonnegStateFun n) Set.Subset.rfl
    (fun α ↦ quadraticForm (P α)) (fun α ↦ quadraticForm_mem_nonnegStateFun (hP α))
    (fun a ↦ linearFeedback (K a)) hineq Astar
    (fun y ↦ by rw [pathCompleteValue_quadraticForm_eq_quadMinMax]; exact hAstar y) x
  rw [← pwlPathCompletePolicy_eq_pathCompletePolicy,
    pathCompleteValue_quadraticForm_eq_quadMinMax] at hthm
  exact hthm

/-- Canonical selector specialization of `lqrUpperBound_general` using
`Dynamics.quadMinMaxMinimizer`. -/
theorem lqrUpperBound_general_minimizer {M n m : ℕ} [NeZero M]
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    {P : S → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosSemidef)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (hbmi : PathCompleteLqrBmiFeasible A B Q R G nodes P K) (x : Fin n → ℝ) :
    let Astar := Dynamics.quadMinMaxMinimizer nodes hH.1 hH.2.1 P
    Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x ≤
        Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x ∧
      Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x ≤
        ENNReal.ofReal (Matrix.quadMinMax nodes hH.1 id hH.2.1 P x) ∧
      (Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x).toReal ≤
        (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x).toReal ∧
      (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy K Astar) x).toReal ≤
        Matrix.quadMinMax nodes hH.1 id hH.2.1 P x :=
  lqrUpperBound_general A B hQ hR hH hP K hbmi
    (Dynamics.quadMinMaxMinimizer nodes hH.1 hH.2.1 P)
    (Dynamics.quadMinMaxMinimizer_spec nodes hH.1 hH.2.1 P) x

end PathCompleteBmiTheorems

/-! ### Section 3: $P$-Step (`\label{eq:P_step}`), $K$-Step (`\label{eq:K_step}`), & Appendix B -/

section PStepAndKStep

section Defs
variable {M n m : ℕ} {S : Type*}
  (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (G : Fin M → Digraph S) (nodes : Finset (Finset S))

/-- Feasibility of the $P$-step LMI (`\label{eq:P_step}`) in `{P_α}_{α ∈ S}` for fixed
feedback gains `{K_A}_{A ∈ nodes}`. -/
@[expose] def PStepFeasible (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (P : S → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PathCompleteLqrBmiFeasible A B Q R G nodes P K

theorem pStepFeasible_def (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (P : S → Matrix (Fin n) (Fin n) ℝ) :
    PStepFeasible A B Q R G nodes K P = PathCompleteLqrBmiFeasible A B Q R G nodes P K := rfl

@[grind =]
theorem pStepFeasible_iff (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (P : S → Matrix (Fin n) (Fin n) ℝ) :
    PStepFeasible A B Q R G nodes K P ↔ PathCompleteLqrBmiFeasible A B Q R G nodes P K :=
  Iff.rfl

/-- Epigraph LMI `Matrix.traceSchurLMI P_α S_α ⪰ 0` (`fromBlocks P_α 1 1 S_α ⪰ 0`) bounding
`P_α ⪰ S_α⁻¹` and `∑ α, (S_α⁻¹).trace ≤ ∑ α, (P_α).trace` (footnote 3). -/
@[expose] def PStepTraceSchurFeasible (P S_mat : S → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ α : S, (Matrix.traceSchurLMI (P α) (S_mat α)).PosSemidef

theorem pStepTraceSchurFeasible_def (P S_mat : S → Matrix (Fin n) (Fin n) ℝ) :
    PStepTraceSchurFeasible P S_mat =
      (∀ α : S, (Matrix.traceSchurLMI (P α) (S_mat α)).PosSemidef) := rfl

@[grind =]
theorem pStepTraceSchurFeasible_iff {P S_mat : S → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ α, (S_mat α).PosDef) :
    PStepTraceSchurFeasible P S_mat ↔ ∀ α : S, (P α - (S_mat α)⁻¹).PosSemidef :=
  forall_congr' fun α ↦ Matrix.posSemidef_traceSchurLMI_iff (hS α)

/-- Trace sum lower bound `∑ α, (S_α⁻¹).trace ≤ ∑ α, (P_α).trace` from
`PStepTraceSchurFeasible`. -/
theorem sum_trace_inv_le_of_pStepTraceSchurFeasible [Fintype S]
    {P S_mat : S → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ α, (S_mat α).PosDef)
    (h : PStepTraceSchurFeasible P S_mat) :
    ∑ α : S, (S_mat α)⁻¹.trace ≤ ∑ α : S, (P α).trace :=
  Matrix.sum_trace_inv_le_sum_trace_of_posSemidef_traceSchurLMI hS h

/-- Feasibility of the $K$-step matrix inequality (`\label{eq:K_step}`): `0 ≤ γ` and
`γ P_α - Q - K_Aᵀ R K_A - (A_i + B_i K_A)ᵀ (γ P_β) (A_i + B_i K_A) ⪰ 0` for every
`A ∈ nodes` and every edge `(α, β, i)` with `α ∈ A`. -/
@[expose] def KStepBmiFeasible (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
    α ∈ a.1 → (G i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) Q R (γ • P α) (γ • P β) (K a)).PosSemidef

theorem kStepBmiFeasible_def (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepBmiFeasible A B Q R G nodes P γ K =
      (0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (γ • P α) (γ • P β) (K a)).PosSemidef) :=
  rfl

@[grind =]
theorem kStepBmiFeasible_iff (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepBmiFeasible A B Q R G nodes P γ K ↔
      0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (γ • P α) (γ • P β) (K a)).PosSemidef :=
  Iff.rfl

/-- At `γ = 1`, `KStepBmiFeasible` coincides with `PathCompleteLqrBmiFeasible`. -/
theorem kStepBmiFeasible_one_iff (P : S → Matrix (Fin n) (Fin n) ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepBmiFeasible A B Q R G nodes P 1 K ↔
      PathCompleteLqrBmiFeasible A B Q R G nodes P K := by
  simp only [kStepBmiFeasible_iff, pathCompleteLqrBmiFeasible_iff, one_smul, zero_le_one, true_and]

/-- For `0 ≤ γ`, `KStepBmiFeasible` at `(P, γ, K)` is equivalent to `PathCompleteLqrBmiFeasible`
at the rescaled certificates `(fun α ↦ γ • P α, K)`. -/
theorem kStepBmiFeasible_iff_pathCompleteLqrBmiFeasible_smul
    (P : S → Matrix (Fin n) (Fin n) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepBmiFeasible A B Q R G nodes P γ K ↔
      PathCompleteLqrBmiFeasible A B Q R G nodes (fun α ↦ γ • P α) K := by
  simp only [kStepBmiFeasible_iff, pathCompleteLqrBmiFeasible_iff, hγ, true_and]

/-- Feasibility of the Appendix B $3 \times 3$ Schur-complement LMI (`\label{sec:SDP_formu}`):
`0 < γ` and `Matrix.kStepSchurLMI (A i) (B i) Q R (P α) (P β) γ (K a) ⪰ 0` for every
`A ∈ nodes` and every edge `(α, β, i)` with `α ∈ A`. -/
@[expose] def KStepSchurLmiFeasible (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 < γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
    α ∈ a.1 → (G i).Adj α β →
      (Matrix.kStepSchurLMI (A i) (B i) Q R (P α) (P β) γ (K a)).PosSemidef

theorem kStepSchurLmiFeasible_def (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepSchurLmiFeasible A B Q R G nodes P γ K =
      (0 < γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.kStepSchurLMI (A i) (B i) Q R (P α) (P β) γ (K a)).PosSemidef) := rfl

@[grind =]
theorem kStepSchurLmiFeasible_iff (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ) :
    KStepSchurLmiFeasible A B Q R G nodes P γ K ↔
      0 < γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.kStepSchurLMI (A i) (B i) Q R (P α) (P β) γ (K a)).PosSemidef :=
  Iff.rfl

end Defs

/-- **Strict positivity `0 < γ` in the $K$-step (`\label{sec:SDP_formu}`)**: whenever `n` is
nonzero, `Q.PosDef`, `R.PosSemidef`, and `(nodes, G)` contains at least one covered edge, any
feasible scaling `γ ≥ 0` in `KStepBmiFeasible` satisfies `0 < γ`. -/
theorem kStepBmiFeasible_gamma_pos {M n m : ℕ} [NeZero n] {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hedge : ∃ (a : ↥nodes) (α β : S) (i : Fin M), α ∈ a.1 ∧ (G i).Adj α β)
    (hk : KStepBmiFeasible A B Q R G nodes P γ K) :
    0 < γ := by
  obtain ⟨a, α, β, i, hα, hαβ⟩ := hedge
  exact Matrix.kStep_gamma_pos hQ hR hk.1 (hk.2 a α β i hα hαβ)

/-- **Upward `γ`-monotonicity of `KStepBmiFeasible`**: if `0 < γ₁ ≤ γ₂`, `Q.PosSemidef`, and
`R.PosSemidef`, feasibility at `γ₁` implies feasibility at `γ₂`. -/
theorem kStepBmiFeasible_mono {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {γ₁ γ₂ : ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hk : KStepBmiFeasible A B Q R G nodes P γ₁ K) :
    KStepBmiFeasible A B Q R G nodes P γ₂ K :=
  ⟨le_trans hγ₁.le hγ, fun a α β i hα hαβ ↦
    Matrix.posSemidef_lqrBellmanResidual_smul_mono hγ₁ hγ hQ hR (hk.2 a α β i hα hαβ)⟩

/-- **Appendix B (`\label{sec:SDP_formu}`) Schur-complement equivalence**: for `0 < γ`,
`R.PosDef`, and `∀ β, (P β).PosDef`, the $3 \times 3$ LMI `KStepSchurLmiFeasible` is
equivalent to the $K$-step matrix inequality `KStepBmiFeasible`. -/
theorem kStepSchurLmiFeasible_iff_kStepBmiFeasible {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hγ : 0 < γ) (hR : R.PosDef) (hP : ∀ β, (P β).PosDef) :
    KStepSchurLmiFeasible A B Q R G nodes P γ K ↔
      KStepBmiFeasible A B Q R G nodes P γ K := by
  simp only [kStepSchurLmiFeasible_iff, kStepBmiFeasible_iff, hγ, hγ.le, true_and]
  refine ⟨fun h a α β i hα hαβ ↦ ?_, fun h a α β i hα hαβ ↦ ?_⟩
  · exact (Matrix.posSemidef_kStepSchurLMI_iff hγ hR (hP β)).mp (h a α β i hα hαβ)
  · exact (Matrix.posSemidef_kStepSchurLMI_iff hγ hR (hP β)).mpr (h a α β i hα hαβ)

/-- Equivalence between `KStepSchurLmiFeasible` at `γ = 1` and `PathCompleteLqrBmiFeasible`. -/
theorem kStepSchurLmiFeasible_one_iff {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hR : R.PosDef) (hP : ∀ β, (P β).PosDef) :
    KStepSchurLmiFeasible A B Q R G nodes P 1 K ↔
      PathCompleteLqrBmiFeasible A B Q R G nodes P K := by
  rw [kStepSchurLmiFeasible_iff_kStepBmiFeasible zero_lt_one hR hP, kStepBmiFeasible_one_iff]

/-- **Upward `γ`-monotonicity of `KStepSchurLmiFeasible`** justifying bisection on `γ`. -/
theorem kStepSchurLmiFeasible_mono {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {γ₁ γ₂ : ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hγ : γ₁ ≤ γ₂) (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : ∀ β, (P β).PosDef)
    (hk : KStepSchurLmiFeasible A B Q R G nodes P γ₁ K) :
    KStepSchurLmiFeasible A B Q R G nodes P γ₂ K :=
  ⟨lt_of_lt_of_le hk.1 hγ, fun a α β i hα hαβ ↦
    Matrix.posSemidef_kStepSchurLMI_mono hk.1 hγ hQ hR (hP β) (hk.2 a α β i hα hαβ)⟩

end PStepAndKStep

/-! ### Section 4: Algorithm 1 (`\label{alg:alternating_optimization}`) -/

section AlternatingOptimization

variable {M n m : ℕ} {S : Type*} [Fintype S]
  {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
  {G : Fin M → Digraph S} {nodes : Finset (Finset S)}

/-- One full iteration of Algorithm 1 (`\label{alg:alternating_optimization}`): starting from
`(P_curr, K_curr)`,
1. the **$P$-step** computes `P_mid` feasible for `K_curr` with
   `∑ α, (P_mid α).trace ≤ ∑ α, (P_curr α).trace`;
2. the **$K$-step** computes `(γ_next, K_next)` feasible for `KStepBmiFeasible` at `P_mid`
   with `γ_next ≤ 1`, and rescales `P_next α = γ_next • P_mid α`. -/
structure AlternatingOptStep
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (G : Fin M → Digraph S) (nodes : Finset (Finset S))
    (P_curr : S → Matrix (Fin n) (Fin n) ℝ) (K_curr : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (P_mid : S → Matrix (Fin n) (Fin n) ℝ) (γ_next : ℝ)
    (K_next : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (P_next : S → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Feasibility of `P_mid` in the $P$-step (`\label{eq:P_step}`). -/
  pStep_feasible : PStepFeasible A B Q R G nodes K_curr P_mid
  /-- Trace nonincrease of `P_mid` relative to `P_curr` in the $P$-step. -/
  pStep_trace_le : ∑ α : S, (P_mid α).trace ≤ ∑ α : S, (P_curr α).trace
  /-- Feasibility of `(γ_next, K_next)` in the $K$-step (`\label{eq:K_step}`). -/
  kStep_feasible : KStepBmiFeasible A B Q R G nodes P_mid γ_next K_next
  /-- `γ_next ≤ 1` (since `γ = 1, K = K_curr` is feasible at `P_mid`). -/
  kStep_gamma_le_one : γ_next ≤ 1
  /-- Rescaled Lyapunov matrices `P_next α = γ_next • P_mid α`. -/
  pNext_eq : P_next = fun α ↦ γ_next • P_mid α

/-- Any feasible pair `(P_curr, K_curr)` admits a stationary `AlternatingOptStep` with
`P_mid = P_curr`, `γ_next = 1`, `K_next = K_curr`, and `P_next = P_curr`. -/
theorem alternatingOptStep_self
    {P_curr : S → Matrix (Fin n) (Fin n) ℝ} {K_curr : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (h : PathCompleteLqrBmiFeasible A B Q R G nodes P_curr K_curr) :
    AlternatingOptStep A B Q R G nodes P_curr K_curr P_curr 1 K_curr P_curr where
  pStep_feasible := h
  pStep_trace_le := le_rfl
  kStep_feasible := (kStepBmiFeasible_one_iff A B Q R G nodes P_curr K_curr).mpr h
  kStep_gamma_le_one := le_rfl
  pNext_eq := by funext α; rw [one_smul]

/-- Complete execution sequence of Algorithm 1 (`\label{alg:alternating_optimization}`)
initialized at a feasible solution `(P 0, K 0)` to `\eqref{eq:BMI}` and iterating
`AlternatingOptStep` at every `k : ℕ`. -/
structure AlternatingOptSeq
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (G : Fin M → Digraph S) (nodes : Finset (Finset S)) where
  /-- Rescaled quadratic certificates `{P_α^{(k)}}_{α ∈ S}` after `k` iterations. -/
  P : ℕ → S → Matrix (Fin n) (Fin n) ℝ
  /-- Intermediate $P$-step certificates prior to `γ_{k+1}`-rescaling. -/
  P_mid : ℕ → S → Matrix (Fin n) (Fin n) ℝ
  /-- Piecewise-linear feedback gains `{K_A^{(k)}}_{A ∈ nodes}` after `k` iterations. -/
  K : ℕ → ↥nodes → Matrix (Fin m) (Fin n) ℝ
  /-- $K$-step scaling sequence `γ` (`γ (k + 1)` is used at iteration `k`). -/
  γ : ℕ → ℝ
  /-- Initial feasibility at `k = 0` (line 2 of Algorithm 1). -/
  init_feasible : PathCompleteLqrBmiFeasible A B Q R G nodes (P 0) (K 0)
  /-- Alternating $P$-step and $K$-step transition from iterate `k` to `k + 1`. -/
  step : ∀ k : ℕ, AlternatingOptStep A B Q R G nodes
    (P k) (K k) (P_mid k) (γ (k + 1)) (K (k + 1)) (P (k + 1))

/-- **Invariance of BMI feasibility**: every iterate `(seq.P k, seq.K k)` of Algorithm 1 is
feasible for `PathCompleteLqrBmiFeasible`. -/
theorem alternatingOptSeq_bmi_feasible
    (seq : AlternatingOptSeq A B Q R G nodes) (k : ℕ) :
    PathCompleteLqrBmiFeasible A B Q R G nodes (seq.P k) (seq.K k) := by
  cases k with
  | zero => exact seq.init_feasible
  | succ k =>
    have hs := seq.step k
    rw [hs.pNext_eq]
    exact (kStepBmiFeasible_iff_pathCompleteLqrBmiFeasible_smul A B Q R G nodes
      (seq.P_mid k) hs.kStep_feasible.1 (seq.K (k + 1))).mp hs.kStep_feasible

/-- **Invariance of positive semidefiniteness**: if `seq.P 0 α` and every `P`-step output
`seq.P_mid k α` are positive semidefinite, then `seq.P k α` is positive semidefinite for all
`k : ℕ` and `α : S`. -/
theorem alternatingOptSeq_posSemidef
    (seq : AlternatingOptSeq A B Q R G nodes)
    (hP0 : ∀ α : S, (seq.P 0 α).PosSemidef)
    (hPmid : ∀ (k : ℕ) (α : S), (seq.P_mid k α).PosSemidef)
    (k : ℕ) (α : S) :
    (seq.P k α).PosSemidef := by
  cases k with
  | zero => exact hP0 α
  | succ k =>
    have hs := seq.step k
    rw [hs.pNext_eq]
    exact (hPmid k α).smul hs.kStep_feasible.1

/-- **One-step trace nonincrease**: `∑ α, (seq.P (k + 1) α).trace ≤ ∑ α, (seq.P k α).trace`. -/
theorem alternatingOptSeq_trace_succ_le
    (seq : AlternatingOptSeq A B Q R G nodes) (k : ℕ)
    (hPmid : ∀ α : S, (seq.P_mid k α).PosSemidef) :
    ∑ α : S, (seq.P (k + 1) α).trace ≤ ∑ α : S, (seq.P k α).trace := by
  have hs := seq.step k
  rw [hs.pNext_eq]
  exact le_trans (Matrix.sum_trace_smul_le_of_le_one hs.kStep_gamma_le_one hPmid) hs.pStep_trace_le

/-- **Monotone nonincrease of the trace objective** across all iterations of Algorithm 1. -/
theorem alternatingOptSeq_trace_antitone
    (seq : AlternatingOptSeq A B Q R G nodes)
    (hPmid : ∀ (k : ℕ) (α : S), (seq.P_mid k α).PosSemidef) :
    Antitone (fun k : ℕ ↦ ∑ α : S, (seq.P k α).trace) :=
  antitone_nat_of_succ_le fun k ↦ alternatingOptSeq_trace_succ_le seq k (hPmid k)

/-- **Strict one-step trace decrease** whenever `seq.γ (k + 1) < 1`, `S` and `Fin n` are
nonempty, and every `seq.P_mid k α` is positive definite. -/
theorem alternatingOptSeq_trace_succ_lt [NeZero n] [Nonempty S]
    (seq : AlternatingOptSeq A B Q R G nodes) {k : ℕ}
    (hγ_lt : seq.γ (k + 1) < 1) (hPmid_pos : ∀ α : S, (seq.P_mid k α).PosDef) :
    ∑ α : S, (seq.P (k + 1) α).trace < ∑ α : S, (seq.P k α).trace := by
  have hs := seq.step k
  rw [hs.pNext_eq]
  exact lt_of_lt_of_le (Matrix.sum_trace_smul_lt_of_lt_one hγ_lt hPmid_pos) hs.pStep_trace_le

/-- **Per-iterate certified upper bound**: at every iteration `k` of Algorithm 1, the induced
piecewise-linear policy `φ_k` and quadratic value function
`V_k(x) = Matrix.quadMinMax ... (seq.P k) x` certify `J⋆(x) ≤ J^{φ_k}(x) ≤ V_k(x)` everywhere. -/
theorem alternatingOptSeq_certified_upperBound [NeZero M]
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    (seq : AlternatingOptSeq A B Q R G nodes)
    (hP0 : ∀ α : S, (seq.P 0 α).PosSemidef)
    (hPmid : ∀ (k : ℕ) (α : S), (seq.P_mid k α).PosSemidef)
    (k : ℕ) (x : Fin n → ℝ) :
    let Astar := Dynamics.quadMinMaxMinimizer nodes hH.1 hH.2.1 (seq.P k)
    Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x ≤
        Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy (seq.K k) Astar) x ∧
      Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy (seq.K k) Astar) x ≤
        ENNReal.ofReal (Matrix.quadMinMax nodes hH.1 id hH.2.1 (seq.P k) x) ∧
      (Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x).toReal ≤
        (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy (seq.K k) Astar) x).toReal ∧
      (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlPathCompletePolicy (seq.K k) Astar) x).toReal ≤
        Matrix.quadMinMax nodes hH.1 id hH.2.1 (seq.P k) x :=
  lqrUpperBound_general_minimizer A B hQ hR hH
    (alternatingOptSeq_posSemidef seq hP0 hPmid k)
    (seq.K k) (alternatingOptSeq_bmi_feasible seq k) x

end AlternatingOptimization

/-! ### Section 5: Appendix A — Stabilizing Policy and Rescaling Initialization -/

section AppendixAStabilization

section Defs
variable {M n m : ℕ} {S : Type*}
  (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
  (G : Fin M → Digraph S) (nodes : Finset (Finset S))
  (P : S → Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)

/-- Feasibility of the stabilization inequality (`\label{eq:stabilization_LMIs}`): `0 ≤ γ` and
`γ P_α - (A_i + B_i K_A)ᵀ P_β (A_i + B_i K_A) ⪰ 0` for every `A ∈ nodes` and every edge
`(α, β, i)` with `α ∈ A`. -/
@[expose] def StabilizingLqrFeasible : Prop :=
  0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
    α ∈ a.1 → (G i).Adj α β →
      (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef

theorem stabilizingLqrFeasible_def :
    StabilizingLqrFeasible A B G nodes P γ K =
      (0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef) := rfl

@[grind =]
theorem stabilizingLqrFeasible_iff :
    StabilizingLqrFeasible A B G nodes P γ K ↔
      0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (γ • P α - (A i + B i * K a)ᵀ * P β * (A i + B i * K a)).PosSemidef :=
  Iff.rfl

/-- Feasibility of the $2 \times 2$ Schur-complement LMI `Matrix.stabilizationSchurLMI` for
controller synthesis at fixed `{P_α}_{α ∈ S}` (`\label{app:stabilizing_policy}`). -/
@[expose] def StabilizationSchurLmiFeasible : Prop :=
  0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
    α ∈ a.1 → (G i).Adj α β →
      (Matrix.stabilizationSchurLMI (A i) (B i) (P α) (P β) γ (K a)).PosSemidef

theorem stabilizationSchurLmiFeasible_def :
    StabilizationSchurLmiFeasible A B G nodes P γ K =
      (0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.stabilizationSchurLMI (A i) (B i) (P α) (P β) γ (K a)).PosSemidef) := rfl

@[grind =]
theorem stabilizationSchurLmiFeasible_iff :
    StabilizationSchurLmiFeasible A B G nodes P γ K ↔
      0 ≤ γ ∧ ∀ (a : ↥nodes) (α β : S) (i : Fin M),
        α ∈ a.1 → (G i).Adj α β →
          (Matrix.stabilizationSchurLMI (A i) (B i) (P α) (P β) γ (K a)).PosSemidef :=
  Iff.rfl

end Defs

/-- **$2 \times 2$ Schur-complement equivalence (`\label{app:stabilizing_policy}`)**: when every
`P β` is positive definite, `StabilizationSchurLmiFeasible` is equivalent to
`StabilizingLqrFeasible`. -/
theorem stabilizationSchurLmiFeasible_iff_stabilizingLqrFeasible {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {K : ↥nodes → Matrix (Fin m) (Fin n) ℝ}
    (hP : ∀ β, (P β).PosDef) :
    StabilizationSchurLmiFeasible A B G nodes P γ K ↔
      StabilizingLqrFeasible A B G nodes P γ K := by
  refine and_congr_right fun _ ↦ ⟨fun h a α β i hα hαβ ↦ ?_, fun h a α β i hα hαβ ↦ ?_⟩
  · exact (Matrix.posSemidef_stabilizationSchurLMI_iff (hP β)).mp (h a α β i hα hαβ)
  · exact (Matrix.posSemidef_stabilizationSchurLMI_iff (hP β)).mpr (h a α β i hα hαβ)

/-- **Global exponential stabilization (`\label{app:stabilizing_policy}`)**: when `γ < 1` and
every `P α` is positive definite, any solution `(P, γ, K)` to `StabilizingLqrFeasible` drives
every closed-loop trajectory `x_k` to `0` as `k → ∞` under arbitrary switching. -/
theorem tendsto_zero_of_stabilizingLqrFeasible {M n m : ℕ}
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {S : Type*} {G : Fin M → Digraph S} {nodes : Finset (Finset S)}
    {H : Fin M → Digraph ↥nodes} (hH : Digraph.IsReachabilityGraph G nodes H)
    {P : S → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosDef)
    {γ : ℝ} (hγ1 : γ < 1) (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (hStab : StabilizingLqrFeasible A B G nodes P γ K)
    (x₀ : Fin n → ℝ) (σ : ℕ → Fin M) :
    Filter.Tendsto
      (Dynamics.closedLoopTrajectory (switchedLinearDyn A B)
        (pwlPathCompletePolicy K (Dynamics.quadMinMaxMinimizer nodes hH.1 hH.2.1 P)) x₀ σ)
      Filter.atTop (nhds 0) :=
  Dynamics.tendsto_zero_closedLoopTrajectory_of_stabilization hH A B hStab.1 hγ1 hP K
    (Dynamics.quadMinMaxMinimizer nodes hH.1 hH.2.1 P)
    (Dynamics.quadMinMaxMinimizer_spec nodes hH.1 hH.2.1 P) hStab.2 x₀ σ

/-- **Rescaling initialization for Algorithm 1 (`\label{app:stabilizing_policy}`, line 2)**:
from any stabilizing solution `(P, γ, K)` with `γ < 1` and `∀ α, (P α).PosDef` on a finite
node set `S`, there exists `c > 0` such that `(fun α ↦ c • P α, K)` is feasible for
`PathCompleteLqrBmiFeasible` (`\eqref{eq:BMI}`). -/
theorem exists_pos_smul_pathCompleteLqrBmiFeasible_of_stabilizing {M n m : ℕ} {S : Type*}
    [Finite S] (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (G : Fin M → Digraph S) (nodes : Finset (Finset S))
    {P : S → Matrix (Fin n) (Fin n) ℝ} (hP : ∀ α, (P α).PosDef)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) {γ : ℝ} (hγ1 : γ < 1)
    (K : ↥nodes → Matrix (Fin m) (Fin n) ℝ)
    (hStab : StabilizingLqrFeasible A B G nodes P γ K) :
    ∃ c : ℝ, 0 < c ∧ PathCompleteLqrBmiFeasible A B Q R G nodes (fun α ↦ c • P α) K := by
  obtain ⟨c, hc_pos, hc_res⟩ :=
    Matrix.exists_pos_smul_lqrBellmanResidual_posSemidef
      (A_sys := A) (B_sys := B) (K := K) hP hQ hR hγ1
  exact ⟨c, hc_pos, fun a α β i hα hαβ ↦ hc_res a α β i (hStab.2 a α β i hα hαβ)⟩

end AppendixAStabilization

/-! ### Section 6: Section 5.2 — LMI Formulation in the Complete Case (`\label{sec:LMIs}`) -/

section CompleteCaseLmi

section Defs
variable {M n m : ℕ} {S : Type*}
  (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
  (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (G : Fin M → Digraph S)

/-- Edgewise matrix inequalities in the complete-graph case
(`\label{eq:matrix_inequality_controlled}`):
`P_α ⪰ Q + K_αᵀ R K_α + (A_i + B_i K_α)ᵀ P_β (A_i + B_i K_α)` for every edge `(α, β, i)`. -/
@[expose] def CompleteLqrBmiFeasible
    (P : S → Matrix (Fin n) (Fin n) ℝ) (K : S → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (α β : S) (i : Fin M),
    (G i).Adj α β → (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K α)).PosSemidef

theorem completeLqrBmiFeasible_def
    (P : S → Matrix (Fin n) (Fin n) ℝ) (K : S → Matrix (Fin m) (Fin n) ℝ) :
    CompleteLqrBmiFeasible A B Q R G P K =
      (∀ (α β : S) (i : Fin M),
        (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K α)).PosSemidef) := rfl

@[grind =]
theorem completeLqrBmiFeasible_iff
    (P : S → Matrix (Fin n) (Fin n) ℝ) (K : S → Matrix (Fin m) (Fin n) ℝ) :
    CompleteLqrBmiFeasible A B Q R G P K ↔
      ∀ (α β : S) (i : Fin M),
        (G i).Adj α β →
          (Matrix.lqrBellmanResidual (A i) (B i) Q R (P α) (P β) (K α)).PosSemidef :=
  Iff.rfl

/-- Feasibility of the complete-graph $4 \times 4$ LMI (`\label{eq:lmi_controlled}`):
`Matrix.completeLqrLMI (A i) (B i) Q R (S_mat α) (S_mat β) (Y α) ⪰ 0` for every edge
`(α, β, i)` of `G`. -/
@[expose] def CompleteLqrLmiFeasible
    (S_mat : S → Matrix (Fin n) (Fin n) ℝ) (Y : S → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (α β : S) (i : Fin M),
    (G i).Adj α β →
      (Matrix.completeLqrLMI (A i) (B i) Q R (S_mat α) (S_mat β) (Y α)).PosSemidef

theorem completeLqrLmiFeasible_def
    (S_mat : S → Matrix (Fin n) (Fin n) ℝ) (Y : S → Matrix (Fin m) (Fin n) ℝ) :
    CompleteLqrLmiFeasible A B Q R G S_mat Y =
      (∀ (α β : S) (i : Fin M),
        (G i).Adj α β →
          (Matrix.completeLqrLMI (A i) (B i) Q R (S_mat α) (S_mat β) (Y α)).PosSemidef) := rfl

@[grind =]
theorem completeLqrLmiFeasible_iff
    (S_mat : S → Matrix (Fin n) (Fin n) ℝ) (Y : S → Matrix (Fin m) (Fin n) ℝ) :
    CompleteLqrLmiFeasible A B Q R G S_mat Y ↔
      ∀ (α β : S) (i : Fin M),
        (G i).Adj α β →
          (Matrix.completeLqrLMI (A i) (B i) Q R (S_mat α) (S_mat β) (Y α)).PosSemidef :=
  Iff.rfl

end Defs

/-- **Complete-graph $4 \times 4$ LMI equivalence (dual variables `S_α, Y_α`)**: when `Q`, `R`,
and every `S_α` are positive definite, `CompleteLqrLmiFeasible A B Q R G S_mat Y` holds if and
only if `CompleteLqrBmiFeasible` holds for `P_α = S_α⁻¹` and `K_α = Y_α S_α⁻¹`. -/
theorem completeLqrLmiFeasible_iff_dual {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S}
    {S_mat : S → Matrix (Fin n) (Fin n) ℝ} {Y : S → Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS : ∀ α, (S_mat α).PosDef) :
    CompleteLqrLmiFeasible A B Q R G S_mat Y ↔
      CompleteLqrBmiFeasible A B Q R G
        (fun α ↦ (S_mat α)⁻¹) (fun α ↦ Y α * (S_mat α)⁻¹) := by
  simp only [completeLqrLmiFeasible_iff, completeLqrBmiFeasible_iff]
  refine ⟨fun h α β i hαβ ↦ ?_, fun h α β i hαβ ↦ ?_⟩
  · exact (Matrix.posSemidef_completeLqrLMI_iff hQ hR (hS α) (hS β)).mp (h α β i hαβ)
  · exact (Matrix.posSemidef_completeLqrLMI_iff hQ hR (hS α) (hS β)).mpr (h α β i hαβ)

/-- **Complete-graph $4 \times 4$ LMI equivalence (primal variables `P_α, K_α`)**: when `Q`, `R`,
and every `P_α` are positive definite, `CompleteLqrLmiFeasible` at `S_α = P_α⁻¹` and
`Y_α = K_α P_α⁻¹` is equivalent to `CompleteLqrBmiFeasible A B Q R G P K`. -/
theorem completeLqrLmiFeasible_iff_primal {M n m : ℕ} {S : Type*}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {B : Fin M → Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    {G : Fin M → Digraph S}
    {P : S → Matrix (Fin n) (Fin n) ℝ} {K : S → Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP : ∀ α, (P α).PosDef) :
    CompleteLqrLmiFeasible A B Q R G
        (fun α ↦ (P α)⁻¹) (fun α ↦ K α * (P α)⁻¹) ↔
      CompleteLqrBmiFeasible A B Q R G P K := by
  simp only [completeLqrLmiFeasible_iff, completeLqrBmiFeasible_iff]
  refine ⟨fun h α β i hαβ ↦ ?_, fun h α β i hαβ ↦ ?_⟩
  · exact (Matrix.posSemidef_completeLqrLMI_iff_primal hQ hR (hP α) (hP β)).mp (h α β i hαβ)
  · exact (Matrix.posSemidef_completeLqrLMI_iff_primal hQ hR (hP α) (hP β)).mpr (h α β i hαβ)

/-- Inverse recovery `((P α)⁻¹)⁻¹ = P α` when `(P α).PosDef` (`main.tex`, line 933). -/
theorem completeLqr_recover_P {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (P⁻¹)⁻¹ = P := by
  let _ := hP.isUnit.invertible
  exact Matrix.inv_inv_of_invertible P

/-- Gain recovery `(K α * (P α)⁻¹) * ((P α)⁻¹)⁻¹ = K α` when `(P α).PosDef` (`main.tex`,
line 934). -/
theorem completeLqr_recover_K {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (K : Matrix (Fin m) (Fin n) ℝ) (hP : P.PosDef) :
    (K * P⁻¹) * (P⁻¹)⁻¹ = K := by
  rw [completeLqr_recover_P hP, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit), Matrix.mul_one]

/-- **Single-SDP certified upper bound in the complete-graph case (`\label{sec:LMIs}`)**:
given a complete labeled digraph `G` and any feasible `(S_mat, Y)` to `CompleteLqrLmiFeasible`
with `Q.PosDef`, `R.PosDef`, and `∀ α, (S_mat α).PosDef`, the recovered matrices
`P_α = S_α⁻¹` and `K_α = Y_α S_α⁻¹` define the piecewise-linear policy `φ(x) = K_{κ(x)} x` and
certified upper bound `V(x) = min_{α ∈ S} xᵀ S_α⁻¹ x ≥ J^φ(x) ≥ J⋆(x)`. -/
theorem completeLqr_lmi_upperBound {M n m : ℕ} [NeZero M]
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Fin M → Matrix (Fin n) (Fin m) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef)
    {S : Type*} [Fintype S] [Nonempty S] {G : Fin M → Digraph S}
    (hG : Digraph.IsComplete G)
    {S_mat : S → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ α, (S_mat α).PosDef)
    (Y : S → Matrix (Fin m) (Fin n) ℝ)
    (hlmi : CompleteLqrLmiFeasible A B Q R G S_mat Y)
    (κ : (Fin n → ℝ) → S)
    (hκ : ∀ y : Fin n → ℝ,
      quadraticForm ((S_mat (κ y))⁻¹) y =
        completeValue (fun α ↦ quadraticForm ((S_mat α)⁻¹)) y)
    (x : Fin n → ℝ) :
    let P : S → Matrix (Fin n) (Fin n) ℝ := fun α ↦ (S_mat α)⁻¹
    let K : S → Matrix (Fin m) (Fin n) ℝ := fun α ↦ Y α * (S_mat α)⁻¹
    Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x ≤
        Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlCompletePolicy K κ) x ∧
      Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlCompletePolicy K κ) x ≤
        ENNReal.ofReal (completeValue (fun α ↦ quadraticForm (P α)) x) ∧
      (Dynamics.optimalValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R)) x).toReal ≤
        (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlCompletePolicy K κ) x).toReal ∧
      (Dynamics.closedLoopValue (switchedLinearDyn A B) (realCostENN (quadraticCost Q R))
          (pwlCompletePolicy K κ) x).toReal ≤
        completeValue (fun α ↦ quadraticForm (P α)) x := by
  intro P K
  have hbmi : CompleteLqrBmiFeasible A B Q R G P K :=
    (completeLqrLmiFeasible_iff_dual hQ hR hS).mp hlmi
  have hineq : CompleteGraphBellmanIneq (switchedLinearDyn A B) (quadraticCost Q R) G
      (fun α ↦ quadraticForm (P α)) (fun α ↦ linearFeedback (K α)) := by
    rw [completeGraphBellmanIneq_def]
    intro y α β i hαβ
    have hpt := (Matrix.posSemidef_lqrBellmanResidual_iff_forall (hS α).inv.1.isSymm
      (hS β).inv.1.isSymm hQ.1.isSymm hR.1.isSymm).mp (hbmi α β i hαβ) y
    simpa [switchedLinearDyn_apply, linearFeedback_apply, quadraticCost_apply,
      quadraticForm_apply, add_assoc] using hpt
  have hthm := corollary_complete_case (switchedLinearDyn A B) (quadraticCost Q R)
    (quadraticCost_nonneg hQ.posSemidef hR.posSemidef) hG (nonnegStateFun n) Set.Subset.rfl
    (fun α ↦ quadraticForm (P α)) (fun α ↦ quadraticForm_mem_nonnegStateFun (hS α).inv.posSemidef)
    (fun α ↦ linearFeedback (K α)) hineq κ hκ x
  rw [← pwlCompletePolicy_eq_completeMinPolicy] at hthm
  exact hthm

end CompleteCaseLmi

/-! ### Section 7: Concrete Multi-Node (`S = Fin 2`, `M = 2`) Non-Vacuity Witness -/

section TwoNodeNonVacuityWitness

private lemma posDef_fin_two_of_entries {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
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

/-- **Concrete multi-node (`S = Fin 2`, `M = 2`) non-vacuity witness** on the 2-node complete
path-complete graph `fig1OverviewGraph`, with distinct mode matrices `A 0 ≠ A 1`, `B 0 ≠ B 1`,
distinct positive-definite certificates `P 0 = diag(4, 10)` and `P 1 = diag(10, 4)`, and distinct
feedback gains `K 0 = [-1/2, 0]` and `K 1 = [0, -1/2]`. Simultaneously verifies:
1. `CompleteLqrLmiFeasible` (`\label{eq:lmi_controlled}`),
2. `PathCompleteLqrBmiFeasible` (`\label{eq:BMI}`),
3. `KStepSchurLmiFeasible` at `γ = 1` (`\label{sec:SDP_formu}`), and
4. `StabilizationSchurLmiFeasible` at `γ = 1` (`\label{app:stabilizing_policy}`). -/
theorem switchedLqr_twoNode_complete_witness :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ Matrix.of fun r c ↦
      if r = c then (if r = i then 1 else 1 / 4) else 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun i ↦ Matrix.of fun r _ ↦
      if r = i then 1 else 0
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun α ↦ Matrix.of fun r c ↦
      if r = c then (if r = α then 4 else 10) else 0
    let K : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun α ↦ Matrix.of fun _ c ↦
      if c = α then -1 / 2 else 0
    let nodes := Digraph.singletonNodes (Fin 2)
    let Ktilde : ↥nodes → Matrix (Fin 1) (Fin 2) ℝ := fun a ↦
      K (Digraph.mem_singletonNodes_iff.mp a.2).choose
    (∀ α, (P α).PosDef) ∧
      CompleteLqrLmiFeasible A B 1 1 fig1OverviewGraph
        (fun α ↦ (P α)⁻¹) (fun α ↦ K α * (P α)⁻¹) ∧
      PathCompleteLqrBmiFeasible A B 1 1 fig1OverviewGraph nodes P Ktilde ∧
      KStepSchurLmiFeasible A B 1 1 fig1OverviewGraph nodes P 1 Ktilde ∧
      StabilizationSchurLmiFeasible A B fig1OverviewGraph nodes P 1 Ktilde := by
  intro A B P K nodes Ktilde
  have hP_pos : ∀ α : Fin 2, (P α).PosDef := by
    intro α
    have hSymm : (P α).IsSymm := by
      ext r c; fin_cases α <;> fin_cases r <;> fin_cases c <;> simp [P]
    fin_cases α
    · exact posDef_fin_two_of_entries hSymm (by simp [P]) (by simp [P])
    · exact posDef_fin_two_of_entries hSymm (by simp [P]) (by simp [P])
  have hRes_edge : ∀ (α β i : Fin 2), (fig1OverviewGraph i).Adj α β →
      (Matrix.lqrBellmanResidual (A i) (B i) 1 1 (P α) (P β) (K α)).PosSemidef := by
    intro α β i hadj
    have hSymm : (Matrix.lqrBellmanResidual (A i) (B i) 1 1 (P α) (P β) (K α)).IsSymm :=
      Matrix.isSymm_lqrBellmanResidual (A i) (B i) (K α)
        (hP_pos α).1.isSymm (hP_pos β).1.isSymm Matrix.isSymm_one Matrix.isSymm_one
    rw [fig1OverviewGraph_adj, fig1OverviewEdgeFinset_def] at hadj
    fin_cases i <;> fin_cases α <;> fin_cases β <;> simp at hadj
    · refine (posDef_fin_two_of_entries hSymm ?_ ?_).posSemidef <;>
        · simp [A, B, P, K, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Function.swap]; norm_num
    · refine (posDef_fin_two_of_entries hSymm ?_ ?_).posSemidef <;>
        · simp [A, B, P, K, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Function.swap]; norm_num
    · refine (posDef_fin_two_of_entries hSymm ?_ ?_).posSemidef <;>
        · simp [A, B, P, K, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Function.swap]; norm_num
    · refine (posDef_fin_two_of_entries hSymm ?_ ?_).posSemidef <;>
        · simp [A, B, P, K, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Function.swap]; norm_num
  have hcomplete_bmi : CompleteLqrBmiFeasible A B 1 1 fig1OverviewGraph P K :=
    fun α β i hadj ↦ hRes_edge α β i hadj
  have hcomplete_lmi : CompleteLqrLmiFeasible A B 1 1 fig1OverviewGraph
      (fun α ↦ (P α)⁻¹) (fun α ↦ K α * (P α)⁻¹) :=
    (completeLqrLmiFeasible_iff_primal Matrix.PosDef.one Matrix.PosDef.one hP_pos).mpr hcomplete_bmi
  have hbmi : PathCompleteLqrBmiFeasible A B 1 1 fig1OverviewGraph nodes P Ktilde := by
    intro a α β i hα hadj
    have hch : (Digraph.mem_singletonNodes_iff.mp a.2).choose = α := by
      have heq := (Digraph.mem_singletonNodes_iff.mp a.2).choose_spec
      rw [← heq, Finset.mem_singleton] at hα
      exact hα.symm
    dsimp [Ktilde]
    rw [hch]
    exact hRes_edge α β i hadj
  have hkstep_lmi : KStepSchurLmiFeasible A B 1 1 fig1OverviewGraph nodes P 1 Ktilde :=
    (kStepSchurLmiFeasible_one_iff Matrix.PosDef.one hP_pos).mpr hbmi
  have hstab_bmi : StabilizingLqrFeasible A B fig1OverviewGraph nodes P 1 Ktilde := by
    refine ⟨zero_le_one, fun a α β i hα hadj ↦ ?_⟩
    have hres := hbmi a α β i hα hadj
    have hquad : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosDef.one.posSemidef
    have hctrl : ((Ktilde a)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Ktilde a).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.PosDef.one.posSemidef.conjTranspose_mul_mul_same (Ktilde a)
    have heq : (1 : ℝ) • P α - (A i + B i * Ktilde a)ᵀ * P β * (A i + B i * Ktilde a) =
        Matrix.lqrBellmanResidual (A i) (B i) 1 1 (P α) (P β) (Ktilde a) +
          ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (Ktilde a)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Ktilde a) := by
      rw [one_smul, Matrix.lqrBellmanResidual_def]
      abel
    rw [heq]
    exact hres.add (hquad.add hctrl)
  have hstab_lmi : StabilizationSchurLmiFeasible A B fig1OverviewGraph nodes P 1 Ktilde :=
    (stabilizationSchurLmiFeasible_iff_stabilizingLqrFeasible hP_pos).mpr hstab_bmi
  exact ⟨hP_pos, hcomplete_lmi, hbmi, hkstep_lmi, hstab_lmi⟩

end TwoNodeNonVacuityWitness

end Papers.arxiv_2607_15055
