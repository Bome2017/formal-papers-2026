module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Devran Kara, "Reinforcement Learning
   with Function Approximation for Non-Markov Processes", arXiv:2601.00151 (v1),
   https://arxiv.org/abs/2601.00151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Partially Observed Markov Decision Processes and Admissible Policies (Section 4.1)

Formalizes partially observed Markov decision processes (`POMDP`), finite-memory observation-action
windows `FinMemHistory`, window shifts `shiftHistory`, zero-memory equivalence
`finMemHistoryZeroEquiv`, admissible history-dependent policies `AdmissiblePolicy`, trajectory
laws `pomdpTrajLaw`, policy values `pomdpPolicyValue`, and optimal values `pomdpOptValue` from
Section 4.1 of `arXiv:2601.00151v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00151.POMDP`: POMDP data `(T, O, c, β)` on Borel spaces `X, Y, U`.
- `Papers.arxiv_2601_00151.FinMemHistory`, `Papers.arxiv_2601_00151.shiftHistory`:
  finite-memory window $H_t \in \mathds{Y}^{N+1} \times \mathds{U}^N$ and step update.
- `Papers.arxiv_2601_00151.AdmissiblePolicy`, `Papers.arxiv_2601_00151.pomdpTrajLaw`,
  `Papers.arxiv_2601_00151.pomdpPolicyValue`, `Papers.arxiv_2601_00151.pomdpOptValue`:
  admissible policies, Ionescu–Tulcea trajectory distribution, expected discounted cost, and
  optimal POMDP value.

## Source correspondence

- `linear_pomdp_arxiv.tex` (`arXiv:2601.00151v1`), Section 4.1
  (`\label{pomdp_section}`, `\label{eq_evol}`, `\label{criterion1}`, `\label{opt_val}`).

## Formalization notes

None in this module; see `Papers/arxiv_2601_00151/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_00151

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section Helpers

/-- Coordinatewise measurability of `Fin.snoc` into a product measurable space. -/
theorem measurable_fin_snoc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {f : α → Fin n → β} (hf : Measurable f) {g : α → β} (hg : Measurable g) :
    Measurable (fun a ↦ Fin.snoc (α := fun _ ↦ β) (f a) (g a)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; simp only [Fin.snoc]; split_ifs with h
  · exact (measurable_pi_apply (a := (⟨i.1, h⟩ : Fin n))).comp hf
  · exact hg

private lemma measurable_fin_tail {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {n : ℕ}
    {f : α → Fin (n + 1) → β} (hf : Measurable f) : Measurable (fun a ↦ Fin.tail (f a)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.succ).comp hf

end Helpers

/-! ### Section 4.1: POMDP Model and Admissible Policies -/

section POMDPDefs

/-- Partially observed Markov decision process on state `X`, observation `Y`, and action `U`. -/
@[ext]
structure POMDP (X Y U : Type*) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U] where
  /-- State transition Markov kernel $\mathcal{T}(dx' \mid x, u)$. -/
  T : Kernel (X × U) X
  isMarkovKernel_T : IsMarkovKernel T := by infer_instance
  /-- Observation channel Markov kernel $O(dy \mid x)$. -/
  O : Kernel X Y
  isMarkovKernel_O : IsMarkovKernel O := by infer_instance
  /-- Jointly measurable stage-wise cost $c(x, u)$. -/
  c : X → U → ℝ
  measurable_c : Measurable (Function.uncurry c)
  /-- Infinite-horizon discount factor $\beta \in [0, 1)$. -/
  β : ℝ
  hβ_nonneg : 0 ≤ β
  hβ_lt_one : β < 1

instance instIsMarkovKernel_pomdpT {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) : IsMarkovKernel P.T := P.isMarkovKernel_T

instance instIsMarkovKernel_pomdpO {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] (P : POMDP X Y U) : IsMarkovKernel P.O := P.isMarkovKernel_O

/-- Finite-memory window $H_t = (y_{t-N},\dots,y_t; u_{t-N},\dots,u_{t-1}) \in \mathds{Y}^{N+1}
\times \mathds{U}^N$. -/
abbrev FinMemHistory (Y U : Type*) (N : ℕ) : Type _ := (Fin (N + 1) → Y) × (Fin N → U)

/-- Window-shift update advancing `h` by current action `u` and next observation `y'`. -/
def shiftHistory {Y U : Type*} {N : ℕ} (h : FinMemHistory Y U N) (u : U) (y' : Y) :
    FinMemHistory Y U N :=
  (Fin.tail (Fin.snoc (α := fun _ ↦ Y) h.1 y'), Fin.tail (Fin.snoc (α := fun _ ↦ U) h.2 u))

theorem shiftHistory_def {Y U : Type*} {N : ℕ} (h : FinMemHistory Y U N) (u : U) (y' : Y) :
    shiftHistory h u y' = (Fin.tail (Fin.snoc (α := fun _ ↦ Y) h.1 y'),
      Fin.tail (Fin.snoc (α := fun _ ↦ U) h.2 u)) := by rfl

theorem measurable_shiftHistory {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U] {N : ℕ} :
    Measurable (fun p : FinMemHistory Y U N × U × Y ↦ shiftHistory p.1 p.2.1 p.2.2) :=
  (measurable_fin_tail (measurable_fin_snoc (by fun_prop) (by fun_prop))).prodMk
    (measurable_fin_tail (measurable_fin_snoc (by fun_prop) (by fun_prop)))

/-- Canonical measurable equivalence `FinMemHistory Y U 0 ≃ᵐ Y` for memory length `N = 0`. -/
def finMemHistoryZeroEquiv (Y U : Type*) [MeasurableSpace Y] [MeasurableSpace U] :
    FinMemHistory Y U 0 ≃ᵐ Y where
  toFun h := h.1 0
  invFun y := (fun _ ↦ y, Fin.elim0)
  left_inv h := Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ Fin.elim0 i)
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply 0).comp measurable_fst
  measurable_invFun := (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk
    (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i)

@[simp] theorem finMemHistoryZeroEquiv_apply {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (h : FinMemHistory Y U 0) : finMemHistoryZeroEquiv Y U h = h.1 0 := by rfl

@[simp] theorem finMemHistoryZeroEquiv_symm_apply {Y U : Type*} [MeasurableSpace Y]
    [MeasurableSpace U] (y : Y) :
    (finMemHistoryZeroEquiv Y U).symm y = (fun _ ↦ y, Fin.elim0) := by rfl

/-- Admissible history-dependent POMDP policy: `step t : Kernel (FinMemHistory Y U t) U`. -/
structure AdmissiblePolicy (Y U : Type*) [MeasurableSpace Y] [MeasurableSpace U] where
  /-- Decision kernel at time `t` given observation-action history `I_t`. -/
  step : (t : ℕ) → Kernel (FinMemHistory Y U t) U
  isMarkov : ∀ t : ℕ, IsMarkovKernel (step t) := by infer_instance

instance instIsMarkovKernel_admissiblePolicy {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (γ : AdmissiblePolicy Y U) (t : ℕ) : IsMarkovKernel (γ.step t) := γ.isMarkov t

/-- Embed a deterministic measurable admissible policy $\gamma_t : I_t \to U$. -/
noncomputable def AdmissiblePolicy.ofDet {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    (f : (t : ℕ) → FinMemHistory Y U t → U) (hf : ∀ t, Measurable (f t)) :
    AdmissiblePolicy Y U where
  step t := Kernel.deterministic (f t) (hf t)

section TrajLaw
variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- One-step POMDP trajectory kernel generating $(X_{n+1}, Y_{n+1}, U_{n+1})$ from history. -/
noncomputable def pomdpStepKernel (P : POMDP X Y U) (γ : AdmissiblePolicy Y U) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, X × Y × U) (X × Y × U) :=
  let nextXY := ((Kernel.id ×ₖ P.O) ∘ₖ P.T).comap (fun w : Π _ : Finset.Iic n, X × Y × U ↦
    ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1, (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2)) (by fun_prop)
  let histFn : (Π _ : Finset.Iic n, X × Y × U) × (X × Y) → FinMemHistory Y U (n + 1) :=
    fun q ↦ (Fin.snoc (α := fun _ ↦ Y) (fun i : Fin (n + 1) ↦
      (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1) q.2.2,
      fun i : Fin (n + 1) ↦ (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2)
  (nextXY ⊗ₖ ((γ.step (n + 1)).comap histFn ((measurable_fin_snoc
    (measurable_pi_iff.mpr fun _ ↦ by fun_prop) (by fun_prop)).prodMk
    (measurable_pi_iff.mpr fun _ ↦ by fun_prop)))).map fun q ↦ (q.1.1, (q.1.2, q.2))

theorem pomdpStepKernel_def (P : POMDP X Y U) (γ : AdmissiblePolicy Y U) (n : ℕ) :
    pomdpStepKernel P γ n =
      let nextXY := ((Kernel.id ×ₖ P.O) ∘ₖ P.T).comap
        (fun w : Π _ : Finset.Iic n, X × Y × U ↦
          ((w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1, (w ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2.2))
        (by fun_prop)
      let histFn : (Π _ : Finset.Iic n, X × Y × U) × (X × Y) → FinMemHistory Y U (n + 1) :=
        fun q ↦ (Fin.snoc (α := fun _ ↦ Y) (fun i : Fin (n + 1) ↦
          (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.1) q.2.2,
          fun i : Fin (n + 1) ↦ (q.1 ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).2.2)
      (nextXY ⊗ₖ ((γ.step (n + 1)).comap histFn ((measurable_fin_snoc
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop) (by fun_prop)).prodMk
        (measurable_pi_iff.mpr fun _ ↦ by fun_prop)))).map fun q ↦ (q.1.1, (q.1.2, q.2)) := by
  rfl

instance instIsMarkovKernel_pomdpStepKernel (P : POMDP X Y U)
    (γ : AdmissiblePolicy Y U) (n : ℕ) : IsMarkovKernel (pomdpStepKernel P γ n) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- POMDP trajectory probability law on `ℕ → X × Y × U` induced by `μ` and `γ`. -/
noncomputable def pomdpTrajLaw (P : POMDP X Y U) (μ : Measure X)
    (γ : AdmissiblePolicy Y U) : Measure (ℕ → X × Y × U) :=
  let initU := (γ.step 0).comap (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop)
  Kernel.trajMeasure (((μ ⊗ₘ P.O) ⊗ₘ initU).map fun q ↦ (q.1.1, (q.1.2, q.2)))
    (pomdpStepKernel P γ)

theorem pomdpTrajLaw_def (P : POMDP X Y U) (μ : Measure X) (γ : AdmissiblePolicy Y U) :
    pomdpTrajLaw P μ γ =
      let initU := (γ.step 0).comap
        (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop)
      Kernel.trajMeasure (((μ ⊗ₘ P.O) ⊗ₘ initU).map fun q ↦ (q.1.1, (q.1.2, q.2)))
        (pomdpStepKernel P γ) := by rfl

instance instIsProbabilityMeasure_pomdpTrajLaw (P : POMDP X Y U) (μ : Measure X)
    [IsProbabilityMeasure μ] (γ : AdmissiblePolicy Y U) :
    IsProbabilityMeasure (pomdpTrajLaw P μ γ) := by
  rw [pomdpTrajLaw]
  have : IsProbabilityMeasure ((((μ ⊗ₘ P.O) ⊗ₘ ((γ.step 0).comap
      (fun p : X × Y ↦ (fun _ : Fin 1 ↦ p.2, Fin.elim0)) (by fun_prop)))).map
      fun q ↦ (q.1.1, (q.1.2, q.2))) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  infer_instance

/-- Expected discounted POMDP cost $J_\beta(\mu, \gamma) := \sum_{t=0}^\infty \beta^t E[c]$. -/
noncomputable def pomdpPolicyValue (P : POMDP X Y U) (μ : Measure X)
    (γ : AdmissiblePolicy Y U) : ℝ :=
  ∑' t : ℕ, P.β ^ t * ∫ ω, P.c (ω t).1 (ω t).2.2 ∂(pomdpTrajLaw P μ γ)

theorem pomdpPolicyValue_def (P : POMDP X Y U) (μ : Measure X) (γ : AdmissiblePolicy Y U) :
    pomdpPolicyValue P μ γ =
      ∑' t : ℕ, P.β ^ t * ∫ ω, P.c (ω t).1 (ω t).2.2 ∂(pomdpTrajLaw P μ γ) := by rfl

/-- Optimal infinite-horizon discounted POMDP value $J_\beta^*(\mu) := \inf_{\gamma} J_\beta$. -/
noncomputable def pomdpOptValue (P : POMDP X Y U) (μ : Measure X) : ℝ :=
  ⨅ γ : AdmissiblePolicy Y U, pomdpPolicyValue P μ γ

theorem pomdpOptValue_def (P : POMDP X Y U) (μ : Measure X) :
    pomdpOptValue P μ = ⨅ γ : AdmissiblePolicy Y U, pomdpPolicyValue P μ γ := by rfl

end TrajLaw
end POMDPDefs

end Papers.arxiv_2601_00151
