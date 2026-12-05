module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import Papers.arxiv_2604_20514.LoopRescaling
public import Papers.arxiv_2604_20514.LoopPointProcess
public import Papers.arxiv_2604_20514.LoopMeasure
public import PaperLib.Combinatorics.SpectralGraph.EstradaIndex
public import PaperLib.Analysis.Convex.LogConvex

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Trace Representation and Log-Convexity of the Partition Function

Formalizes the matrix exponential trace representation of the random loop partition function
(`prop:trace-representation`) and the resulting logarithmic convexity and nonnegativity of the
second derivative of `log Z_G(θ, t, u)` (`prop:logconvex`).

## Main declarations

- `Papers.arxiv_2604_20514.SpinConfig`, `Papers.arxiv_2604_20514.spinCrossMatrix`,
  `Papers.arxiv_2604_20514.spinBarMatrix`, `Papers.arxiv_2604_20514.edgeInteractionMatrix`,
  `Papers.arxiv_2604_20514.loopCouplingMatrix`, `Papers.arxiv_2604_20514.loopHamiltonian`:
  spin-configuration space and Hermitian interaction operators.
- `Papers.arxiv_2604_20514.trace_representation`,
  `Papers.arxiv_2604_20514.exists_isHermitian_trace_representation`:
  `Z_G(θ, t, u) = tr(exp(-t H_{G,θ,u}))`.
- `Papers.arxiv_2604_20514.logConvexOn_partitionFun`,
  `Papers.arxiv_2604_20514.convexOn_log_partitionFun`,
  `Papers.arxiv_2604_20514.second_derivWithin_log_partitionFun_nonneg`,
  `Papers.arxiv_2604_20514.second_deriv_log_partitionFun_nonneg`,
  `Papers.arxiv_2604_20514.prop_logconvex`: log-convexity of `t ↦ Z_G(θ, t, u)`.

## Source correspondence

- `main.tex`: Appendix (`2821–2902`), `\label{prop:logconvex}`.
-/

open Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2604_20514

public section

/-! ### 1. Spin configurations and Hermitian interaction matrices -/

/-- Spin configurations `σ : V → Fin θ` assigning one of `θ` colors to each vertex. -/
abbrev SpinConfig (V : Type*) (θ : ℕ) : Type _ := V → Fin θ

/-- Cross interaction matrix `C_e` on `SpinConfig V θ`: `1` when `τ = σ ∘ edgeFlip e.1`
and `0` otherwise. -/
noncomputable def spinCrossMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  fun σ τ ↦ if τ = σ ∘ edgeFlip e.1 then 1 else 0

lemma spinCrossMatrix_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) :
    spinCrossMatrix θ e = fun σ τ ↦ if τ = σ ∘ edgeFlip e.1 then 1 else 0 := (rfl)

lemma spinCrossMatrix_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) (σ τ : SpinConfig V θ) :
    spinCrossMatrix θ e σ τ = if τ = σ ∘ edgeFlip e.1 then 1 else 0 := (rfl)

lemma isHermitian_spinCrossMatrix {V : Type*} [Fintype V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) :
    (spinCrossMatrix θ e).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, spinCrossMatrix_apply]
  congr 1
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; rw [h]; simp
  · ext v; rw [h]; simp

/-- Bar interaction matrix `B_e` on `SpinConfig V θ`: `1` when both `σ` and `τ` are constant on
the endpoints of `e` and agree on all vertices outside `e`. -/
noncomputable def spinBarMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  fun σ τ ↦
    if (∀ v ∈ e.1, σ (edgeFlip e.1 v) = σ v ∧ τ (edgeFlip e.1 v) = τ v) ∧
        (∀ v ∉ e.1, τ v = σ v)
    then 1 else 0

lemma spinBarMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) :
    spinBarMatrix θ e = fun σ τ ↦
      if (∀ v ∈ e.1, σ (edgeFlip e.1 v) = σ v ∧ τ (edgeFlip e.1 v) = τ v) ∧
          (∀ v ∉ e.1, τ v = σ v)
      then 1 else 0 := (rfl)

lemma spinBarMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) (σ τ : SpinConfig V θ) :
    spinBarMatrix θ e σ τ =
      if (∀ v ∈ e.1, σ (edgeFlip e.1 v) = σ v ∧ τ (edgeFlip e.1 v) = τ v) ∧
          (∀ v ∉ e.1, τ v = σ v)
      then 1 else 0 := (rfl)

lemma isHermitian_spinBarMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) :
    (spinBarMatrix θ e).IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, star_trivial, spinBarMatrix_apply]
  congr 1
  refine propext ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ (h1 v hv).symm, fun v hv ↦ (h2 v hv).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun v hv ↦ (h1 v hv).symm, fun v hv ↦ (h2 v hv).symm⟩⟩

/-- Weighted edge interaction matrix `u • C_e + (1 - u) • B_e`. -/
noncomputable def edgeInteractionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ : ℕ) (u : ℝ) (e : GraphEdge G) :
    Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  u • spinCrossMatrix θ e + (1 - u) • spinBarMatrix θ e

lemma edgeInteractionMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ : ℕ) (u : ℝ) (e : GraphEdge G) :
    edgeInteractionMatrix θ u e = u • spinCrossMatrix θ e + (1 - u) • spinBarMatrix θ e := (rfl)

lemma isHermitian_edgeInteractionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ : ℕ) (u : ℝ) (e : GraphEdge G) :
    (edgeInteractionMatrix θ u e).IsHermitian := by
  rw [edgeInteractionMatrix_def]
  exact ((isHermitian_spinCrossMatrix θ e).smul (IsSelfAdjoint.all u)).add
    ((isHermitian_spinBarMatrix θ e).smul (IsSelfAdjoint.all (1 - u)))

/-- Total loop coupling operator `∑ e : GraphEdge G, (u • C_e + (1 - u) • B_e)`. -/
noncomputable def loopCouplingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  ∑ e : GraphEdge G, edgeInteractionMatrix θ u e

lemma loopCouplingMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) :
    loopCouplingMatrix G θ u = ∑ e : GraphEdge G, edgeInteractionMatrix θ u e := (rfl)

lemma isHermitian_loopCouplingMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) :
    (loopCouplingMatrix G θ u).IsHermitian := by
  rw [loopCouplingMatrix_def]
  ext σ τ
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_trivial]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simpa [Matrix.conjTranspose_apply, star_trivial] using
    congr_fun₂ (isHermitian_edgeInteractionMatrix θ u e).eq σ τ

/-- Real symmetric loop Hamiltonian `H_{G,θ,u} = |E(G)| • I - ∑ e, (u • C_e + (1 - u) • B_e)`.
-/
noncomputable def loopHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  (Fintype.card (GraphEdge G) : ℝ) • 1 - loopCouplingMatrix G θ u

lemma loopHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) :
    loopHamiltonian G θ u = (Fintype.card (GraphEdge G) : ℝ) • 1 - loopCouplingMatrix G θ u :=
  (rfl)

/-- The loop Hamiltonian `loopHamiltonian G θ u` is Hermitian (real symmetric). -/
theorem isHermitian_loopHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) :
    (loopHamiltonian G θ u).IsHermitian := by
  rw [loopHamiltonian_def]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
    (isHermitian_loopCouplingMatrix G θ u)

/-! ### 2. Combinatorial trace formula for ordered mark configurations -/

private noncomputable def markMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ : ℕ) (e : GraphEdge G) (mk : LoopMark) :
    Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ :=
  match mk with
  | .cross => spinCrossMatrix θ e
  | .bar => spinBarMatrix θ e

private def seamCond {V : Type*} {G : SimpleGraph V} (θ : ℕ) (e : GraphEdge G)
    (mk : LoopMark) (σ τ : SpinConfig V θ) : Prop :=
  match mk with
  | .cross => τ = σ ∘ edgeFlip e.1
  | .bar =>
    (∀ v ∈ e.1, σ (edgeFlip e.1 v) = σ v ∧ τ (edgeFlip e.1 v) = τ v) ∧
      (∀ v ∉ e.1, τ v = σ v)

private lemma markMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (θ : ℕ) (e : GraphEdge G) (mk : LoopMark) (σ τ : SpinConfig V θ) :
    markMatrix θ e mk σ τ = by classical exact if seamCond θ e mk σ τ then 1 else 0 := by
  classical
  cases mk
  · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  · exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma list_prod_apply {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (M : Fin k → Matrix α α ℝ) (a b : α),
      (List.ofFn M).prod a b =
        ∑ σ : Fin (k + 1) → α,
          if σ 0 = a ∧ σ (Fin.last k) = b then
            ∏ j : Fin k, M j (σ j.castSucc) (σ j.succ)
          else 0
  | 0, M, a, b => by
    rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    let heqv : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
    rw [Fintype.sum_equiv heqv _ (fun c : α ↦ if c = a ∧ c = b then (1 : ℝ) else 0)
      fun σ ↦ by simp [heqv]]
    by_cases hab : a = b
    · subst hab; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca]
      · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), Finset.sum_eq_zero]
      exact fun c _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) hab
  | k + 1, M, a, b => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [list_prod_apply k (fun i : Fin k ↦ M i.succ), Finset.mul_sum]
    let heqv : α × (Fin (k + 1) → α) ≃ (Fin (k + 2) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun σ ↦ (σ 0, Fin.tail σ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun σ ↦ Fin.cons_self_tail σ }
    have hrhs :
        (∑ σ : Fin (k + 2) → α,
          if σ 0 = a ∧ σ (Fin.last (k + 1)) = b then
            ∏ j : Fin (k + 1), M j (σ j.castSucc) (σ j.succ) else 0) =
        ∑ p : α × (Fin (k + 1) → α),
          if p.1 = a ∧ p.2 (Fin.last k) = b then
            M 0 p.1 (p.2 0) * ∏ i : Fin k, M i.succ (p.2 i.castSucc) (p.2 i.succ) else 0 := by
      refine (Fintype.sum_equiv heqv _ _ fun p ↦ ?_).symm
      have h0 : (Fin.cons p.1 p.2 : Fin (k + 2) → α) 0 = p.1 := rfl
      have hlast : (Fin.cons p.1 p.2 : Fin (k + 2) → α) (Fin.last (k + 1)) =
          p.2 (Fin.last k) := by rw [← Fin.succ_last]; rfl
      have hprod :
          (∏ j : Fin (k + 1),
            M j ((Fin.cons p.1 p.2 : Fin (k + 2) → α) j.castSucc)
              ((Fin.cons p.1 p.2 : Fin (k + 2) → α) j.succ)) =
          M 0 p.1 (p.2 0) * ∏ i : Fin k, M i.succ (p.2 i.castSucc) (p.2 i.succ) := by
        rw [Fin.prod_univ_succ]; rfl
      have hcon : heqv p = Fin.cons p.1 p.2 := rfl
      rw [hcon, h0, hlast, hprod]
    rw [hrhs, Fintype.sum_prod_type, Finset.sum_comm]
    have hlhs :
        (∑ σ' : Fin (k + 1) → α, ∑ c : α,
          M 0 a c * if σ' 0 = c ∧ σ' (Fin.last k) = b then
            ∏ i : Fin k, M i.succ (σ' i.castSucc) (σ' i.succ) else 0) =
        ∑ σ' : Fin (k + 1) → α, if σ' (Fin.last k) = b then
          M 0 a (σ' 0) * ∏ i : Fin k, M i.succ (σ' i.castSucc) (σ' i.succ) else 0 := by
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      by_cases hlast : σ' (Fin.last k) = b
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlast h), Finset.sum_eq_single (σ' 0)]
        · simp [hlast]
        · intro c _ hc; simp [hc.symm]
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), Finset.sum_eq_zero]
        exact fun c _ ↦ by simp [hlast]
    rw [hlhs]; symm; rw [Finset.sum_eq_single a]
    · simp
    · exact fun x _ hxa ↦ Finset.sum_eq_zero fun _ _ ↦
        ite_eq_right_iff.mpr fun ⟨hx, _⟩ ↦ absurd hx hxa
    · simp

private lemma trace_list_prod {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (M : Fin k → Matrix α α ℝ) :
    ((List.ofFn M).prod).trace =
      ∑ σ : Fin (k + 1) → α,
        if σ (Fin.last k) = σ 0 then
          ∏ j : Fin k, M j (σ j.castSucc) (σ j.succ)
        else 0 := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, list_prod_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hloop : σ (Fin.last k) = σ 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hloop h), Finset.sum_eq_single (σ 0)]
    · simp [hloop]
    · intro a _ ha; simp [ha.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hloop), Finset.sum_eq_zero]
    intro a _
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h2.trans h1.symm) hloop

private lemma trace_list_prod_markMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ k : ℕ) (x : Fin k → MarkPoint G) :
    ((List.ofFn fun j : Fin k ↦ markMatrix θ (x j).1 (x j).2.2).prod).trace =
      by
        classical
        exact (Fintype.card {σ : Fin (k + 1) → SpinConfig V θ //
          σ (Fin.last k) = σ 0 ∧
          ∀ j : Fin k, seamCond θ (x j).1 (x j).2.2 (σ j.castSucc) (σ j.succ)} : ℝ) := by
  classical
  rw [trace_list_prod]
  let P : (Fin (k + 1) → SpinConfig V θ) → Prop := fun σ ↦
    σ (Fin.last k) = σ 0 ∧
      ∀ j : Fin k, seamCond θ (x j).1 (x j).2.2 (σ j.castSucc) (σ j.succ)
  have hterm : ∀ σ : Fin (k + 1) → SpinConfig V θ,
      (if σ (Fin.last k) = σ 0 then
        ∏ j : Fin k, markMatrix θ (x j).1 (x j).2.2 (σ j.castSucc) (σ j.succ)
      else 0) = if P σ then (1 : ℝ) else 0 := by
    intro σ
    by_cases h0 : σ (Fin.last k) = σ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      simp_rw [markMatrix_apply]
      by_cases hj : ∀ j : Fin k, seamCond θ (x j).1 (x j).2.2 (σ j.castSucc) (σ j.succ)
      · have hp : P σ := ⟨h0, hj⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
        exact Finset.prod_eq_one fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hj j) h
      · have hp : ¬ P σ := fun h ↦ hj h.2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
        push Not at hj
        obtain ⟨j₀, hj₀⟩ := hj
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hj₀
    · have hp : ¬ P σ := fun h ↦ h0 h.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
  simp_rw [hterm, Finset.sum_boole]
  convert (congrArg (Nat.cast (R := ℝ)) (Fintype.card_subtype P)).symm

private lemma sum_dirac_apply_eq {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (f : ι → α) (A : Set α) (hA : MeasurableSet A) :
    (∑ i ∈ s, Measure.dirac (f i)) A =
      ∑ i ∈ s, (by classical exact if f i ∈ A then (1 : ℝ≥0∞) else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_apply, Measure.dirac_apply' _ hA, ih,
      Finset.sum_insert hi]
    simp [Set.indicator_apply]

private lemma loopCount_eq_trace_of_strictMono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (θ k : ℕ) (x : Fin k → MarkPoint G)
    (hx_nz : ∀ i : Fin k, (x i).2.1 ≠ 0)
    (hx_mono : StrictMono fun i : Fin k ↦ unitCoord (x i).2.1)
    {ω : TimedConfig G} (hω : ω.toMeasure = ∑ i : Fin k, Measure.dirac (x i)) :
    (θ : ℝ) ^ loopCount ω =
      ((List.ofFn fun i : Fin k ↦ markMatrix θ (x i).1 (x i).2.2).prod).trace := by
  classical
  have hx_time_inj : Function.Injective (fun i : Fin k ↦ (x i).2.1) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact absurd (congrArg unitCoord hij) (ne_of_lt (hx_mono hlt))
    · exact heq
    · exact absurd (congrArg unitCoord hij) (ne_of_gt (hx_mono hgt))
  have hx_inj : Function.Injective x := fun i j hij ↦
    hx_time_inj (congrArg (fun z : MarkPoint G ↦ z.2.1) hij)
  have htoFinset : ω.toFinset = Finset.univ.image x := by
    ext z
    have hm := congrArg (fun μ : Measure (MarkPoint G) ↦ μ {z}) hω
    by_cases hz : z ∈ ω.toFinset
    · rw [toMeasure_apply_singleton_of_mem ω hz] at hm
      refine ⟨fun _ ↦ ?_, fun _ ↦ hz⟩
      by_contra hnot
      have hzero : (∑ i : Fin k, Measure.dirac (x i)) {z} = 0 := by
        rw [sum_dirac_apply_eq Finset.univ x {z} (measurableSet_singleton z)]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have : x i ≠ z := fun h ↦ hnot (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h⟩)
          simp [this]
      exact one_ne_zero (hm.trans hzero)
    · rw [toMeasure_apply_singleton_of_notMem ω hz] at hm
      refine ⟨fun h ↦ absurd h hz, fun hmem ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hmem
      have hpos : (∑ j : Fin k, Measure.dirac (x j)) {x i} = 1 := by
        rw [sum_dirac_apply_eq Finset.univ x {x i} (measurableSet_singleton _),
          Finset.sum_eq_single i]
        · simp
        · intro j _ hji; have hne : x j ≠ x i := fun h ↦ hji (hx_inj h); simp [hne]
        · simp
      exact absurd (hm.trans hpos) zero_ne_one
  have htimes : ω.times = Finset.univ.image (fun i : Fin k ↦ (x i).2.1) := by
    ext s
    rw [ω.mem_times_iff, Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨em, hem⟩ := Option.isSome_iff_exists.1 hs
      have hmem : (em.1, s, em.2) ∈ ω.toFinset := (mem_toFinset_iff ω _).2 hem
      rw [htoFinset, Finset.mem_image] at hmem
      obtain ⟨i, -, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, congrArg (fun z : MarkPoint G ↦ z.2.1) hi⟩
    · rintro ⟨i, -, rfl⟩
      have hmem : x i ∈ ω.toFinset := htoFinset ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
      rw [mem_toFinset_iff] at hmem; simp [hmem]
  have h0_not : (0 : UnitAddCircle) ∉ ω.times := by
    rw [htimes, Finset.mem_image]; rintro ⟨i, -, hi⟩; exact hx_nz i hi
  have hmark0 : ω.mark 0 = none := by
    cases hm : ω.mark 0 with
    | none => rfl
    | some _ => exact absurd ((ω.mem_times_iff 0).2 (by simp [hm])) h0_not
  have hmark_xi : ∀ i : Fin k, ω.mark (x i).2.1 = some ((x i).1, (x i).2.2) := fun i ↦
    (mem_toFinset_iff ω (x i)).1 (htoFinset ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
  have hcard : (cutTimes ω).card = k + 1 := by
    rw [cutTimes_def, Finset.card_insert_of_notMem h0_not, htimes,
      Finset.card_image_of_injective _ hx_time_inj, Finset.card_fin]
  let eFin : Fin (cutTimes ω).card ≃ Fin (k + 1) := finCongr hcard
  let g : Fin (k + 1) → UnitAddCircle := Fin.cases 0 (fun i ↦ (x i).2.1)
  have hg_mono : StrictMono (fun j : Fin (k + 1) ↦ unitCoord (g j)) := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ i =>
        dsimp only [g, Fin.cases_zero, Fin.cases_succ]
        rw [unitCoord_zero]
        refine lt_of_le_of_ne (unitCoord_nonneg _) fun h0 ↦
          hx_nz i (unitCoord_injective (h0.symm.trans unitCoord_zero.symm))
    | succ i =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ j => exact hx_mono (Fin.succ_lt_succ_iff.mp hab)
  have htime_eq : ∀ j : Fin (k + 1), timeAt (cutTimes ω) (eFin.symm j) = g j := fun j ↦ by
    apply unitCoord_injective
    refine strictMono_eq_of_range_eq
      ((strictMono_unitCoord_timeAt (cutTimes ω)).comp
        (show StrictMono eFin.symm from fun a b hab ↦ by simpa [eFin] using hab)) hg_mono ?_ j
    ext r
    simp only [Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨a, rfl⟩
      rcases (mem_cutTimes_iff ω _).1 (timeAt_mem (eFin.symm a)) with h0 | hmem
      · exact ⟨0, by simp [g, h0]⟩
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (htimes ▸ hmem)
        exact ⟨i.succ, by simp [g, hi]⟩
    · rintro ⟨a, rfl⟩
      have ha : g a ∈ cutTimes ω := by
        induction a using Fin.cases with
        | zero => exact zero_mem_cutTimes ω
        | succ i =>
          exact times_subset_cutTimes ω (htimes ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨b, hb⟩ := exists_timeAt_eq ha
      exact ⟨eFin b, by simp [hb]⟩
  have htime0 : timeAt (cutTimes ω) (eFin.symm 0) = 0 := htime_eq 0
  have htime_succ : ∀ j : Fin k, timeAt (cutTimes ω) (eFin.symm j.succ) = (x j).2.1 :=
    fun j ↦ htime_eq j.succ
  have hsub0 : eFin.symm 0 - 1 = eFin.symm (Fin.last k) := by
    ext
    have hv : (eFin.symm (0 : Fin (k + 1))).val = 0 := by simp [eFin]
    rw [fin_sub_one_val, hv, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp [eFin, hcard]
  have hadd_last : eFin.symm (Fin.last k) + 1 = eFin.symm 0 := by
    ext
    have hv : (eFin.symm (Fin.last k)).val = k := by simp [eFin]
    have h1 : (eFin.symm (Fin.last k) + 1).val = 0 := by
      rw [fin_add_one_val, hv, hcard, ite_eq_right_iff.mpr (by omega)]
    exact h1.trans (by simp [eFin])
  have hadd_cast : ∀ j : Fin k, eFin.symm j.castSucc + 1 = eFin.symm j.succ := fun j ↦ by
    ext
    have hv : (eFin.symm j.castSucc).val = j.1 := by simp [eFin]
    have h1 : (eFin.symm j.castSucc + 1).val = j.1 + 1 := by
      rw [fin_add_one_val, hv, hcard,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j.1 + 1 < k + 1) h)]
    exact h1.trans (by simp [eFin])
  have hsub_succ : ∀ j : Fin k, eFin.symm j.succ - 1 = eFin.symm j.castSucc := fun j ↦ by
    ext
    have hv : (eFin.symm j.succ).val = j.1 + 1 := by simp [eFin]
    rw [fin_sub_one_val, hv, ite_eq_right_iff.mpr (by omega)]
    simp [eFin]
  let P : (Fin (k + 1) → SpinConfig V θ) → Prop := fun σ ↦
    σ (Fin.last k) = σ 0 ∧
      ∀ j : Fin k, seamCond θ (x j).1 (x j).2.2 (σ j.castSucc) (σ j.succ)
  have hstep_eq : ∀ (σ : {σ // P σ}) (p q : HalfStrand V (cutTimes ω).card),
      (q = (markMatching G ω (cutTimes ω)).val p ∨ q = vertMatch (cutTimes ω).card p) →
      σ.1 (eFin p.2.1) p.1 = σ.1 (eFin q.2.1) q.1 := by
    rintro ⟨σ, hloop, hseam⟩ ⟨v, i, b⟩ q (rfl | rfl)
    · rw [markMatching_val_apply]
      have hi_eq : eFin.symm (eFin i) = i := Equiv.symm_apply_apply eFin i
      cases b
      · induction hi_ind : eFin i using Fin.cases with
        | zero =>
          have hi0 : i = eFin.symm 0 := hi_eq ▸ congrArg eFin.symm hi_ind
          have hm : ω.mark (timeAt (cutTimes ω) i) = none := by rw [hi0, htime0, hmark0]
          rw [seamMap_false_none G _ ω.mark v i hm, hi0, hsub0, Equiv.apply_symm_apply]
          exact congrFun hloop.symm v
        | succ j =>
          have hij : i = eFin.symm j.succ := hi_eq ▸ congrArg eFin.symm hi_ind
          have hm : ω.mark (timeAt (cutTimes ω) i) = some ((x j).1, (x j).2.2) := by
            rw [hij, htime_succ, hmark_xi]
          have hcj := hseam j
          cases hmk : (x j).2.2 with
          | cross =>
            have hcross : σ j.succ = σ j.castSucc ∘ edgeFlip (x j).1.1 := by
              simpa [seamCond, hmk] using hcj
            rw [seamMap_false_cross G _ ω.mark v i _ (hmk ▸ hm), hij, hsub_succ,
              Equiv.apply_symm_apply]
            exact congrFun hcross v
          | bar =>
            have hbar :
                (∀ u ∈ (x j).1.1, σ j.castSucc (edgeFlip (x j).1.1 u) = σ j.castSucc u ∧
                  σ j.succ (edgeFlip (x j).1.1 u) = σ j.succ u) ∧
                (∀ u ∉ (x j).1.1, σ j.succ u = σ j.castSucc u) := by
              simpa [seamCond, hmk] using hcj
            by_cases hv : v ∈ (x j).1.1
            · rw [seamMap_false_bar_mem G _ ω.mark v i _ (hmk ▸ hm) hv]
              dsimp only; rw [hi_ind, (hbar.1 v hv).2]
            · rw [seamMap_false_bar_not_mem G _ ω.mark v i _ (hmk ▸ hm) hv, hij, hsub_succ,
                Equiv.apply_symm_apply]
              exact hbar.2 v hv
      · induction hi_ind : eFin i using Fin.lastCases with
        | last =>
          have hilast : i = eFin.symm (Fin.last k) := hi_eq ▸ congrArg eFin.symm hi_ind
          have hm : ω.mark (timeAt (cutTimes ω) (i + 1)) = none := by
            rw [hilast, hadd_last, htime0, hmark0]
          rw [seamMap_true_none G _ ω.mark v i hm, hilast, hadd_last, Equiv.apply_symm_apply]
          exact congrFun hloop v
        | cast j =>
          have hij : i = eFin.symm j.castSucc := hi_eq ▸ congrArg eFin.symm hi_ind
          have hm : ω.mark (timeAt (cutTimes ω) (i + 1)) = some ((x j).1, (x j).2.2) := by
            rw [hij, hadd_cast, htime_succ, hmark_xi]
          have hcj := hseam j
          cases hmk : (x j).2.2 with
          | cross =>
            have hcross : σ j.succ = σ j.castSucc ∘ edgeFlip (x j).1.1 := by
              simpa [seamCond, hmk] using hcj
            rw [seamMap_true_cross G _ ω.mark v i _ (hmk ▸ hm), hij, hadd_cast,
              Equiv.apply_symm_apply]
            exact ((congrFun hcross (edgeFlip (x j).1.1 v)).trans (by simp)).symm
          | bar =>
            have hbar :
                (∀ u ∈ (x j).1.1, σ j.castSucc (edgeFlip (x j).1.1 u) = σ j.castSucc u ∧
                  σ j.succ (edgeFlip (x j).1.1 u) = σ j.succ u) ∧
                (∀ u ∉ (x j).1.1, σ j.succ u = σ j.castSucc u) := by
              simpa [seamCond, hmk] using hcj
            by_cases hv : v ∈ (x j).1.1
            · rw [seamMap_true_bar_mem G _ ω.mark v i _ (hmk ▸ hm) hv]
              dsimp only; rw [hi_ind, (hbar.1 v hv).1]
            · rw [seamMap_true_bar_not_mem G _ ω.mark v i _ (hmk ▸ hm) hv, hij, hadd_cast,
                Equiv.apply_symm_apply]
              exact (hbar.2 v hv).symm
    · simp [vertMatch_apply]
  have hvert : ∀ u i, loopOfStrand ω (u, i, true) = loopOfStrand ω (u, i, false) := fun u i ↦ by
    rw [loopOfStrand_def, loopOfStrand_def]
    exact Quotient.sound (Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ (Or.inr (by rw [vertMatch_apply]; rfl))))
  have hmark : ∀ p q : HalfStrand V (cutTimes ω).card,
      q = (markMatching G ω (cutTimes ω)).val p → loopOfStrand ω p = loopOfStrand ω q :=
    fun p q hq ↦ by
      rw [loopOfStrand_def, loopOfStrand_def]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hq))
  have hfwd_cond : ∀ f : Loop ω → Fin θ,
      P (fun j v ↦ f (loopOfStrand ω (v, eFin.symm j, false))) := fun f ↦ by
    refine ⟨?_, fun j ↦ ?_⟩
    · funext v
      refine congrArg f ((hvert v _).symm.trans (hmark (v, eFin.symm 0, false) _ ?_).symm)
      rw [markMatching_val_apply, seamMap_false_none G _ ω.mark v _ (by rw [htime0, hmark0]),
        hsub0]
    · cases hmk : (x j).2.2 with
      | cross =>
        dsimp only [seamCond]
        funext v
        refine congrArg f ((hmark (v, eFin.symm j.succ, false) _ ?_).trans (hvert _ _))
        rw [markMatching_val_apply,
          seamMap_false_cross G _ ω.mark v _ _ (by rw [htime_succ, hmark_xi, hmk]), hsub_succ]
      | bar =>
        dsimp only [seamCond]
        refine ⟨fun v hv ↦ ⟨?_, ?_⟩, fun v hv ↦ ?_⟩
        · refine congrArg f ((hvert _ _).symm.trans
            ((hmark (v, eFin.symm j.castSucc, true) _ ?_).symm.trans (hvert _ _)))
          rw [markMatching_val_apply, seamMap_true_bar_mem G _ ω.mark v _ _
            (by rw [hadd_cast, htime_succ, hmark_xi, hmk]) hv]
        · refine congrArg f (hmark (v, eFin.symm j.succ, false) _ ?_).symm
          rw [markMatching_val_apply,
            seamMap_false_bar_mem G _ ω.mark v _ _ (by rw [htime_succ, hmark_xi, hmk]) hv]
        · refine congrArg f ((hmark (v, eFin.symm j.succ, false) _ ?_).trans (hvert _ _))
          rw [markMatching_val_apply, seamMap_false_bar_not_mem G _ ω.mark v _ _
            (by rw [htime_succ, hmark_xi, hmk]) hv, hsub_succ]
  let eqvSpin : (Loop ω → Fin θ) ≃ {σ : Fin (k + 1) → SpinConfig V θ // P σ} :=
    { toFun := fun f ↦ ⟨fun j v ↦ f (loopOfStrand ω (v, eFin.symm j, false)), hfwd_cond f⟩
      invFun := fun σ γ ↦ Quotient.lift
        (fun p : HalfStrand V (cutTimes ω).card ↦ σ.1 (eFin p.2.1) p.1)
        (fun a b hab ↦ by
          change Relation.EqvGen _ a b at hab
          induction hab with
          | rel x y hxy => exact hstep_eq σ x y hxy
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2) γ
      left_inv := fun f ↦ funext fun γ ↦ Quotient.inductionOn γ fun ⟨v, i, b⟩ ↦ by
        change f (loopOfStrand ω (v, eFin.symm (eFin i), false)) =
          f (Quotient.mk (loopSetoid ω) (v, i, b))
        rw [Equiv.symm_apply_apply]; congr 1
        cases b
        · rw [loopOfStrand_def]
        · rw [← loopOfStrand_def]; exact (hvert v i).symm
      right_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (funext fun j ↦ funext fun v ↦ by
        dsimp only; rw [loopOfStrand_def]
        change σ (eFin (eFin.symm j)) v = σ j v; rw [Equiv.apply_symm_apply]) }
  have hcard_eq : θ ^ loopCount ω = Fintype.card {σ : Fin (k + 1) → SpinConfig V θ // P σ} := by
    calc θ ^ loopCount ω
        = Fintype.card (Fin θ) ^ Fintype.card (Loop ω) := by
          rw [Fintype.card_fin, card_loop_eq_loopCount]
      _ = Fintype.card (Loop ω → Fin θ) := (Fintype.card_fun).symm
      _ = Fintype.card {σ : Fin (k + 1) → SpinConfig V θ // P σ} := Fintype.card_congr eqvSpin
  rw [trace_list_prod_markMatrix, ← Nat.cast_pow]
  convert congrArg (Nat.cast (R := ℝ)) hcard_eq

/-! ### 3. Matrix exponential trace representation (`prop:trace-representation`) -/

private lemma convolutionPower_map_dirac {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (k : ℕ) :
    (Measure.map Measure.dirac Q).convolutionPower k =
      Measure.map (fun x : Fin k → X ↦ ∑ i : Fin k, Measure.dirac (x i))
        (Measure.pi fun _ : Fin k ↦ Q) := by
  classical
  have hm_sum : ∀ m : ℕ, Measurable (fun x : Fin m → X ↦ ∑ i : Fin m, Measure.dirac (x i)) :=
    fun m ↦ Finset.measurable_sum Finset.univ fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  induction k with
  | zero =>
    rw [Measure.convolutionPower_zero]
    ext s hs
    rw [Measure.map_apply (hm_sum 0) hs, Measure.dirac_apply' _ hs]
    have hpre : (fun x : Fin 0 → X ↦ ∑ i : Fin 0, Measure.dirac (x i)) ⁻¹' s =
        if (0 : Measure X) ∈ s then Set.univ else ∅ := by ext x; simp
    rw [hpre]
    split_ifs with h0 <;> simp [h0]
  | succ k ih =>
    have : IsProbabilityMeasure (Measure.map Measure.dirac Q) :=
      ⟨by rw [Measure.map_apply Measure.measurable_dirac MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    rw [Measure.convolutionPower_succ]
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      Measure.lintegral_conv (measurable_one.indicator hs), ih]
    have hmap_add : ∀ ξ : Measure X,
        (∫⁻ y : Measure X, s.indicator 1 (ξ + y) ∂Measure.map Measure.dirac Q) =
          ∫⁻ y : X, s.indicator 1 (ξ + Measure.dirac y) ∂Q := fun ξ ↦
      lintegral_map ((measurable_one.indicator hs).comp (measurable_const.add measurable_id))
        Measure.measurable_dirac
    simp_rw [hmap_add]
    have hm_outer : Measurable (fun ξ : Measure X ↦
        ∫⁻ y : X, s.indicator 1 (ξ + Measure.dirac y) ∂Q) :=
      Measurable.lintegral_prod_right' ((measurable_one.indicator hs).comp
        (measurable_fst.add (Measure.measurable_dirac.comp measurable_snd)))
    rw [lintegral_map hm_outer (hm_sum k)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ X) (Fin.last k)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ Q) (Fin.last k)
    have hm1 : Measurable (s.indicator (1 : Measure X → ℝ≥0∞)) := measurable_one.indicator hs
    have hm_a : Measurable (fun a : Fin (k + 1) → X ↦
        s.indicator (1 : Measure X → ℝ≥0∞) (∑ i : Fin (k + 1), Measure.dirac (a i))) :=
      hm1.comp (hm_sum (k + 1))
    have hm2 : Measurable (fun p : X × (Fin k → X) ↦
        s.indicator (1 : Measure X → ℝ≥0∞) (∑ i : Fin (k + 1), Measure.dirac (e.symm p i))) :=
      hm_a.comp e.symm.measurable
    rw [← hmp.symm.map_eq, lintegral_map hm1 (hm_sum (k + 1)), lintegral_map hm_a e.symm.measurable,
      lintegral_prod (fun p : X × (Fin k → X) ↦ s.indicator 1 (∑ i, Measure.dirac (e.symm p i)))
        hm2.aemeasurable,
      lintegral_lintegral_swap
        (f := fun (x : X) (y : Fin k → X) ↦
          s.indicator (1 : Measure X → ℝ≥0∞) (∑ i : Fin (k + 1), Measure.dirac (e.symm (x, y) i)))
        hm2.aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    let x' := e.symm (y, x)
    have hlast : x' (Fin.last k) = y :=
      Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) ↦ X) (Fin.last k) y x
    have hcast : (fun i : Fin k ↦ x' i.castSucc) = x :=
      funext fun i ↦ by simp [x', e]
    have hsum : (∑ i : Fin (k + 1), Measure.dirac (x' i)) =
        (∑ i : Fin k, Measure.dirac (x i)) + Measure.dirac y := by
      rw [Fin.sum_univ_castSucc, hlast, ← hcast]
    change s.indicator 1 ((∑ i : Fin k, Measure.dirac (x i)) + Measure.dirac y) =
      s.indicator 1 (∑ i : Fin (k + 1), Measure.dirac (x' i))
    rw [hsum]

private lemma measurePreserving_prod_rearrange {α₁ α₂ α₃ α₄ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃] [MeasurableSpace α₄]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃) (μ₄ : Measure α₄)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    MeasurePreserving
      (fun p : (α₁ × α₂) × (α₃ × α₄) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod μ₂).prod (μ₃.prod μ₄)) ((μ₁.prod μ₃).prod (μ₂.prod μ₄)) := by
  classical
  let f : (α₁ × α₂) × (α₃ × α₄) → (α₁ × α₃) × (α₂ × α₄) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hf : Measurable f := by fun_prop
  refine ⟨hf, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hf (hs.prod ht), ← lintegral_indicator_one (hf (hs.prod ht)),
    lintegral_prod _ (measurable_one.indicator (hf (hs.prod ht))).aemeasurable]
  have hind : ∀ (p₁ : α₁ × α₂) (p₂ : α₃ × α₄),
      (f ⁻¹' (s ×ˢ t)).indicator (1 : (α₁ × α₂) × (α₃ × α₄) → ℝ≥0∞) (p₁, p₂) =
        s.indicator 1 (p₁.1, p₂.1) * t.indicator 1 (p₁.2, p₂.2) := fun p₁ p₂ ↦ by
    by_cases h1 : (p₁.1, p₂.1) ∈ s <;> by_cases h2 : (p₁.2, p₂.2) ∈ t <;> simp [f, h1, h2]
  simp_rw [hind]
  have hm_s : Measurable (s.indicator (1 : α₁ × α₃ → ℝ≥0∞)) := measurable_one.indicator hs
  have hm_t : Measurable (t.indicator (1 : α₂ × α₄ → ℝ≥0∞)) := measurable_one.indicator ht
  have hm_outer : Measurable (fun p₁ : α₁ × α₂ ↦
      ∫⁻ p₂ : α₃ × α₄, s.indicator 1 (p₁.1, p₂.1) * t.indicator 1 (p₁.2, p₂.2) ∂μ₃.prod μ₄) :=
    Measurable.lintegral_prod_right'
      ((hm_s.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
        (hm_t.comp (measurable_fst.snd.prodMk measurable_snd.snd)))
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have hinner : ∀ (x₁ : α₁) (x₂ : α₂),
      (∫⁻ p₂ : α₃ × α₄, s.indicator 1 (x₁, p₂.1) * t.indicator 1 (x₂, p₂.2) ∂μ₃.prod μ₄) =
      (∫⁻ x₃ : α₃, s.indicator 1 (x₁, x₃) ∂μ₃) *
        (∫⁻ x₄ : α₄, t.indicator 1 (x₂, x₄) ∂μ₄) := fun x₁ x₂ ↦ by
    have hm_p₂ : Measurable (fun p₂ : α₃ × α₄ ↦
        s.indicator (1 : α₁ × α₃ → ℝ≥0∞) (x₁, p₂.1) *
          t.indicator (1 : α₂ × α₄ → ℝ≥0∞) (x₂, p₂.2)) :=
      (hm_s.comp (measurable_const.prodMk measurable_fst)).mul
        (hm_t.comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_prod _ hm_p₂.aemeasurable]
    have hl1 : ∀ x₃ : α₃,
        (∫⁻ y : α₄, s.indicator (1 : α₁ × α₃ → ℝ≥0∞) (x₁, x₃) *
          t.indicator (1 : α₂ × α₄ → ℝ≥0∞) (x₂, y) ∂μ₄) =
        s.indicator 1 (x₁, x₃) * ∫⁻ y : α₄, t.indicator 1 (x₂, y) ∂μ₄ := fun x₃ ↦
      lintegral_const_mul _ (hm_t.comp (measurable_const.prodMk measurable_id))
    simp_rw [hl1]
    exact lintegral_mul_const _ (hm_s.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hl2 : ∀ x₁ : α₁,
      (∫⁻ y : α₂, (∫⁻ x₃ : α₃, s.indicator (1 : α₁ × α₃ → ℝ≥0∞) (x₁, x₃) ∂μ₃) *
        (∫⁻ x₄ : α₄, t.indicator (1 : α₂ × α₄ → ℝ≥0∞) (y, x₄) ∂μ₄) ∂μ₂) =
      (∫⁻ x₃ : α₃, s.indicator 1 (x₁, x₃) ∂μ₃) *
        ∫⁻ y : α₂, ∫⁻ x₄ : α₄, t.indicator 1 (y, x₄) ∂μ₄ ∂μ₂ := fun x₁ ↦
    lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_t)
  simp_rw [hl2]
  rw [lintegral_mul_const _ (Measurable.lintegral_prod_right' hm_s),
    ← lintegral_prod (fun p : α₁ × α₃ ↦ s.indicator 1 p) hm_s.aemeasurable,
    ← lintegral_prod (fun p : α₂ × α₄ ↦ t.indicator 1 p) hm_t.aemeasurable,
    lintegral_indicator_one hs, lintegral_indicator_one ht]

private lemma measurePreserving_pi_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ k : ℕ, MeasurePreserving
      (fun p : Fin k → α × β ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2))
      (Measure.pi fun _ : Fin k ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin k ↦ μ).prod (Measure.pi fun _ : Fin k ↦ ν))
  | 0 => by
    have hφ : Measurable (fun p : Fin 0 → α × β ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)) := by
      fun_prop
    refine ⟨hφ, ?_⟩
    ext s _
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx⟩ := hs
      have hsu : s = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hsu, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ,
        measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty, measure_empty]
  | k + 1 => by
    let eα := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0
    let eβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ β) 0
    let eαβ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α × β) 0
    let e1 := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ.prod ν) 0
    let e2 := (MeasurePreserving.id (μ.prod ν)).prod (measurePreserving_pi_prod μ ν k)
    let e3 := measurePreserving_prod_rearrange μ ν
      (Measure.pi fun _ : Fin k ↦ μ) (Measure.pi fun _ : Fin k ↦ ν)
    let e4 := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm.prod
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0).symm
    have hcomp := (e4.comp e3).comp (e2.comp e1)
    have hfun :
        ((Prod.map ⇑eα.symm ⇑eβ.symm ∘
            fun p : (α × β) × ((Fin k → α) × (Fin k → β)) ↦
              ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          (Prod.map id (fun p : Fin k → α × β ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2))) ∘
          ⇑eαβ) =
        fun p : Fin (k + 1) → α × β ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2) := by
      funext p
      simp only [Function.comp_apply, Prod.map_apply, id_eq, eα, eβ, eαβ,
        MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_symm_apply]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · dsimp only; rw [Fin.insertNthEquiv_apply]
        induction i using Fin.cases with
        | zero => exact Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) ↦ α) 0 _ _
        | succ j =>
          have hj : Fin.succAbove (0 : Fin (k + 1)) j = j.succ := rfl
          rw [← hj, Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) ↦ α) 0 _ _ j]
          rfl
      · dsimp only; rw [Fin.insertNthEquiv_apply]
        induction i using Fin.cases with
        | zero => exact Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) ↦ β) 0 _ _
        | succ j =>
          have hj : Fin.succAbove (0 : Fin (k + 1)) j = j.succ := rfl
          rw [← hj, Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 1) ↦ β) 0 _ _ j]
          rfl
    dsimp only [eα, eβ, eαβ] at hfun
    exact hfun ▸ hcomp

private lemma isProb_count_div_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hM : 0 < Fintype.card (GraphEdge G)) :
    IsProbabilityMeasure
      (((Fintype.card (GraphEdge G) : ℝ≥0∞)⁻¹ • Measure.count : Measure (GraphEdge G))) := ⟨by
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

private lemma measurePreserving_splitMarkPoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hM : 0 < Fintype.card (GraphEdge G)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let Q_e : Measure (GraphEdge G) := ((Fintype.card (GraphEdge G) : ℝ≥0∞)⁻¹ • Measure.count)
    let Q_em : Measure (GraphEdge G × LoopMark) := Q_e.prod (markTypeMeasure u)
    let Q : Measure (MarkPoint G) :=
      Q_e.prod ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))
    MeasurePreserving (fun z : MarkPoint G ↦ ((z.1, z.2.2), z.2.1))
      Q (Q_em.prod (volume : Measure UnitAddCircle)) := by
  classical
  intro Q_e Q_em Q
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure (markTypeMeasure u) := isProbabilityMeasure_markTypeMeasure hu0 hu1
  have : IsProbabilityMeasure Q_e := isProb_count_div_edges G hM
  let f : MarkPoint G → (GraphEdge G × LoopMark) × UnitAddCircle :=
    fun z ↦ ((z.1, z.2.2), z.2.1)
  have hf : Measurable f := by fun_prop
  refine ⟨hf, ?_⟩
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hf (hs.prod ht), ← lintegral_indicator_one (hf (hs.prod ht))]
  dsimp only [Q]
  rw [lintegral_prod _ (measurable_one.indicator (hf (hs.prod ht))).aemeasurable]
  have hm_s : Measurable (s.indicator (1 : GraphEdge G × LoopMark → ℝ≥0∞)) :=
    measurable_one.indicator hs
  have hind : ∀ e : GraphEdge G,
      (∫⁻ y : UnitAddCircle × LoopMark,
        (f ⁻¹' (s ×ˢ t)).indicator 1 (e, y) ∂(volume.prod (markTypeMeasure u))) =
      volume t * ∫⁻ mk : LoopMark, s.indicator 1 (e, mk) ∂(markTypeMeasure u) := fun e ↦ by
    have hm_y : Measurable (fun y : UnitAddCircle × LoopMark ↦
        (f ⁻¹' (s ×ˢ t)).indicator (1 : MarkPoint G → ℝ≥0∞) (e, y)) :=
      (measurable_one.indicator (hf (hs.prod ht))).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm_y.aemeasurable]
    have hsplit : ∀ (v : UnitAddCircle) (mk : LoopMark),
        (f ⁻¹' (s ×ˢ t)).indicator (1 : MarkPoint G → ℝ≥0∞) (e, v, mk) =
          t.indicator 1 v * s.indicator 1 (e, mk) := fun v mk ↦ by
      by_cases h1 : (e, mk) ∈ s <;> by_cases h2 : v ∈ t <;> simp [f, h1, h2]
    simp_rw [hsplit]
    have hcm : ∀ v : UnitAddCircle,
        (∫⁻ y : LoopMark, t.indicator (1 : UnitAddCircle → ℝ≥0∞) v *
          s.indicator (1 : GraphEdge G × LoopMark → ℝ≥0∞) (e, y) ∂(markTypeMeasure u)) =
        t.indicator 1 v * ∫⁻ y : LoopMark, s.indicator 1 (e, y) ∂(markTypeMeasure u) := fun v ↦
      lintegral_const_mul _ (hm_s.comp (measurable_const.prodMk measurable_id))
    simp_rw [hcm]
    rw [lintegral_mul_const _ (measurable_one.indicator ht), lintegral_indicator_one ht]
  simp_rw [hind]
  rw [lintegral_const_mul (volume t) (Measurable.lintegral_prod_right' hm_s),
    ← lintegral_prod (fun p : GraphEdge G × LoopMark ↦ s.indicator 1 p) hm_s.aemeasurable,
    lintegral_indicator_one hs, mul_comm]

private def goodTimes (k : ℕ) : Set (Fin k → UnitAddCircle) :=
  {t | (∀ i, t i ≠ 0) ∧ Pairwise fun i j ↦ t i ≠ t j}

private def timeSimplex {k : ℕ} (σ : Equiv.Perm (Fin k)) : Set (Fin k → UnitAddCircle) :=
  {t | (∀ i, t i ≠ 0) ∧ StrictMono fun i ↦ unitCoord (t (σ i))}

private lemma measurableSet_forall_ne_zero (k : ℕ) :
    MeasurableSet {t : Fin k → UnitAddCircle | ∀ i, t i ≠ 0} := by
  rw [show {t : Fin k → UnitAddCircle | ∀ i, t i ≠ 0} =
      ⋂ i : Fin k, {t : Fin k → UnitAddCircle | t i ≠ 0} by ext; simp]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_singleton (0 : UnitAddCircle)).compl.preimage (measurable_pi_apply i)

private lemma measurableSet_timeSimplex {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MeasurableSet (timeSimplex σ) := by
  have heq : {t : Fin k → UnitAddCircle | StrictMono fun i ↦ unitCoord (t (σ i))} =
      ⋂ (a : Fin k) (b : Fin k) (_ : a < b),
        {t : Fin k → UnitAddCircle | unitCoord (t (σ a)) < unitCoord (t (σ b))} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono]
  rw [show timeSimplex σ = {t | ∀ i, t i ≠ 0} ∩ {t | StrictMono fun i ↦ unitCoord (t (σ i))}
    from rfl]
  refine (measurableSet_forall_ne_zero k).inter ?_
  rw [heq]
  exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_unitCoord.comp (measurable_pi_apply (σ a)))
      (measurable_unitCoord.comp (measurable_pi_apply (σ b)))

private lemma measurableSet_goodTimes (k : ℕ) : MeasurableSet (goodTimes k) := by
  have heq : {t : Fin k → UnitAddCircle | Pairwise fun i j ↦ t i ≠ t j} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j),
        ({t : Fin k → UnitAddCircle | unitCoord (t i) < unitCoord (t j)} ∪
         {t : Fin k → UnitAddCircle | unitCoord (t j) < unitCoord (t i)}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Pairwise, Set.mem_iInter, Set.mem_union]
    refine forall₂_congr fun i j ↦ forall_congr' fun _ ↦ ⟨fun hne ↦
      lt_or_gt_of_ne fun h ↦ hne (unitCoord_injective h), ?_⟩
    rintro (h | h) heq <;>
      [exact h.ne (congrArg unitCoord heq); exact h.ne' (congrArg unitCoord heq)]
  rw [show goodTimes k = {t | ∀ i, t i ≠ 0} ∩ {t | Pairwise fun i j ↦ t i ≠ t j} from rfl]
  refine (measurableSet_forall_ne_zero k).inter ?_
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_lt (measurable_unitCoord.comp (measurable_pi_apply i))
      (measurable_unitCoord.comp (measurable_pi_apply j))).union
      (measurableSet_lt (measurable_unitCoord.comp (measurable_pi_apply j))
        (measurable_unitCoord.comp (measurable_pi_apply i)))

private lemma pairwise_disjoint_timeSimplex (k : ℕ) :
    Pairwise (Disjoint on fun σ : Equiv.Perm (Fin k) ↦ timeSimplex σ) := by
  intro σ₁ σ₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro t ht1 ht2
  apply hne
  ext i
  have hr : Set.range (fun j : Fin k ↦ unitCoord (t (σ₁ j))) =
      Set.range (fun j : Fin k ↦ unitCoord (t (σ₂ j))) := by
    ext r; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ₂.symm (σ₁ j), by simpa using hj⟩,
      fun ⟨j, hj⟩ ↦ ⟨σ₁.symm (σ₂ j), by simpa using hj⟩⟩
  have heq := strictMono_eq_of_range_eq ht1.2 ht2.2 hr
  have hinj : Function.Injective t := fun a b hab ↦ by
    have h' : unitCoord (t (σ₁ (σ₁.symm a))) = unitCoord (t (σ₁ (σ₁.symm b))) := by simp [hab]
    simpa using congrArg σ₁ (ht1.2.injective h')
  exact congrArg Fin.val (hinj (unitCoord_injective (heq i)))

private lemma iUnion_timeSimplex_eq_goodTimes (k : ℕ) :
    (⋃ σ : Equiv.Perm (Fin k), timeSimplex σ) = goodTimes k := by
  classical
  ext t
  simp only [Set.mem_iUnion, timeSimplex, goodTimes, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hnz, hmono⟩
    refine ⟨hnz, fun i j hij heq ↦ hij ?_⟩
    have h1 : unitCoord (t (σ (σ.symm i))) = unitCoord (t (σ (σ.symm j))) := by simp [heq]
    simpa using congrArg σ (hmono.injective h1)
  · rintro ⟨hnz, hpair⟩
    let f : Fin k → ℝ := fun i ↦ unitCoord (t i)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne; exact hpair hne (unitCoord_injective hij)
    let S : Finset ℝ := Finset.univ.image f
    let iso : Fin k ≃o S := S.orderIsoOfFin (by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin])
    let e : Fin k ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun _ _ hij ↦ hf_inj (congrArg Subtype.val hij),
       fun ⟨_, hr⟩ ↦ let ⟨i, _, hi⟩ := Finset.mem_image.1 hr; ⟨i, Subtype.ext hi⟩⟩
    refine ⟨iso.toEquiv.trans e.symm, hnz, fun a b hab ↦ ?_⟩
    have hval : ∀ i : Fin k, f ((iso.toEquiv.trans e.symm) i) = (iso i).1 := fun i ↦
      congrArg Subtype.val (e.apply_symm_apply (iso i))
    change f ((iso.toEquiv.trans e.symm) a) < f ((iso.toEquiv.trans e.symm) b)
    rw [hval a, hval b]
    exact iso.strictMono hab

private lemma volume_unitAddCircle_singleton (s : UnitAddCircle) :
    (volume : Measure UnitAddCircle) {s} = 0 := by
  rw [← Metric.closedBall_zero (x := s), AddCircle.volume_closedBall]; simp

private lemma pi_volume_compl_goodTimes_eq_zero (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ (volume : Measure UnitAddCircle)) (goodTimes k)ᶜ = 0 := by
  classical
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have hsub : (goodTimes k)ᶜ =
      (⋃ i : Fin k, {t : Fin k → UnitAddCircle | t i = 0}) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {t : Fin k → UnitAddCircle | t i = t j}) := by
    ext t
    simp only [goodTimes, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall,
      not_not, Set.mem_union, Set.mem_iUnion, Pairwise]
    by_cases h : ∀ i : Fin k, t i ≠ 0
    · simp [h]
    · have hex : ∃ i : Fin k, t i = 0 := by simpa using h
      simp [h, hex]
  rw [hsub]
  refine measure_union_null (measure_iUnion_null fun i ↦ ?_)
    (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦ ?_)
  · have hmp := measurePreserving_eval (fun _ : Fin k ↦ (volume : Measure UnitAddCircle)) i
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure UnitAddCircle)) ((eval i) ⁻¹' {0}) = 0
    rw [hmp.measure_preimage (measurableSet_singleton (0 : UnitAddCircle)).nullMeasurableSet]
    exact volume_unitAddCircle_singleton 0
  · cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ UnitAddCircle) i
      have hmp := measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (volume : Measure UnitAddCircle)) i
      have hpre : {t : Fin (m + 1) → UnitAddCircle | t i = t j} =
          e ⁻¹' {p : UnitAddCircle × (Fin m → UnitAddCircle) | p.1 = p.2 j'} := by
        ext t; simp [e, Fin.removeNth_apply, hj']
      have hmset : MeasurableSet
          {p : UnitAddCircle × (Fin m → UnitAddCircle) | p.1 = p.2 j'} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply j').comp measurable_snd)
      rw [hpre, hmp.measure_preimage hmset.nullMeasurableSet, ← lintegral_indicator_one hmset,
        lintegral_prod _ (measurable_one.indicator hmset).aemeasurable,
        lintegral_lintegral_swap (f := fun s t' ↦
          {p : UnitAddCircle × (Fin m → UnitAddCircle) | p.1 = p.2 j'}.indicator
            (1 : UnitAddCircle × (Fin m → UnitAddCircle) → ℝ≥0∞) (s, t'))
          (measurable_one.indicator hmset).aemeasurable]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards with t'
      have hind : (fun s : UnitAddCircle ↦
          {p : UnitAddCircle × (Fin m → UnitAddCircle) | p.1 = p.2 j'}.indicator
            (1 : UnitAddCircle × (Fin m → UnitAddCircle) → ℝ≥0∞) (s, t')) =
          ({t' j'} : Set UnitAddCircle).indicator 1 := by ext s; simp [Set.indicator_apply]
      rw [hind, lintegral_indicator_one (measurableSet_singleton _), volume_unitAddCircle_singleton]
      rfl

private lemma lintegral_pi_markPoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hM : 0 < Fintype.card (GraphEdge G)) :
    let Q_e : Measure (GraphEdge G) := ((Fintype.card (GraphEdge G) : ℝ≥0∞)⁻¹ • Measure.count)
    let Q_em : Measure (GraphEdge G × LoopMark) := Q_e.prod (markTypeMeasure u)
    let Q : Measure (MarkPoint G) :=
      Q_e.prod ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))
    (∫⁻ x : Fin k → MarkPoint G,
      ENNReal.ofReal ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (x i)))
      ∂(Measure.pi fun _ : Fin k ↦ Q)) =
    ∫⁻ w : Fin k → GraphEdge G × LoopMark,
      ENNReal.ofReal (((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace)
      ∂(Measure.pi fun _ : Fin k ↦ Q_em) := by
  classical
  intro Q_e Q_em Q
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure (markTypeMeasure u) := isProbabilityMeasure_markTypeMeasure hu0 hu1
  have : IsProbabilityMeasure Q_e := isProb_count_div_edges G hM
  have : IsProbabilityMeasure Q_em := inferInstance
  have : IsProbabilityMeasure Q := inferInstance
  let ρ := Measure.pi fun _ : Fin k ↦ Q_em
  let ν := Measure.pi fun _ : Fin k ↦ (volume : Measure UnitAddCircle)
  let hsplit := measurePreserving_splitMarkPoint G hM hu0 hu1
  let hpi := measurePreserving_pi_prod Q_em (volume : Measure UnitAddCircle) k
  have hm_sum : Measurable (fun x : Fin k → MarkPoint G ↦ ∑ i : Fin k, Measure.dirac (x i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hm_F : Measurable (fun x : Fin k → MarkPoint G ↦
      ENNReal.ofReal ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (x i)))) :=
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (θ : ℝ) ^ n)).comp
      ((measurable_measLoopCount G).comp hm_sum)).ennreal_ofReal
  let φ : (Fin k → MarkPoint G) → (Fin k → GraphEdge G × LoopMark) × (Fin k → UnitAddCircle) :=
    fun x ↦ (fun i ↦ ((x i).1, (x i).2.2), fun i ↦ (x i).2.1)
  let ψ : (Fin k → GraphEdge G × LoopMark) × (Fin k → UnitAddCircle) → (Fin k → MarkPoint G) :=
    fun p i ↦ ((p.1 i).1, p.2 i, (p.1 i).2)
  have hmp_split : MeasurePreserving
      (fun x : Fin k → MarkPoint G ↦ fun i ↦ (((x i).1, (x i).2.2), (x i).2.1))
      (Measure.pi fun _ : Fin k ↦ Q)
      (Measure.pi fun _ : Fin k ↦ Q_em.prod (volume : Measure UnitAddCircle)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.pi_map_pi (fun _ ↦ hsplit.measurable.aemeasurable)]
    congr 1; funext _; exact hsplit.map_eq
  have hmp_φ : MeasurePreserving φ (Measure.pi fun _ : Fin k ↦ Q) (ρ.prod ν) :=
    hpi.comp hmp_split
  have hψ_meas : Measurable ψ := by fun_prop
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ funext fun i ↦ Prod.ext rfl (Prod.ext rfl rfl)
  have heq_int :
      (fun x : Fin k → MarkPoint G ↦
        ENNReal.ofReal ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (x i)))) =
      fun x ↦ ENNReal.ofReal
        ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (φ x) i))) :=
    funext fun x ↦ by simp only [hψφ]
  have hm_prod : Measurable (fun p : (Fin k → GraphEdge G × LoopMark) × (Fin k → UnitAddCircle) ↦
      ENNReal.ofReal ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (ψ p i)))) :=
    hm_F.comp hψ_meas
  rw [heq_int, ← lintegral_map (f := fun p ↦ ENNReal.ofReal ((θ : ℝ) ^ measLoopCount G
    (∑ i : Fin k, Measure.dirac (ψ p i)))) hm_prod hmp_φ.measurable, hmp_φ.map_eq]
  rw [lintegral_prod _ hm_prod.aemeasurable, lintegral_lintegral_swap hm_prod.aemeasurable]
  have hset_univ :
      (∫⁻ t : Fin k → UnitAddCircle, ∫⁻ w : Fin k → GraphEdge G × LoopMark,
        ENNReal.ofReal ((θ : ℝ) ^
          measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (w, t) i))) ∂ρ ∂ν) =
      ∫⁻ t in goodTimes k, ∫⁻ w : Fin k → GraphEdge G × LoopMark,
        ENNReal.ofReal ((θ : ℝ) ^
          measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (w, t) i))) ∂ρ ∂ν := by
    rw [← setLIntegral_univ]
    exact setLIntegral_congr (ae_eq_univ.mpr (pi_volume_compl_goodTimes_eq_zero k)).symm
  rw [hset_univ, ← iUnion_timeSimplex_eq_goodTimes k,
    lintegral_iUnion (fun σ ↦ measurableSet_timeSimplex σ) (pairwise_disjoint_timeSimplex k),
    tsum_fintype]
  let C : ℝ≥0∞ := ∫⁻ w : Fin k → GraphEdge G × LoopMark,
    ENNReal.ofReal (((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace) ∂ρ
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      (∫⁻ t in timeSimplex σ, ∫⁻ w : Fin k → GraphEdge G × LoopMark,
        ENNReal.ofReal ((θ : ℝ) ^
          measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (w, t) i))) ∂ρ ∂ν) =
      C * ν (timeSimplex σ) := fun σ ↦ by
    have hconst : ∀ t ∈ timeSimplex σ,
        (∫⁻ w : Fin k → GraphEdge G × LoopMark,
          ENNReal.ofReal ((θ : ℝ) ^
            measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (w, t) i))) ∂ρ) = C := fun t ht ↦ by
      have hmp_σ := (measurePreserving_piCongrLeft (fun _ : Fin k ↦ Q_em) σ).symm
      let pσ : (Fin k → GraphEdge G × LoopMark) → (Fin k → GraphEdge G × LoopMark) :=
        fun w i ↦ w (σ i)
      have hpσ_eq : (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ GraphEdge G × LoopMark) σ).symm =
          (pσ : _) := by
        funext w i; exact Equiv.piCongrLeft_symm_apply _ σ w i
      have hmp_pσ : MeasurePreserving pσ ρ ρ := by simpa [hpσ_eq] using hmp_σ
      have hrew : ∀ w : Fin k → GraphEdge G × LoopMark,
          ((θ : ℝ) ^ measLoopCount G (∑ i : Fin k, Measure.dirac (ψ (w, t) i))) =
          ((List.ofFn fun i : Fin k ↦
            markMatrix θ (pσ w i).1 (pσ w i).2).prod).trace := fun w ↦ by
        let y : Fin k → MarkPoint G := fun i ↦ ψ (pσ w, fun j ↦ t (σ j)) i
        have hy_sum : (∑ i : Fin k, Measure.dirac (ψ (w, t) i)) =
            ∑ i : Fin k, Measure.dirac (y i) := by
          symm; exact Equiv.sum_comp σ fun i ↦ Measure.dirac (ψ (w, t) i)
        obtain ⟨ω, hω⟩ := exists_toMeasure_of_pairwise_ne y fun i j hij h ↦
          hij (ht.2.injective (congrArg unitCoord h))
        rw [hy_sum, hω, measLoopCount_toMeasure]
        exact loopCount_eq_trace_of_strictMono θ k y (fun i ↦ ht.1 (σ i)) ht.2 hω.symm
      simp_rw [hrew]
      rw [← lintegral_map (f := fun u : Fin k → GraphEdge G × LoopMark ↦
          ENNReal.ofReal (((List.ofFn fun i : Fin k ↦ markMatrix θ (u i).1 (u i).2).prod).trace))
        Measurable.of_discrete hmp_pσ.measurable, hmp_pσ.map_eq]
    rw [setLIntegral_congr_fun (measurableSet_timeSimplex σ) hconst, setLIntegral_const]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_ν : (∑ σ : Equiv.Perm (Fin k), ν (timeSimplex σ)) = 1 := by
    rw [← measure_biUnion_finset (fun _ _ _ _ h ↦ pairwise_disjoint_timeSimplex k h)
        (fun σ _ ↦ measurableSet_timeSimplex σ)]
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [iUnion_timeSimplex_eq_goodTimes k]
    have hadd : ν (goodTimes k) + ν (goodTimes k)ᶜ = ν univ :=
      measure_add_measure_compl (measurableSet_goodTimes k)
    rwa [pi_volume_compl_goodTimes_eq_zero k, add_zero, measure_univ] at hadd
  rw [hsum_ν, mul_one]

private lemma loopCouplingMatrix_pow_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u : ℝ) :
    ∀ k : ℕ,
      loopCouplingMatrix G θ u ^ k =
        ∑ w : Fin k → GraphEdge G × LoopMark,
          (∏ i : Fin k, markWeight u (w i).2) •
            (List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod
  | 0 => by rw [pow_zero, Fintype.sum_unique]; simp [List.ofFn_zero]
  | k + 1 => by
    rw [pow_succ', loopCouplingMatrix_pow_eq_sum G θ u k]
    have hA : loopCouplingMatrix G θ u =
        ∑ p : GraphEdge G × LoopMark, markWeight u p.2 • markMatrix θ p.1 p.2 := by
      rw [Fintype.sum_prod_type, loopCouplingMatrix_def]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      let eMk : LoopMark ≃ Bool :=
        { toFun := fun mk ↦ match mk with | .cross => true | .bar => false
          invFun := fun b ↦ if b then .cross else .bar
          left_inv := fun mk ↦ by cases mk <;> rfl
          right_inv := fun b ↦ by cases b <;> rfl }
      have hmk : (∑ mk : LoopMark, markWeight u mk • markMatrix θ e mk) =
          u • spinCrossMatrix θ e + (1 - u) • spinBarMatrix θ e := by
        rw [Fintype.sum_equiv eMk _ (fun b ↦ if b then markWeight u .cross • markMatrix θ e .cross
          else markWeight u .bar • markMatrix θ e .bar) (fun mk ↦ by cases mk <;> rfl),
          Fintype.sum_bool]
        simp [markWeight_cross, markWeight_bar, markMatrix]
      exact (edgeInteractionMatrix_def θ u e).trans hmk.symm
    rw [hA, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Fintype.sum_prod_type']
    let heqv : (GraphEdge G × LoopMark) × (Fin k → GraphEdge G × LoopMark) ≃
        (Fin (k + 1) → GraphEdge G × LoopMark) :=
      { toFun := fun pw ↦ Fin.cons pw.1 pw.2
        invFun := fun w ↦ (w 0, Fin.tail w)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun w ↦ Fin.cons_self_tail w }
    refine Fintype.sum_equiv heqv _ _ fun ⟨p, w⟩ ↦ ?_
    have hcon : heqv (p, w) = Fin.cons p w := rfl
    rw [hcon, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    rfl

private lemma loopCouplingMatrix_entry_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (σ τ : SpinConfig V θ) : 0 ≤ loopCouplingMatrix G θ u σ τ := by
  rw [loopCouplingMatrix_def, Matrix.sum_apply]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  rw [edgeInteractionMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, spinCrossMatrix_apply, spinBarMatrix_apply]
  refine add_nonneg (mul_nonneg hu0 ?_) (mul_nonneg (sub_nonneg.mpr hu1) ?_) <;>
    split_ifs <;> norm_num

private lemma lintegral_pi_trace_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hM : 0 < Fintype.card (GraphEdge G)) :
    let Q_e : Measure (GraphEdge G) := ((Fintype.card (GraphEdge G) : ℝ≥0∞)⁻¹ • Measure.count)
    let Q_em : Measure (GraphEdge G × LoopMark) := Q_e.prod (markTypeMeasure u)
    (∫⁻ w : Fin k → GraphEdge G × LoopMark,
      ENNReal.ofReal (((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace)
      ∂(Measure.pi fun _ : Fin k ↦ Q_em)) =
    ENNReal.ofReal
      (((Fintype.card (GraphEdge G) : ℝ)⁻¹ ^ k) * (loopCouplingMatrix G θ u ^ k).trace) := by
  classical
  intro Q_e Q_em
  have : IsProbabilityMeasure Q_e := isProb_count_div_edges G hM
  have : IsProbabilityMeasure (markTypeMeasure u) := isProbabilityMeasure_markTypeMeasure hu0 hu1
  have : IsProbabilityMeasure Q_em := inferInstance
  have hM_pos : (0 : ℝ) < Fintype.card (GraphEdge G) := Nat.cast_pos.mpr hM
  have hsing : ∀ p : GraphEdge G × LoopMark,
      Q_em {p} = ENNReal.ofReal ((Fintype.card (GraphEdge G) : ℝ)⁻¹ * markWeight u p.2) :=
    fun p ↦ by
      rw [show ({p} : Set (GraphEdge G × LoopMark)) = {p.1} ×ˢ {p.2} by ext q; simp [Prod.ext_iff],
        Measure.prod_prod]
      have h1 : Q_e {p.1} = ENNReal.ofReal (Fintype.card (GraphEdge G) : ℝ)⁻¹ := by
        rw [smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
          ENNReal.ofReal_inv_of_pos hM_pos, ENNReal.ofReal_natCast]
      have h2 : markTypeMeasure u {p.2} = ENNReal.ofReal (markWeight u p.2) := by
        cases p.2 <;> simp [markTypeMeasure_cross, markTypeMeasure_bar,
          markWeight_cross, markWeight_bar]
      rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  have htr_nn : ∀ w : Fin k → GraphEdge G × LoopMark,
      0 ≤ ((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace := fun w ↦ by
    rw [trace_list_prod_markMatrix θ k (fun i ↦ ((w i).1, (0 : UnitAddCircle), (w i).2))]
    exact Nat.cast_nonneg _
  rw [lintegral_fintype]
  have hterm : ∀ w : Fin k → GraphEdge G × LoopMark,
      ENNReal.ofReal (((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace) *
        (Measure.pi fun _ : Fin k ↦ Q_em) {w} =
      ENNReal.ofReal (((Fintype.card (GraphEdge G) : ℝ)⁻¹ ^ k) *
        ((∏ i : Fin k, markWeight u (w i).2) *
          ((List.ofFn fun i : Fin k ↦ markMatrix θ (w i).1 (w i).2).prod).trace)) := fun w ↦ by
    rw [Measure.pi_singleton]; simp_rw [hsing]
    have hprod_eq : (∏ i : Fin k,
        ENNReal.ofReal ((Fintype.card (GraphEdge G) : ℝ)⁻¹ * markWeight u (w i).2)) =
        ENNReal.ofReal
          ((Fintype.card (GraphEdge G) : ℝ)⁻¹ ^ k * ∏ i : Fin k, markWeight u (w i).2) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (by positivity) (markWeight_nonneg hu0 hu1 (w i).2)]
      simp [Finset.prod_mul_distrib]
    rw [hprod_eq, ← ENNReal.ofReal_mul (htr_nn w)]; congr 1; ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (by positivity)
    (mul_nonneg (Finset.prod_nonneg fun i _ ↦ markWeight_nonneg hu0 hu1 (w i).2) (htr_nn w))]
  congr 1
  rw [← Finset.mul_sum, loopCouplingMatrix_pow_eq_sum, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul]

private lemma exp_fun_apply {α : Type*} [Finite α] (f : α → ℝ) (a : α) :
    NormedSpace.exp f a = Real.exp (f a) := by
  have := Fintype.ofFinite α
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) f).map
    (Pi.evalRingHom (fun _ ↦ ℝ) a) (continuous_apply a)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (f a)
  rw [← Real.exp_eq_exp_ℝ] at h2
  exact h1.unique h2

/-- **Trace representation of the loop partition function (`prop:trace-representation`).** -/
theorem trace_representation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    partitionFun G (θ : ℝ) t u = (NormedSpace.exp (-t • loopHamiltonian G θ u)).trace := by
  classical
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [partitionFun_zero_time, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  by_cases hM : Fintype.card (GraphEdge G) = 0
  · have : IsEmpty (GraphEdge G) := Fintype.card_eq_zero_iff.mp hM
    have hA0 : loopCouplingMatrix G θ u = 0 := by
      rw [loopCouplingMatrix_def, Finset.univ_eq_empty, Finset.sum_empty]
    have hH0 : loopHamiltonian G θ u = 0 := by rw [loopHamiltonian_def, hM, hA0]; simp
    have hI0 : baseIntensity G t u = 0 := by
      rw [← Measure.measure_univ_eq_zero, baseIntensity_univ G ht hu0 hu1, hM]; simp
    rw [partitionFun_def, loopPointLaw_def, hI0, Measure.finitePoissonLawOf_zero,
      ← loopPointLaw_zero_time G u, ← partitionFun_def, partitionFun_zero_time,
      hH0, smul_zero, NormedSpace.exp_zero, Matrix.trace_one,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hM_pos : 0 < Fintype.card (GraphEdge G) := Nat.pos_of_ne_zero hM
  let M : ℕ := Fintype.card (GraphEdge G)
  let Q_e : Measure (GraphEdge G) := ((M : ℝ≥0∞)⁻¹ • Measure.count)
  let Q : Measure (MarkPoint G) :=
    Q_e.prod ((volume : Measure UnitAddCircle).prod (markTypeMeasure u))
  have : IsProbabilityMeasure Q_e := isProb_count_div_edges G hM_pos
  have : IsProbabilityMeasure (markTypeMeasure u) := isProbabilityMeasure_markTypeMeasure hu0 hu1
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  have : IsProbabilityMeasure Q := inferInstance
  have hbase_univ : baseIntensity G t u univ = ENNReal.ofReal (t * M) :=
    baseIntensity_univ G ht hu0 hu1
  let r : ℝ≥0 := ⟨t * M, mul_nonneg ht (Nat.cast_nonneg M)⟩
  have hr_eq : (baseIntensity G t u univ).toNNReal = r := by
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal (hbase_univ ▸ ENNReal.ofReal_lt_top.ne),
      hbase_univ]
    exact ENNReal.ofReal_eq_coe_nnreal (mul_nonneg ht (Nat.cast_nonneg M))
  have hQ_eq : (baseIntensity G t u univ)⁻¹ • baseIntensity G t u = Q := by
    rw [hbase_univ, baseIntensity_def, ENNReal.ofReal_mul ht,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr ht_pos).ne')
        (Or.inl ENNReal.ofReal_lt_top.ne),
      ENNReal.ofReal_natCast, smul_smul, mul_right_comm,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht_pos).ne' ENNReal.ofReal_lt_top.ne,
      one_mul, ← Measure.prod_smul_left]
  have hlaw : loopPointLaw G t u = compoundPoissonMeasure r (Q.map Measure.dirac) := by
    rw [loopPointLaw_def, Measure.finitePoissonLawOf_def, hr_eq, hQ_eq,
      finitePoissonLaw_eq_compoundPoissonMeasure]
  have hpart_nn : 0 ≤ partitionFun G (θ : ℝ) t u := by
    rw [partitionFun_def]; exact integral_nonneg fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _
  have hLHS : ENNReal.ofReal (partitionFun G (θ : ℝ) t u) =
      ∫⁻ k : ℕ, ENNReal.ofReal ((M : ℝ)⁻¹ ^ k * (loopCouplingMatrix G θ u ^ k).trace) ∂Po(r) := by
    rw [partitionFun_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_pow_measLoopCount G θ t u (Nat.cast_nonneg _))
      (Filter.Eventually.of_forall fun _ ↦ pow_nonneg (Nat.cast_nonneg _) _),
      hlaw, lintegral_compoundPoissonMeasure]
    refine lintegral_congr fun k ↦ ?_
    rw [convolutionPower_map_dirac Q k, lintegral_map]
    · rw [lintegral_pi_markPoint G θ k hu0 hu1 hM_pos,
        lintegral_pi_trace_eq_pow G θ k hu0 hu1 hM_pos]
    · exact ((Measurable.of_discrete (f := fun n : ℕ ↦ (θ : ℝ) ^ n)).comp
        (measurable_measLoopCount G)).ennreal_ofReal
    · exact Finset.measurable_sum Finset.univ fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
  have hf_nn : ∀ k : ℕ, 0 ≤ (M : ℝ)⁻¹ ^ k * (loopCouplingMatrix G θ u ^ k).trace := fun k ↦
    mul_nonneg (by positivity)
      (Matrix.trace_pow_nonneg (loopCouplingMatrix_entry_nonneg G θ hu0 hu1) k)
  have hsum : HasSum (fun k : ℕ ↦
      Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ) *
        ((M : ℝ)⁻¹ ^ k * (loopCouplingMatrix G θ u ^ k).trace))
      (Real.exp (-t * M) * (NormedSpace.exp (t • loopCouplingMatrix G θ u)).trace) := by
    refine ((Matrix.hasSum_trace_exp (t • loopCouplingMatrix G θ u)).mul_left
      (Real.exp (-t * M))).congr_fun fun k ↦ ?_
    have hcancel : (M : ℝ) ^ k * (M : ℝ)⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM), one_pow]
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, show (r : ℝ) = t * M from rfl, neg_mul, mul_pow,
      div_eq_mul_inv]
    calc Real.exp (-(t * M)) * (t ^ k * (M : ℝ) ^ k) * (k.factorial : ℝ)⁻¹ *
          ((M : ℝ)⁻¹ ^ k * (loopCouplingMatrix G θ u ^ k).trace)
        = Real.exp (-(t * M)) * ((k.factorial : ℝ)⁻¹ * (t ^ k *
            ((M : ℝ) ^ k * (M : ℝ)⁻¹ ^ k) * (loopCouplingMatrix G θ u ^ k).trace)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hRHS_eq := hLHS.trans (lintegral_ofReal_poissonMeasure hf_nn r hsum)
  have hH_split : -t • loopHamiltonian G θ u =
      (-t * M) • (1 : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) +
        t • loopCouplingMatrix G θ u := by
    rw [loopHamiltonian_def, smul_sub, smul_smul, neg_smul, sub_neg_eq_add]
  have hexp_smul_one :
      NormedSpace.exp ((-t * M) • (1 : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ)) =
        Real.exp (-t * M) • (1 : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.exp_diagonal,
      show NormedSpace.exp (fun _ : SpinConfig V θ ↦ -t * M) = fun _ ↦ Real.exp (-t * M)
        from funext fun σ ↦ exp_fun_apply _ σ,
      Matrix.smul_one_eq_diagonal]
  have hRHS_nn : 0 ≤ Real.exp (-t * M) * (NormedSpace.exp (t • loopCouplingMatrix G θ u)).trace :=
    mul_nonneg (Real.exp_pos _).le
      ((isHermitian_loopCouplingMatrix G θ u).smul (IsSelfAdjoint.all t)).trace_exp_nonneg
  rw [ENNReal.ofReal_eq_ofReal_iff hpart_nn hRHS_nn] at hRHS_eq
  rw [hRHS_eq, hH_split, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    hexp_smul_one, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]

/-- Existence of a real symmetric Hamiltonian whose exponential trace equals `Z_G(θ, t, u)` for
all `t ≥ 0`. -/
theorem exists_isHermitian_trace_representation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ H : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ,
      H.IsHermitian ∧ ∀ t ≥ 0, partitionFun G (θ : ℝ) t u = (NormedSpace.exp (-t • H)).trace :=
  ⟨loopHamiltonian G θ u, isHermitian_loopHamiltonian G θ u,
    fun _ ht ↦ trace_representation G θ hu0 hu1 ht⟩

/-! ### 4. Logarithmic convexity of `t ↦ Z_G(θ, t, u)` (`prop:logconvex`) -/

/-- Spectral expansion `tr(exp(-t H_{G,θ,u})) = ∑ σ, exp(-t λ_σ)`. -/
theorem trace_exp_neg_smul_loopHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) (u t : ℝ) :
    (NormedSpace.exp (-t • loopHamiltonian G θ u)).trace =
      ∑ σ : SpinConfig V θ,
        Real.exp (-t * (isHermitian_loopHamiltonian G θ u).eigenvalues σ) := by
  let hH := isHermitian_loopHamiltonian G θ u
  let U : (Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  have hspec : loopHamiltonian G θ u =
      (↑U : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) * Matrix.diagonal hH.eigenvalues *
        (↑U⁻¹ : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, Unitary.val_toUnits_apply] using hs
  have hconj : -t • loopHamiltonian G θ u =
      (↑U : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) *
        Matrix.diagonal (fun σ ↦ -t * hH.eigenvalues σ) *
        (↑U⁻¹ : Matrix (SpinConfig V θ) (SpinConfig V θ) ℝ) := by
    conv_lhs => rw [hspec]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  rw [hconj, Matrix.exp_units_conj U, Matrix.trace_mul_comm, ← mul_assoc]
  simp only [Units.inv_mul, one_mul, Matrix.exp_diagonal, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun σ _ ↦ exp_fun_apply _ σ

/-- Eigenvalue sum representation `Z_G(θ, t, u) = ∑ σ, exp(-t λ_σ)` for all `t ≥ 0`. -/
theorem partitionFun_eq_sum_exp_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (θ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    partitionFun G (θ : ℝ) t u =
      ∑ σ : SpinConfig V θ,
        Real.exp (-t * (isHermitian_loopHamiltonian G θ u).eigenvalues σ) := by
  rw [trace_representation G θ hu0 hu1 ht, trace_exp_neg_smul_loopHamiltonian]

/-- `t ↦ Z_G(θ, t, u)` is logarithmically convex on `[0, ∞)`. -/
theorem logConvexOn_partitionFun {V : Type*} [Fintype V]
    (G : SimpleGraph V) (θ : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Convex.LogConvexOn (Set.Ici (0 : ℝ)) (fun t ↦ partitionFun G (θ : ℝ) t u) := by
  classical
  let hH := isHermitian_loopHamiltonian G θ u
  have hsum : Convex.LogConvexOn (Set.Ici (0 : ℝ))
      (fun t ↦ ∑ σ : SpinConfig V θ, Real.exp (-t * hH.eigenvalues σ)) := by
    refine Convex.LogConvexOn.sum Finset.univ (convex_Ici 0) fun σ _ ↦ ?_
    have hcomp := (Convex.logConvexOn_exp (convex_univ (𝕜 := ℝ))).comp_linearMap
      (LinearMap.mul ℝ ℝ (-hH.eigenvalues σ))
    refine (hcomp.subset (Set.subset_univ _) (convex_Ici 0)).congr fun t _ ↦ ?_
    simp [Function.comp_apply, mul_comm]
  exact hsum.congr fun t ht ↦ (partitionFun_eq_sum_exp_eigenvalues G θ hu0 hu1 ht).symm

/-- `t ↦ Real.log (Z_G(θ, t, u))` is convex on `[0, ∞)` when `0 < θ`. -/
theorem convexOn_log_partitionFun {V : Type*} [Fintype V]
    (G : SimpleGraph V) (θ : ℕ) (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.log (partitionFun G (θ : ℝ) t u)) :=
  (logConvexOn_partitionFun G θ hu0 hu1).convexOn_log fun t _ ↦
    partitionFun_pos G (Nat.cast_pos.mpr hθ) t u

private lemma deriv_data_sum_exp {ι : Type*} (s : Finset ι) (hne : s.Nonempty) (c : ι → ℝ) :
    let F : ℝ → ℝ := fun t ↦ ∑ i ∈ s, Real.exp (-t * c i)
    let F' : ℝ → ℝ := fun t ↦ ∑ i ∈ s, (-c i) * Real.exp (-t * c i)
    let F'' : ℝ → ℝ := fun t ↦ ∑ i ∈ s, (c i) ^ 2 * Real.exp (-t * c i)
    (∀ t, 0 < F t) ∧ (∀ t, HasDerivAt F (F' t) t) ∧ (∀ t, HasDerivAt F' (F'' t) t) ∧
    (∀ t, 0 ≤ (F'' t * F t - F' t * F' t) / F t ^ 2) := by
  intro F F' F''
  have hpos : ∀ t, 0 < F t := fun t ↦ Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hne
  have hterm : ∀ i : ι, ∀ t : ℝ,
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r * c i)) ((-c i) * Real.exp (-t * c i)) t := fun i t ↦ by
    have hlin : (fun r : ℝ ↦ -r * c i) = fun r : ℝ ↦ r * (-c i) := funext fun r ↦ by ring
    simpa [hlin, mul_comm] using ((hasDerivAt_id' t).mul_const (-c i)).exp
  have h1 : ∀ t, HasDerivAt F (F' t) t := fun t ↦ HasDerivAt.fun_sum fun i _ ↦ hterm i t
  have h2 : ∀ t, HasDerivAt F' (F'' t) t := fun t ↦ HasDerivAt.fun_sum fun i _ ↦ by
    convert (hterm i t).const_mul (-c i) using 1; ring
  have hnn : ∀ t, 0 ≤ (F'' t * F t - F' t * F' t) / F t ^ 2 := fun t ↦ by
    refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (Real.exp (-t * c i)))
      (fun i ↦ (-c i) * Real.sqrt (Real.exp (-t * c i)))
    have hA : (∑ i ∈ s, Real.sqrt (Real.exp (-t * c i)) *
        ((-c i) * Real.sqrt (Real.exp (-t * c i)))) = F' t :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, Real.mul_self_sqrt (Real.exp_pos _).le]
    have hB : (∑ i ∈ s, (Real.sqrt (Real.exp (-t * c i))) ^ 2) = F t :=
      Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (Real.exp_pos _).le
    have hC : (∑ i ∈ s, ((-c i) * Real.sqrt (Real.exp (-t * c i))) ^ 2) = F'' t :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, neg_sq, Real.sq_sqrt (Real.exp_pos _).le]
    rw [hA, hB, hC, mul_comm (F t) (F'' t)] at hcs; linarith
  exact ⟨hpos, h1, h2, hnn⟩

/-- Nonnegativity of the second right-hand derivative of `t ↦ log Z_G(θ, t, u)` on `[0, ∞)`. -/
theorem second_derivWithin_log_partitionFun_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (θ : ℕ) (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ t ≥ 0,
      0 ≤ derivWithin
        (derivWithin (fun s ↦ Real.log (partitionFun G (θ : ℝ) s u)) (Set.Ici 0))
        (Set.Ici 0) t := by
  classical
  let c : SpinConfig V θ → ℝ := (isHermitian_loopHamiltonian G θ u).eigenvalues
  obtain ⟨hpos, h1, h2, hnn⟩ :=
    deriv_data_sum_exp Finset.univ ⟨fun _ ↦ ⟨0, hθ⟩, Finset.mem_univ _⟩ c
  have hlog_eq : ∀ s ∈ Set.Ici (0 : ℝ), Real.log (partitionFun G (θ : ℝ) s u) =
      Real.log (∑ σ : SpinConfig V θ, Real.exp (-s * c σ)) := fun s hs ↦
    congrArg Real.log (partitionFun_eq_sum_exp_eigenvalues G θ hu0 hu1 hs)
  have hdw1 : ∀ s ∈ Set.Ici (0 : ℝ),
      derivWithin (fun r ↦ Real.log (partitionFun G (θ : ℝ) r u)) (Set.Ici 0) s =
        (∑ σ, (-c σ) * Real.exp (-s * c σ)) / (∑ σ, Real.exp (-s * c σ)) := fun s hs ↦
    (((h1 s).log (hpos s).ne').hasDerivWithinAt.congr hlog_eq (hlog_eq s hs)).derivWithin
      (uniqueDiffOn_Ici 0 s hs)
  intro t ht
  rw [(((h2 t).div (h1 t) (hpos t).ne').hasDerivWithinAt.congr hdw1
    (hdw1 t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact hnn t

/-- Nonnegativity of the second derivative of `t ↦ log Z_G(θ, t, u)` for all `t > 0`. -/
theorem second_deriv_log_partitionFun_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (θ : ℕ) (hθ : 0 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∀ t > 0,
      0 ≤ deriv (deriv (fun s ↦ Real.log (partitionFun G (θ : ℝ) s u))) t := by
  classical
  let c : SpinConfig V θ → ℝ := (isHermitian_loopHamiltonian G θ u).eigenvalues
  obtain ⟨hpos, h1, h2, hnn⟩ :=
    deriv_data_sum_exp Finset.univ ⟨fun _ ↦ ⟨0, hθ⟩, Finset.mem_univ _⟩ c
  have hd1 : ∀ s > 0, deriv (fun r ↦ Real.log (partitionFun G (θ : ℝ) r u)) s =
      (∑ σ, (-c σ) * Real.exp (-s * c σ)) / (∑ σ, Real.exp (-s * c σ)) := fun s hs ↦ by
    have hev : (fun r ↦ Real.log (partitionFun G (θ : ℝ) r u)) =ᶠ[𝓝 s]
        fun r ↦ Real.log (∑ σ, Real.exp (-r * c σ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦
        congrArg Real.log (partitionFun_eq_sum_exp_eigenvalues G θ hu0 hu1 hr.le)
    exact (((h1 s).log (hpos s).ne').congr_of_eventuallyEq hev).deriv
  intro t ht
  rw [(((h2 t).div (h1 t) (hpos t).ne').congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) hd1)).deriv]
  exact hnn t

/-- **Log-convexity of the partition function (`prop:logconvex`).** For `θ > 1` and `u ∈ [0, 1]`,
`t ↦ Z_G(θ, t, u)` is logarithmically convex on `[0, ∞)`, `t ↦ log Z_G(θ, t, u)` is convex on
`[0, ∞)`, and its second derivative is nonnegative on `(0, ∞)` (and on `[0, ∞)` within
`[0, ∞)`). -/
theorem prop_logconvex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (θ : ℕ) (hθ : 1 < θ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Convex.LogConvexOn (Set.Ici (0 : ℝ)) (fun t ↦ partitionFun G (θ : ℝ) t u) ∧
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.log (partitionFun G (θ : ℝ) t u)) ∧
      (∀ t ≥ 0, 0 ≤ derivWithin
        (derivWithin (fun s ↦ Real.log (partitionFun G (θ : ℝ) s u)) (Set.Ici 0)) (Set.Ici 0) t) ∧
      (∀ t > 0, 0 ≤ deriv (deriv (fun s ↦ Real.log (partitionFun G (θ : ℝ) s u))) t) :=
  ⟨logConvexOn_partitionFun G θ hu0 hu1,
    convexOn_log_partitionFun G θ (lt_trans zero_lt_one hθ) hu0 hu1,
    second_derivWithin_log_partitionFun_nonneg G θ (lt_trans zero_lt_one hθ) hu0 hu1,
    second_deriv_log_partitionFun_nonneg G θ (lt_trans zero_lt_one hθ) hu0 hu1⟩

end

end Papers.arxiv_2604_20514
