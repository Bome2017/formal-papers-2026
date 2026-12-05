module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Guan, Shuai Shao, Ke Shi, "An LP
   Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism",
   arXiv:2607.27961, https://arxiv.org/abs/2607.27961. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27961.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact

/-!
# Linear Programming Relaxation, Cubic Potential, Affine Lifting, and `f_56`

This module formalizes Sections 3 and 4 (plus the `f_56` example from Section 1) of
Jincheng Guan, Shuai Shao, and Ke Shi, *"An LP Algorithm for Counting Eulerian Orientations
Through the Lens of Quasi-polymorphism"* (`arXiv:2607.27961`,
`main.tex`).

## Main definitions

- `Papers.arxiv_2607_27961.InPolytope`, `polytope`: the linear system `L(Ω)` and its feasible
  polytope `P(Ω)` (Section 3, eq. ).
- `Papers.arxiv_2607_27961.lpFeasibleSupport`: the LP feasible support set `L(f_v)`
  (Definition 3.2, ).
- `Papers.arxiv_2607_27961.signBit`, `delta`, `edgeSignSum`, `cubicPotential`: the `±1` sign
  representation `α̂`, discrepancy `Δ(α) = 2 wt(α) - r`, edge sign sums `p_{v,e}(λ)`, and cubic
  potential `Ψ_v(λ) = ∑_{e ∈ E(v)} p_{v,e}(λ)^3` (Section 4).
- `Papers.arxiv_2607_27961.R56`, `f56`: the arity-56 support-5 EO signature `f_56` from
  Section 1 and Lemma 4.4.

## Main results

- `ttIndicator_inPolytope` (Lemma 3.1, ): every effective truth-table
  indicator `λ^σ` lies in `P(Ω)`.
- `isCompact_polytope`, `mem_lpFeasibleSupport_iff_sSup_pos`: compactness of `P(Ω)` and exact
  equivalence between `max_{λ ∈ P(Ω)} λ_{v, α} > 0` and existential LP feasibility.
- `locallyEffectiveSupport_subset_lpFeasibleSupport`, `lpFeasibleSupport_subset_support`
  (Lemma 3.3, ): `E(f_v) ⊆ L(f_v) ⊆ S(f_v)`.
- `cubicPotential_eq_sum_delta`, `cubicPotential_nonneg_of_up`, `cubicPotential_nonpos_of_down`
  (Lemma 4.1, ).
- `cubicPotential_eq_zero`, `cubicTerm_eq_zero` (Corollary 4.2, ).
- `xor3_mem_support_of_mem_lpFeasibleSupport` (Lemma 4.3, ).
- `f56_isEOSignature`, `f56_isUpPolXor3`, `f56_not_isPolXor3`, `card_lpFeasibleSupport_f56_le_two`,
  `isAffineSet_lpFeasibleSupport_f56` (Section 1 & Lemma 4.4).
- `isAffineSet_lpFeasibleSupport` (Theorem 3.4 / Theorem 4.5, ):
  under `Pol^↑(⊕_3)` or `Pol^↓(⊕_3)`, `L(f_v)` is an affine linear subspace for every `v ∈ V`.
-/

public section

namespace Papers.arxiv_2607_27961

open Finset

/-! ### 1. Linear System `L(Ω)`, Polytope `P(Ω)`, and `L(f_v)` (Section 3) -/

section LinearSystem

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Feasibility predicate for the linear system `L(Ω)` (eq. ):
variables `λ_{v, α} ≥ 0` supported on `α ∈ S(f_v)`, satisfying the vertex normalization
constraints `∑_{α ∈ S(f_v)} λ_{v, α} = 1` and the edge consistency constraints
`∑_{α ∈ S(f_u)} α(e) λ_{u, α} + ∑_{α ∈ S(f_v)} α(e) λ_{v, α} = 1`. -/
structure InPolytope (Ω : SignatureGrid V E)
    (lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ) : Prop where
  /-- Nonnegativity `λ_{v, α} ≥ 0`. -/
  nonneg : ∀ (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2), 0 ≤ lam v α
  /-- Coordinates outside `S(f_v)` are fixed to `0`. -/
  support_only : ∀ (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2),
    α ∉ Function.support (Ω.sig v) → lam v α = 0
  /-- Vertex constraints: `∑_{α ∈ S(f_v)} λ_{v, α} = 1`. -/
  vertex_sum : ∀ v : V, ∑ α ∈ supportFinset (Ω.sig v), lam v α = 1
  /-- Edge constraints: `∑ α(e_0) λ_{u, α} + ∑ α(e_1) λ_{v, α} = 1`. -/
  edge_sum : ∀ e : E,
    let h₀ := Ω.halfEdgeEquiv (e, 0)
    let h₁ := Ω.halfEdgeEquiv (e, 1)
    (∑ α ∈ supportFinset (Ω.sig h₀.1), ((α h₀.2).val : ℝ) * lam h₀.1 α) +
      (∑ α ∈ supportFinset (Ω.sig h₁.1), ((α h₁.2).val : ℝ) * lam h₁.1 α) = 1

/-- The feasible polytope `P(Ω)` of the linear system `L(Ω)`. -/
def polytope (Ω : SignatureGrid V E) :
    Set ((v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ) :=
  {lam | InPolytope Ω lam}

theorem mem_polytope_iff {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} :
    lam ∈ polytope Ω ↔ InPolytope Ω lam := by rfl

theorem InPolytope.le_one {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (h : InPolytope Ω lam)
    (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2) : lam v α ≤ 1 := by
  by_cases hmem : α ∈ Function.support (Ω.sig v)
  · have hmem' : α ∈ supportFinset (Ω.sig v) := mem_supportFinset.mpr hmem
    calc
      lam v α ≤ ∑ β ∈ supportFinset (Ω.sig v), lam v β :=
        Finset.single_le_sum (fun β _ ↦ h.nonneg v β) hmem'
      _ = 1 := h.vertex_sum v
  · rw [h.support_only v α hmem]
    norm_num

/-- The feasible polytope `P(Ω)` is closed under convex combinations of three points. -/
theorem InPolytope.avg3 {Ω : SignatureGrid V E}
    {lam₁ lam₂ lam₃ : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ}
    (h₁ : InPolytope Ω lam₁) (h₂ : InPolytope Ω lam₂) (h₃ : InPolytope Ω lam₃) :
    InPolytope Ω (fun v α ↦ (lam₁ v α + lam₂ v α + lam₃ v α) / 3) where
  nonneg := fun v α ↦ by
    have a := h₁.nonneg v α
    have b := h₂.nonneg v α
    have c := h₃.nonneg v α
    linarith
  support_only := fun v α hα ↦ by
    rw [h₁.support_only v α hα, h₂.support_only v α hα, h₃.support_only v α hα]
    ring
  vertex_sum := fun v ↦ by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, h₁.vertex_sum v, h₂.vertex_sum v,
      h₃.vertex_sum v]
    norm_num
  edge_sum := fun e ↦ by
    dsimp only
    have he1 := h₁.edge_sum e
    have he2 := h₂.edge_sum e
    have he3 := h₃.edge_sum e
    dsimp only at he1 he2 he3
    have hsplit : ∀ (u : V) (i : Fin (2 * Ω.halfArity u)),
        ∑ α ∈ supportFinset (Ω.sig u),
            ((α i).val : ℝ) * ((lam₁ u α + lam₂ u α + lam₃ u α) / 3) =
          ((∑ α ∈ supportFinset (Ω.sig u), ((α i).val : ℝ) * lam₁ u α) +
            (∑ α ∈ supportFinset (Ω.sig u), ((α i).val : ℝ) * lam₂ u α) +
            (∑ α ∈ supportFinset (Ω.sig u), ((α i).val : ℝ) * lam₃ u α)) / 3 := fun u i ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hsplit, hsplit]
    linarith

/-- The polytope `P(Ω)` is compact in the product topology on
`∀ v, (Fin (2 * d_v) → ZMod 2) → ℝ`. -/
theorem isCompact_polytope (Ω : SignatureGrid V E) : IsCompact (polytope Ω) := by
  let box : Set ((v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ) :=
    Set.univ.pi fun v ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : polytope Ω ⊆ box := fun lam hlam v _ α _ ↦ ⟨hlam.nonneg v α, hlam.le_one v α⟩
  have hclosed : IsClosed (polytope Ω) := by
    have hEq : polytope Ω =
        (⋂ (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2),
          {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ | 0 ≤ lam v α}) ∩
        (⋂ (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2)
          (_ : α ∉ Function.support (Ω.sig v)),
          {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ | lam v α = 0}) ∩
        (⋂ v : V,
          {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ |
            ∑ α ∈ supportFinset (Ω.sig v), lam v α = 1}) ∩
        (⋂ e : E,
          let h₀ := Ω.halfEdgeEquiv (e, 0)
          let h₁ := Ω.halfEdgeEquiv (e, 1)
          {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ |
            (∑ α ∈ supportFinset (Ω.sig h₀.1), ((α h₀.2).val : ℝ) * lam h₀.1 α) +
            (∑ α ∈ supportFinset (Ω.sig h₁.1), ((α h₁.2).val : ℝ) * lam h₁.1 α) = 1}) := by
      ext lam
      simp only [polytope, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨⟨h.nonneg, h.support_only⟩, h.vertex_sum⟩, h.edge_sum⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]
    have heval : ∀ (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2),
        Continuous (fun lam : (w : V) → (Fin (2 * Ω.halfArity w) → ZMod 2) → ℝ ↦ lam v α) :=
      fun v α ↦ (continuous_apply α).comp (continuous_apply v)
    have hcontSum {ι : Type} (s : Finset ι)
        (g : ι → ((w : V) → (Fin (2 * Ω.halfArity w) → ZMod 2) → ℝ) → ℝ)
        (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hstep : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
          ext x; exact Finset.sum_insert ha
        rw [hstep]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    refine (((isClosed_iInter fun v ↦ isClosed_iInter fun α ↦
      isClosed_le continuous_const (heval v α)).inter
      (isClosed_iInter fun v ↦ isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦
        isClosed_eq (heval v α) continuous_const)).inter
      (isClosed_iInter fun v ↦ isClosed_eq
        (hcontSum (supportFinset (Ω.sig v)) (fun α lam ↦ lam v α) fun α _ ↦ heval v α)
        continuous_const)).inter
      (isClosed_iInter fun e ↦ by
        let h₀ := Ω.halfEdgeEquiv (e, 0)
        let h₁ := Ω.halfEdgeEquiv (e, 1)
        have hc0 : Continuous
            (fun lam : (w : V) → (Fin (2 * Ω.halfArity w) → ZMod 2) → ℝ ↦
              ∑ α ∈ supportFinset (Ω.sig h₀.1), ((α h₀.2).val : ℝ) * lam h₀.1 α) :=
          hcontSum (supportFinset (Ω.sig h₀.1))
            (fun α lam ↦ ((α h₀.2).val : ℝ) * lam h₀.1 α)
            (fun α _ ↦ continuous_const.mul (heval h₀.1 α))
        have hc1 : Continuous
            (fun lam : (w : V) → (Fin (2 * Ω.halfArity w) → ZMod 2) → ℝ ↦
              ∑ α ∈ supportFinset (Ω.sig h₁.1), ((α h₁.2).val : ℝ) * lam h₁.1 α) :=
          hcontSum (supportFinset (Ω.sig h₁.1))
            (fun α lam ↦ ((α h₁.2).val : ℝ) * lam h₁.1 α)
            (fun α _ ↦ continuous_const.mul (heval h₁.1 α))
        exact isClosed_eq (hc0.add hc1) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Lemma 3.1**: the effective truth-table indicator vector
`λ^σ` of any effective Eulerian orientation `σ` lies in `P(Ω)`. -/
theorem ttIndicator_inPolytope (Ω : SignatureGrid V E) {σ : E → ZMod 2}
    (hσ : Ω.IsEffectiveOrientation σ) : InPolytope Ω (Ω.ttIndicator σ) := by
  have hsupp : ∀ v : V, Ω.restrictAt σ v ∈ supportFinset (Ω.sig v) := fun v ↦
    mem_supportFinset.mpr ((Ω.isEffectiveOrientation_iff_forall_mem_support σ).mp hσ v)
  refine
    { nonneg := fun v α ↦ Ω.ttIndicator_nonneg σ v α
      support_only := fun v α hα ↦ by
        rw [SignatureGrid.ttIndicator_eq_ite]
        have hne : Ω.restrictAt σ v ≠ α := fun heq ↦
          hα (heq ▸ mem_supportFinset.mp (hsupp v))
        exact ite_eq_right hne
      vertex_sum := fun v ↦ by
        simp_rw [SignatureGrid.ttIndicator_eq_ite]
        rw [Finset.sum_ite_eq (supportFinset (Ω.sig v)) (Ω.restrictAt σ v) (fun _ ↦ (1 : ℝ)),
          ite_eq_left (hsupp v)]
      edge_sum := fun e ↦ by
        dsimp only
        have hterm : ∀ (u : V) (i : Fin (2 * Ω.halfArity u)),
            ∑ α ∈ supportFinset (Ω.sig u), ((α i).val : ℝ) * Ω.ttIndicator σ u α =
              ((Ω.restrictAt σ u i).val : ℝ) := fun u i ↦ by
          simp_rw [SignatureGrid.ttIndicator_eq_ite, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq (supportFinset (Ω.sig u)) (Ω.restrictAt σ u)
            (fun α ↦ ((α i).val : ℝ)), ite_eq_left (hsupp u)]
        rw [hterm, hterm, Ω.restrictAt_halfEdgeEquiv_zero, Ω.restrictAt_halfEdgeEquiv_one]
        exact_mod_cast zmod2_val_add_add_one (σ e) }

/-- **Definition 3.2**: the LP feasible support set
`L(f_v)` consists of all `α ∈ S(f_v)` for which there exists `λ ∈ P(Ω)` with `λ_{v, α} > 0`
(equivalently `max_{λ ∈ P(Ω)} λ_{v, α} > 0`, proved in `mem_lpFeasibleSupport_iff_sSup_pos`). -/
def lpFeasibleSupport (Ω : SignatureGrid V E) (v : V) :
    Set (Fin (2 * Ω.halfArity v) → ZMod 2) :=
  {α | α ∈ Function.support (Ω.sig v) ∧ ∃ lam, InPolytope Ω lam ∧ 0 < lam v α}

theorem mem_lpFeasibleSupport_iff {Ω : SignatureGrid V E} {v : V}
    {α : Fin (2 * Ω.halfArity v) → ZMod 2} :
    α ∈ lpFeasibleSupport Ω v ↔
      α ∈ Function.support (Ω.sig v) ∧ ∃ lam, InPolytope Ω lam ∧ 0 < lam v α := by rfl

/-- When `P(Ω)` is nonempty, every coordinate `λ_{v, α}` attains its maximum on `P(Ω)`. -/
theorem exists_isMaxOn_polytope (Ω : SignatureGrid V E) (hne : (polytope Ω).Nonempty)
    (v : V) (α : Fin (2 * Ω.halfArity v) → ZMod 2) :
    ∃ lam₀ ∈ polytope Ω, IsMaxOn (fun lam ↦ lam v α) (polytope Ω) lam₀ :=
  (isCompact_polytope Ω).exists_isMaxOn hne
    ((continuous_apply α).comp (continuous_apply v)).continuousOn

/-- Exact equivalence with Definition 3.2's supremum/maximum formulation
`α ∈ L(f_v) ↔ α ∈ S(f_v) ∧ max_{λ ∈ P(Ω)} λ_{v, α} > 0`. -/
theorem mem_lpFeasibleSupport_iff_sSup_pos (Ω : SignatureGrid V E) (v : V)
    (α : Fin (2 * Ω.halfArity v) → ZMod 2) :
    α ∈ lpFeasibleSupport Ω v ↔
      α ∈ Function.support (Ω.sig v) ∧
        0 < sSup ((fun lam ↦ lam v α) '' polytope Ω) := by
  constructor
  · rintro ⟨hα, lam, hlam, hpos⟩
    refine ⟨hα, lt_of_lt_of_le hpos ?_⟩
    have hbdd : BddAbove ((fun x ↦ x v α) '' polytope Ω) :=
      ⟨1, fun y hy ↦ by rcases hy with ⟨x, hx, rfl⟩; exact hx.le_one v α⟩
    exact le_csSup hbdd ⟨lam, hlam, rfl⟩
  · rintro ⟨hα, hsup⟩
    have hne_img : ((fun lam ↦ lam v α) '' polytope Ω).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hsup
      exact lt_irrefl 0 hsup
    obtain ⟨lam₀, hlam₀, hmax⟩ :=
      exists_isMaxOn_polytope Ω (Set.image_nonempty.mp hne_img) v α
    have hsup_eq : sSup ((fun lam ↦ lam v α) '' polytope Ω) = lam₀ v α :=
      IsGreatest.csSup_eq ⟨⟨lam₀, hlam₀, rfl⟩, fun y hy ↦ by
        rcases hy with ⟨x, hx, rfl⟩; exact hmax hx⟩
    rw [hsup_eq] at hsup
    exact ⟨hα, lam₀, hlam₀, hsup⟩

/-- **Lemma 3.3** (, first inclusion): `E(f_v) ⊆ L(f_v)`. -/
theorem locallyEffectiveSupport_subset_lpFeasibleSupport (Ω : SignatureGrid V E) (v : V) :
    Ω.locallyEffectiveSupport v ⊆ lpFeasibleSupport Ω v := by
  intro α hα
  obtain ⟨σ, hσ, rfl⟩ := (Ω.mem_locallyEffectiveSupport_iff v).mp hα
  refine ⟨(Ω.isEffectiveOrientation_iff_forall_mem_support σ).mp hσ v,
    Ω.ttIndicator σ, ttIndicator_inPolytope Ω hσ, ?_⟩
  rw [SignatureGrid.ttIndicator_eq_ite, ite_eq_left rfl]
  norm_num

/-- **Lemma 3.3** (, second inclusion): `L(f_v) ⊆ S(f_v)`. -/
theorem lpFeasibleSupport_subset_support (Ω : SignatureGrid V E) (v : V) :
    lpFeasibleSupport Ω v ⊆ Function.support (Ω.sig v) :=
  fun _ h ↦ h.1

end LinearSystem

/-! ### 2. Sign Representation, Cubic Potential, and Lifting Theorem (Section 4) -/

/-- The `±1` sign representation `α̂_i = 2 α_i - 1 ∈ {-1, 1}` of a bit `α_i ∈ ZMod 2`. -/
def signBit (x : ZMod 2) : ℝ :=
  2 * (x.val : ℝ) - 1

/-- Ternary XOR corresponds to bitwise multiplication in the `±1` sign representation:
`signBit (a + b + c) = signBit a * signBit b * signBit c`. -/
theorem signBit_xor3 (a b c : ZMod 2) :
    signBit (a + b + c) = signBit a * signBit b * signBit c := by
  have h1val : (1 : ZMod 2).val = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
    simp [signBit, h1val, h11] <;> norm_num

/-- The discrepancy `Δ(α) = ∑_{i=1}^r α̂_i = 2 wt(α) - r` (Section 4, L724). -/
def delta {r : ℕ} (α : Fin r → ZMod 2) : ℝ :=
  ∑ i : Fin r, signBit (α i)

/-- `Δ(α) = 2 wt(α) - r`. -/
theorem delta_eq_two_mul_wt_sub {r : ℕ} (α : Fin r → ZMod 2) :
    delta α = 2 * (hammingWeight α : ℝ) - (r : ℝ) := by
  unfold delta signBit
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hammingWeight_eq_sum_val, Nat.cast_sum]

theorem delta_eq_zero_iff {d : ℕ} (α : Fin (2 * d) → ZMod 2) :
    delta α = 0 ↔ α ∈ hwEq d := by
  rw [delta_eq_two_mul_wt_sub, mem_hwEq_iff]
  push_cast
  constructor <;> intro h
  · have hcast : (hammingWeight α : ℝ) = (d : ℝ) := by linarith
    exact_mod_cast hcast
  · rw [h]; ring

theorem delta_pos_iff {d : ℕ} (α : Fin (2 * d) → ZMod 2) :
    0 < delta α ↔ α ∈ hwGt d := by
  rw [delta_eq_two_mul_wt_sub, mem_hwGt_iff]
  push_cast
  constructor <;> intro h
  · have hcast : (d : ℝ) < (hammingWeight α : ℝ) := by linarith
    exact_mod_cast hcast
  · have hcast : (d : ℝ) < (hammingWeight α : ℝ) := Nat.cast_lt.mpr h
    linarith

theorem delta_neg_iff {d : ℕ} (α : Fin (2 * d) → ZMod 2) :
    delta α < 0 ↔ α ∈ hwLt d := by
  rw [delta_eq_two_mul_wt_sub, mem_hwLt_iff]
  push_cast
  constructor <;> intro h
  · have hcast : (hammingWeight α : ℝ) < (d : ℝ) := by linarith
    exact_mod_cast hcast
  · have hcast : (hammingWeight α : ℝ) < (d : ℝ) := Nat.cast_lt.mpr h
    linarith

/-- Bridge identity (Section 4, L732): `Δ(α ⊕ β ⊕ γ) = ∑_i α̂_i β̂_i γ̂_i`. -/
theorem delta_xor3 {r : ℕ} (α β γ : Fin r → ZMod 2) :
    delta (α + β + γ) = ∑ i : Fin r, signBit (α i) * signBit (β i) * signBit (γ i) := by
  unfold delta
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact signBit_xor3 (α i) (β i) (γ i)

section CubicProof

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Signed edge-port average `p_{v, i}(λ) = ∑_{α ∈ S(f_v)} α̂_i λ_{v, α}` (Section 4, L750). -/
noncomputable def edgeSignSum (Ω : SignatureGrid V E)
    (lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ)
    (v : V) (i : Fin (2 * Ω.halfArity v)) : ℝ :=
  ∑ α ∈ supportFinset (Ω.sig v), signBit (α i) * lam v α

/-- Reformulated edge constraint (eqs.  and
): `p_{u, e}(λ) + p_{v, e}(λ) = 0`. -/
theorem edgeSignSum_add_eq_zero {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam) (e : E) :
    let h₀ := Ω.halfEdgeEquiv (e, 0)
    let h₁ := Ω.halfEdgeEquiv (e, 1)
    edgeSignSum Ω lam h₀.1 h₀.2 + edgeSignSum Ω lam h₁.1 h₁.2 = 0 := by
  dsimp only
  have hexpand : ∀ (u : V) (i : Fin (2 * Ω.halfArity u)),
      edgeSignSum Ω lam u i =
        2 * (∑ α ∈ supportFinset (Ω.sig u), ((α i).val : ℝ) * lam u α) -
          ∑ α ∈ supportFinset (Ω.sig u), lam u α := fun u i ↦ by
    unfold edgeSignSum signBit
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hexpand, hexpand, hlam.vertex_sum, hlam.vertex_sum]
  have hedge := hlam.edge_sum e
  dsimp only at hedge
  linarith

/-- The vertex cubic potential `Ψ_v(λ) = ∑_{e ∈ E(v)} p_{v, e}(λ)^3` (Section 4, L756). -/
noncomputable def cubicPotential (Ω : SignatureGrid V E)
    (lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ) (v : V) : ℝ :=
  ∑ i : Fin (2 * Ω.halfArity v), (edgeSignSum Ω lam v i) ^ 3

/-- **Lemma 4.1** (, algebraic identity):
`Ψ_v(λ) = ∑_{α, β, γ ∈ S(f_v)} λ_{v, α} λ_{v, β} λ_{v, γ} Δ(α ⊕ β ⊕ γ)`. -/
theorem cubicPotential_eq_sum_delta (Ω : SignatureGrid V E)
    (lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ) (v : V) :
    cubicPotential Ω lam v =
      ∑ α ∈ supportFinset (Ω.sig v), ∑ β ∈ supportFinset (Ω.sig v),
        ∑ γ ∈ supportFinset (Ω.sig v),
          lam v α * lam v β * lam v γ * delta (α + β + γ) := by
  unfold cubicPotential edgeSignSum
  have hcube : ∀ i : Fin (2 * Ω.halfArity v),
      (∑ α ∈ supportFinset (Ω.sig v), signBit (α i) * lam v α) ^ 3 =
        ∑ α ∈ supportFinset (Ω.sig v), ∑ β ∈ supportFinset (Ω.sig v),
          ∑ γ ∈ supportFinset (Ω.sig v),
            lam v α * lam v β * lam v γ * (signBit (α i) * signBit (β i) * signBit (γ i)) := by
    intro i
    rw [pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ by ring
  simp_rw [hcube]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.mul_sum, delta_xor3]

/-- **Lemma 4.1** (, up-polymorphism sign): when `f_v ∈ Pol^↑(⊕_3)`, each
cubic summand is nonnegative. -/
theorem cubicTerm_nonneg_of_up {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (v : V) (hup : IsUpPolXor3 (Ω.sig v))
    {α β γ : Fin (2 * Ω.halfArity v) → ZMod 2}
    (hα : α ∈ supportFinset (Ω.sig v)) (hβ : β ∈ supportFinset (Ω.sig v))
    (hγ : γ ∈ supportFinset (Ω.sig v)) :
    0 ≤ lam v α * lam v β * lam v γ * delta (α + β + γ) := by
  have hΔ : 0 ≤ delta (α + β + γ) := by
    rcases (isUpPolXor3_iff.mp hup) α (mem_supportFinset.mp hα) β (mem_supportFinset.mp hβ)
      γ (mem_supportFinset.mp hγ) with hs | hg
    · exact le_of_eq ((delta_eq_zero_iff _).mpr ((isEOSignature_iff.mp (Ω.isEO v)) hs)).symm
    · exact le_of_lt ((delta_pos_iff _).mpr hg)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hlam.nonneg v α) (hlam.nonneg v β))
    (hlam.nonneg v γ)) hΔ

/-- **Lemma 4.1** (, up-polymorphism potential): `Ψ_v(λ) ≥ 0`. -/
theorem cubicPotential_nonneg_of_up {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (v : V) (hup : IsUpPolXor3 (Ω.sig v)) : 0 ≤ cubicPotential Ω lam v := by
  rw [cubicPotential_eq_sum_delta]
  exact Finset.sum_nonneg fun α hα ↦ Finset.sum_nonneg fun β hβ ↦
    Finset.sum_nonneg fun γ hγ ↦ cubicTerm_nonneg_of_up hlam v hup hα hβ hγ

/-- **Lemma 4.1** (, down-polymorphism sign): when `f_v ∈ Pol^↓(⊕_3)`, each
cubic summand is nonpositive. -/
theorem cubicTerm_nonpos_of_down {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (v : V) (hdown : IsDownPolXor3 (Ω.sig v))
    {α β γ : Fin (2 * Ω.halfArity v) → ZMod 2}
    (hα : α ∈ supportFinset (Ω.sig v)) (hβ : β ∈ supportFinset (Ω.sig v))
    (hγ : γ ∈ supportFinset (Ω.sig v)) :
    lam v α * lam v β * lam v γ * delta (α + β + γ) ≤ 0 := by
  have hΔ : delta (α + β + γ) ≤ 0 := by
    rcases (isDownPolXor3_iff.mp hdown) α (mem_supportFinset.mp hα) β (mem_supportFinset.mp hβ)
      γ (mem_supportFinset.mp hγ) with hs | hl
    · exact le_of_eq ((delta_eq_zero_iff _).mpr ((isEOSignature_iff.mp (Ω.isEO v)) hs))
    · exact le_of_lt ((delta_neg_iff _).mpr hl)
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (hlam.nonneg v α) (hlam.nonneg v β)) (hlam.nonneg v γ)) hΔ

/-- **Lemma 4.1** (, down-polymorphism potential): `Ψ_v(λ) ≤ 0`. -/
theorem cubicPotential_nonpos_of_down {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (v : V) (hdown : IsDownPolXor3 (Ω.sig v)) : cubicPotential Ω lam v ≤ 0 := by
  rw [cubicPotential_eq_sum_delta]
  exact Finset.sum_nonpos fun α hα ↦ Finset.sum_nonpos fun β hβ ↦
    Finset.sum_nonpos fun γ hγ ↦ cubicTerm_nonpos_of_down hlam v hdown hα hβ hγ

/-- Global cubic cancellation: `∑_{v ∈ V} Ψ_v(λ) = 0` for every `λ ∈ P(Ω)`. -/
theorem sum_cubicPotential_eq_zero {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam) :
    ∑ v : V, cubicPotential Ω lam v = 0 := by
  have h1 :
      ∑ v : V, cubicPotential Ω lam v =
        ∑ h : Σ v : V, Fin (2 * Ω.halfArity v), (edgeSignSum Ω lam h.1 h.2) ^ 3 :=
    (Fintype.sum_sigma fun h : Σ v : V, Fin (2 * Ω.halfArity v) ↦
      (edgeSignSum Ω lam h.1 h.2) ^ 3).symm
  rw [h1]
  have h2 := Fintype.sum_equiv Ω.halfEdgeEquiv
    (fun p : E × Fin 2 ↦
      (edgeSignSum Ω lam (Ω.halfEdgeEquiv p).1 (Ω.halfEdgeEquiv p).2) ^ 3)
    (fun h : Σ v : V, Fin (2 * Ω.halfArity v) ↦ (edgeSignSum Ω lam h.1 h.2) ^ 3)
    (fun _ ↦ rfl)
  rw [← h2, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Fin.sum_univ_two]
  have hlin := edgeSignSum_add_eq_zero hlam e
  dsimp only at hlin
  have hneg : edgeSignSum Ω lam (Ω.halfEdgeEquiv (e, 1)).1 (Ω.halfEdgeEquiv (e, 1)).2 =
      -(edgeSignSum Ω lam (Ω.halfEdgeEquiv (e, 0)).1 (Ω.halfEdgeEquiv (e, 0)).2) := by
    linarith
  rw [hneg]
  ring

/-- **Corollary 4.2** (, potential part): if `F ⊆ Pol^↑(⊕_3)` or
`F ⊆ Pol^↓(⊕_3)`, then `Ψ_v(λ) = 0` for every `λ ∈ P(Ω)` and `v ∈ V`. -/
theorem cubicPotential_eq_zero {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (hpol : (∀ v : V, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : V, IsDownPolXor3 (Ω.sig v)))
    (v : V) : cubicPotential Ω lam v = 0 := by
  have hsum := sum_cubicPotential_eq_zero hlam
  rcases hpol with hup | hdown
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      cubicPotential_nonneg_of_up hlam w (hup w)).mp hsum v (Finset.mem_univ v)
  · have hsum' : ∑ w : V, -(cubicPotential Ω lam w) = 0 := by
      rw [Finset.sum_neg_distrib, hsum, neg_zero]
    have hneg := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      neg_nonneg.mpr (cubicPotential_nonpos_of_down hlam w (hdown w))).mp
        hsum' v (Finset.mem_univ v)
    linarith

/-- **Corollary 4.2** (, termwise part): if `F ⊆ Pol^↑(⊕_3)` or
`F ⊆ Pol^↓(⊕_3)`, then `λ_{v, α} λ_{v, β} λ_{v, γ} Δ(α ⊕ β ⊕ γ) = 0` for all `v ∈ V` and
`α, β, γ ∈ S(f_v)`. -/
theorem cubicTerm_eq_zero {Ω : SignatureGrid V E}
    {lam : (v : V) → (Fin (2 * Ω.halfArity v) → ZMod 2) → ℝ} (hlam : InPolytope Ω lam)
    (hpol : (∀ v : V, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : V, IsDownPolXor3 (Ω.sig v)))
    (v : V) {α β γ : Fin (2 * Ω.halfArity v) → ZMod 2}
    (hα : α ∈ supportFinset (Ω.sig v)) (hβ : β ∈ supportFinset (Ω.sig v))
    (hγ : γ ∈ supportFinset (Ω.sig v)) :
    lam v α * lam v β * lam v γ * delta (α + β + γ) = 0 := by
  have hΨ := cubicPotential_eq_zero hlam hpol v
  rw [cubicPotential_eq_sum_delta] at hΨ
  rcases hpol with hup | hdown
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      Finset.sum_nonneg fun b hb ↦ Finset.sum_nonneg fun c hc ↦
        cubicTerm_nonneg_of_up hlam v (hup v) ha hb hc).mp hΨ α hα
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
      Finset.sum_nonneg fun c hc ↦
        cubicTerm_nonneg_of_up hlam v (hup v) hα hb hc).mp h1 β hβ
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦
      cubicTerm_nonneg_of_up hlam v (hup v) hα hβ hc).mp h2 γ hγ
  · have hΨ' :
        ∑ a ∈ supportFinset (Ω.sig v), ∑ b ∈ supportFinset (Ω.sig v),
          ∑ c ∈ supportFinset (Ω.sig v),
            -(lam v a * lam v b * lam v c * delta (a + b + c)) = 0 := by
      simp_rw [Finset.sum_neg_distrib, hΨ, neg_zero]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      Finset.sum_nonneg fun b hb ↦ Finset.sum_nonneg fun c hc ↦
        neg_nonneg.mpr (cubicTerm_nonpos_of_down hlam v (hdown v) ha hb hc)).mp hΨ' α hα
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
      Finset.sum_nonneg fun c hc ↦
        neg_nonneg.mpr (cubicTerm_nonpos_of_down hlam v (hdown v) hα hb hc)).mp h1 β hβ
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc ↦
      neg_nonneg.mpr (cubicTerm_nonpos_of_down hlam v (hdown v) hα hβ hc)).mp h2 γ hγ
    linarith

/-- **Lemma 4.3**: if `F ⊆ Pol^↑(⊕_3)` or `F ⊆ Pol^↓(⊕_3)`, then
for all `α, β, γ ∈ L(f_v)`, `α ⊕ β ⊕ γ ∈ S(f_v)`. -/
theorem xor3_mem_support_of_mem_lpFeasibleSupport (Ω : SignatureGrid V E)
    (hpol : (∀ v : V, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : V, IsDownPolXor3 (Ω.sig v)))
    (v : V) {α β γ : Fin (2 * Ω.halfArity v) → ZMod 2}
    (hα : α ∈ lpFeasibleSupport Ω v) (hβ : β ∈ lpFeasibleSupport Ω v)
    (hγ : γ ∈ lpFeasibleSupport Ω v) :
    α + β + γ ∈ Function.support (Ω.sig v) := by
  obtain ⟨hαs, lam₁, hlam₁, hpos₁⟩ := hα
  obtain ⟨hβs, lam₂, hlam₂, hpos₂⟩ := hβ
  obtain ⟨hγs, lam₃, hlam₃, hpos₃⟩ := hγ
  let lamStar := fun w δ ↦ (lam₁ w δ + lam₂ w δ + lam₃ w δ) / 3
  have hstar : InPolytope Ω lamStar := hlam₁.avg3 hlam₂ hlam₃
  have hp1 : 0 < lamStar v α := by
    have b := hlam₂.nonneg v α; have c := hlam₃.nonneg v α; dsimp [lamStar]; linarith
  have hp2 : 0 < lamStar v β := by
    have a := hlam₁.nonneg v β; have c := hlam₃.nonneg v β; dsimp [lamStar]; linarith
  have hp3 : 0 < lamStar v γ := by
    have a := hlam₁.nonneg v γ; have b := hlam₂.nonneg v γ; dsimp [lamStar]; linarith
  have hzero := cubicTerm_eq_zero hstar hpol v (mem_supportFinset.mpr hαs)
    (mem_supportFinset.mpr hβs) (mem_supportFinset.mpr hγs)
  have hprod_pos : 0 < lamStar v α * lamStar v β * lamStar v γ := by positivity
  have hΔ0 : delta (α + β + γ) = 0 := (mul_eq_zero.mp hzero).resolve_left hprod_pos.ne'
  rcases hpol with hup | hdown
  · rcases (isUpPolXor3_iff.mp (hup v)) α hαs β hβs γ hγs with hs | hg
    · exact hs
    · exact absurd ((delta_pos_iff _).mpr hg) (by linarith)
  · rcases (isDownPolXor3_iff.mp (hdown v)) α hαs β hβs γ hγs with hs | hl
    · exact hs
    · exact absurd ((delta_neg_iff _).mpr hl) (by linarith)

/-- **Theorem 3.4 / Theorem 4.5**: if `F ⊆ Pol^↑(⊕_3)` or
`F ⊆ Pol^↓(⊕_3)`, then for every `v ∈ V`, the LP feasible support set `L(f_v)` is an affine
linear subspace over `ZMod 2`. -/
theorem isAffineSet_lpFeasibleSupport (Ω : SignatureGrid V E)
    (hpol : (∀ v : V, IsUpPolXor3 (Ω.sig v)) ∨ (∀ v : V, IsDownPolXor3 (Ω.sig v)))
    (v : V) : IsAffineSet (lpFeasibleSupport Ω v) := by
  classical
  rw [isAffineSet_iff_xor3_closed]
  intro α hα β hβ γ hγ
  have hδs : α + β + γ ∈ Function.support (Ω.sig v) :=
    xor3_mem_support_of_mem_lpFeasibleSupport Ω hpol v hα hβ hγ
  obtain ⟨hαs, lam₁, hlam₁, hpos₁⟩ := hα
  obtain ⟨hβs, lam₂, hlam₂, hpos₂⟩ := hβ
  obtain ⟨hγs, lam₃, hlam₃, hpos₃⟩ := hγ
  let lamStar := fun w ζ ↦ (lam₁ w ζ + lam₂ w ζ + lam₃ w ζ) / 3
  have hstar : InPolytope Ω lamStar := hlam₁.avg3 hlam₂ hlam₃
  -- Cubic convolution vector `μ_{w, ζ} = ∑_{α'+β'+γ'=ζ} λ*_{w,α'} λ*_{w,β'} λ*_{w,γ'}`.
  let mu : (w : V) → (Fin (2 * Ω.halfArity w) → ZMod 2) → ℝ := fun w ζ ↦
    if ζ ∈ supportFinset (Ω.sig w) then
      ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
        ∑ c ∈ supportFinset (Ω.sig w),
          if a + b + c = ζ then lamStar w a * lamStar w b * lamStar w c else 0
    else 0
  -- Any triple whose XOR falls outside `S(f_w)` has zero product `λ*_{w,a} λ*_{w,b} λ*_{w,c} = 0`.
  have hvanish : ∀ (w : V) (a b c : Fin (2 * Ω.halfArity w) → ZMod 2),
      a ∈ supportFinset (Ω.sig w) → b ∈ supportFinset (Ω.sig w) → c ∈ supportFinset (Ω.sig w) →
      a + b + c ∉ supportFinset (Ω.sig w) → lamStar w a * lamStar w b * lamStar w c = 0 := by
    intro w a b c ha hb hc hnot
    have hzero := cubicTerm_eq_zero hstar hpol w ha hb hc
    have hΔne : delta (a + b + c) ≠ 0 := by
      rcases hpol with hup | hdown
      · rcases (isUpPolXor3_iff.mp (hup w)) a (mem_supportFinset.mp ha) b (mem_supportFinset.mp hb)
          c (mem_supportFinset.mp hc) with hs | hg
        · exact absurd (mem_supportFinset.mpr hs) hnot
        · exact ((delta_pos_iff _).mpr hg).ne'
      · rcases (isDownPolXor3_iff.mp (hdown w)) a (mem_supportFinset.mp ha)
          b (mem_supportFinset.mp hb) c (mem_supportFinset.mp hc) with hs | hl
        · exact absurd (mem_supportFinset.mpr hs) hnot
        · exact ((delta_neg_iff _).mpr hl).ne
    exact (mul_eq_zero.mp hzero).resolve_right hΔne
  -- Step 1: vertex constraints for `μ`.
  have hmu_vtx : ∀ w : V, ∑ ζ ∈ supportFinset (Ω.sig w), mu w ζ = 1 := by
    intro w
    have h1 :
        ∑ ζ ∈ supportFinset (Ω.sig w), mu w ζ =
          ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w),
              ∑ ζ ∈ supportFinset (Ω.sig w),
                if a + b + c = ζ then lamStar w a * lamStar w b * lamStar w c else 0 := by
      have hsimp :
          ∑ ζ ∈ supportFinset (Ω.sig w), mu w ζ =
            ∑ ζ ∈ supportFinset (Ω.sig w),
              ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
                ∑ c ∈ supportFinset (Ω.sig w),
                  if a + b + c = ζ then lamStar w a * lamStar w b * lamStar w c else 0 :=
        Finset.sum_congr rfl fun ζ hζ ↦ ite_eq_left hζ
      rw [hsimp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    rw [h1]
    have h2 :
        ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w),
              ∑ ζ ∈ supportFinset (Ω.sig w),
                (if a + b + c = ζ then lamStar w a * lamStar w b * lamStar w c else 0) =
          ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w), lamStar w a * lamStar w b * lamStar w c := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
        Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rfl
      · exact (hvanish w a b c ha hb hc hmem).symm
    rw [h2]
    have hsum1 : ∑ c ∈ supportFinset (Ω.sig w), lamStar w c = 1 := hstar.vertex_sum w
    calc
      ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
          ∑ c ∈ supportFinset (Ω.sig w), lamStar w a * lamStar w b * lamStar w c
        = ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            lamStar w a * lamStar w b * (∑ c ∈ supportFinset (Ω.sig w), lamStar w c) := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            lamStar w a * lamStar w b := by
            simp_rw [hsum1, mul_one]
      _ = ∑ a ∈ supportFinset (Ω.sig w),
            lamStar w a * (∑ b ∈ supportFinset (Ω.sig w), lamStar w b) := by
            simp_rw [← Finset.mul_sum]
      _ = 1 := by
            simp_rw [hsum1, mul_one, hsum1]
  -- Step 2: edge sign sums satisfy `p_{w, i}(μ) = p_{w, i}(λ*)^3`.
  have hmu_sign : ∀ (w : V) (i : Fin (2 * Ω.halfArity w)),
      edgeSignSum Ω mu w i = (edgeSignSum Ω lamStar w i) ^ 3 := by
    intro w i
    unfold edgeSignSum
    have h1 :
        ∑ ζ ∈ supportFinset (Ω.sig w), signBit (ζ i) * mu w ζ =
          ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w),
              ∑ ζ ∈ supportFinset (Ω.sig w),
                if a + b + c = ζ then
                  signBit (ζ i) * (lamStar w a * lamStar w b * lamStar w c)
                else 0 := by
      have hsimp :
          ∑ ζ ∈ supportFinset (Ω.sig w), signBit (ζ i) * mu w ζ =
            ∑ ζ ∈ supportFinset (Ω.sig w),
              ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
                ∑ c ∈ supportFinset (Ω.sig w),
                  if a + b + c = ζ then
                    signBit (ζ i) * (lamStar w a * lamStar w b * lamStar w c)
                  else 0 := by
        refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
        simp only [mu, ite_eq_left hζ, Finset.mul_sum, mul_ite, mul_zero]
      rw [hsimp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
    rw [h1]
    have h2 :
        ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w),
              ∑ ζ ∈ supportFinset (Ω.sig w),
                (if a + b + c = ζ then
                  signBit (ζ i) * (lamStar w a * lamStar w b * lamStar w c) else 0) =
          ∑ a ∈ supportFinset (Ω.sig w), ∑ b ∈ supportFinset (Ω.sig w),
            ∑ c ∈ supportFinset (Ω.sig w),
              signBit (a i) * signBit (b i) * signBit (c i) *
                (lamStar w a * lamStar w b * lamStar w c) := by
      refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
        Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.sum_ite_eq]
      split_ifs with hmem
      · rw [show (a + b + c) i = a i + b i + c i from rfl, signBit_xor3]
      · rw [hvanish w a b c ha hb hc hmem, mul_zero]
    rw [h2, pow_three]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  -- Step 3: `μ ∈ P(Ω)`.
  have hmu_poly : InPolytope Ω mu :=
    { nonneg := fun w ζ ↦ by
        dsimp only [mu]
        split_ifs
        · exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
            Finset.sum_nonneg fun c _ ↦ by
              split_ifs
              · exact mul_nonneg (mul_nonneg (hstar.nonneg w a) (hstar.nonneg w b))
                  (hstar.nonneg w c)
              · norm_num
        · norm_num
      support_only := fun w ζ hζ ↦ by
        dsimp only [mu]
        exact ite_eq_right (fun h ↦ hζ (mem_supportFinset.mp h))
      vertex_sum := hmu_vtx
      edge_sum := fun e ↦ by
        dsimp only
        have hlin := edgeSignSum_add_eq_zero hstar e
        dsimp only at hlin
        have hcube_zero :
            edgeSignSum Ω mu (Ω.halfEdgeEquiv (e, 0)).1 (Ω.halfEdgeEquiv (e, 0)).2 +
              edgeSignSum Ω mu (Ω.halfEdgeEquiv (e, 1)).1 (Ω.halfEdgeEquiv (e, 1)).2 = 0 := by
          rw [hmu_sign, hmu_sign]
          have hneg :
              edgeSignSum Ω lamStar (Ω.halfEdgeEquiv (e, 1)).1 (Ω.halfEdgeEquiv (e, 1)).2 =
                -(edgeSignSum Ω lamStar (Ω.halfEdgeEquiv (e, 0)).1 (Ω.halfEdgeEquiv (e, 0)).2) := by
            linarith
          rw [hneg]
          ring
        have hexpand : ∀ (u : V) (i : Fin (2 * Ω.halfArity u)),
            edgeSignSum Ω mu u i =
              2 * (∑ ζ ∈ supportFinset (Ω.sig u), ((ζ i).val : ℝ) * mu u ζ) - 1 := fun u i ↦ by
          unfold edgeSignSum signBit
          calc
            ∑ ζ ∈ supportFinset (Ω.sig u), (2 * ((ζ i).val : ℝ) - 1) * mu u ζ
              = ∑ ζ ∈ supportFinset (Ω.sig u), (2 * (((ζ i).val : ℝ) * mu u ζ) - mu u ζ) :=
                  Finset.sum_congr rfl fun ζ _ ↦ by ring
            _ = (∑ ζ ∈ supportFinset (Ω.sig u), 2 * (((ζ i).val : ℝ) * mu u ζ)) -
                  ∑ ζ ∈ supportFinset (Ω.sig u), mu u ζ := Finset.sum_sub_distrib _ _
            _ = 2 * (∑ ζ ∈ supportFinset (Ω.sig u), ((ζ i).val : ℝ) * mu u ζ) - 1 := by
                  rw [← Finset.mul_sum, hmu_vtx u]
        rw [hexpand, hexpand] at hcube_zero
        linarith }
  -- Step 4: `μ_{v, α + β + γ} ≥ λ*_{v, α} λ*_{v, β} λ*_{v, γ} > 0`.
  have hmu_pos : 0 < mu v (α + β + γ) := by
    have hp1 : 0 < lamStar v α := by
      have b := hlam₂.nonneg v α; have c := hlam₃.nonneg v α; dsimp [lamStar]; linarith
    have hp2 : 0 < lamStar v β := by
      have a := hlam₁.nonneg v β; have c := hlam₃.nonneg v β; dsimp [lamStar]; linarith
    have hp3 : 0 < lamStar v γ := by
      have a := hlam₁.nonneg v γ; have b := hlam₂.nonneg v γ; dsimp [lamStar]; linarith
    have hprod_pos : 0 < lamStar v α * lamStar v β * lamStar v γ := by positivity
    have hle : lamStar v α * lamStar v β * lamStar v γ ≤ mu v (α + β + γ) := by
      dsimp only [mu]
      rw [ite_eq_left (mem_supportFinset.mpr hδs)]
      have hterm_nn : ∀ a b c, 0 ≤ if a + b + c = α + β + γ then
          lamStar v a * lamStar v b * lamStar v c else 0 := fun a b c ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (hstar.nonneg v a) (hstar.nonneg v b)) (hstar.nonneg v c)
        · norm_num
      have hstep1 :
          lamStar v α * lamStar v β * lamStar v γ ≤
            ∑ c ∈ supportFinset (Ω.sig v),
              if α + β + c = α + β + γ then lamStar v α * lamStar v β * lamStar v c else 0 := by
        have h := Finset.single_le_sum (fun c _ ↦ hterm_nn α β c) (mem_supportFinset.mpr hγs)
        simpa only [↓reduceIte] using h
      have hstep2 :
          (∑ c ∈ supportFinset (Ω.sig v),
              if α + β + c = α + β + γ then lamStar v α * lamStar v β * lamStar v c else 0) ≤
            ∑ b ∈ supportFinset (Ω.sig v), ∑ c ∈ supportFinset (Ω.sig v),
              if α + b + c = α + β + γ then lamStar v α * lamStar v b * lamStar v c else 0 :=
        Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hterm_nn α b c)
          (mem_supportFinset.mpr hβs)
      have hstep3 :
          (∑ b ∈ supportFinset (Ω.sig v), ∑ c ∈ supportFinset (Ω.sig v),
              if α + b + c = α + β + γ then lamStar v α * lamStar v b * lamStar v c else 0) ≤
            ∑ a ∈ supportFinset (Ω.sig v), ∑ b ∈ supportFinset (Ω.sig v),
              ∑ c ∈ supportFinset (Ω.sig v),
                if a + b + c = α + β + γ then lamStar v a * lamStar v b * lamStar v c else 0 :=
        Finset.single_le_sum
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hterm_nn a b c)
          (mem_supportFinset.mpr hαs)
      exact hstep1.trans (hstep2.trans hstep3)
    exact lt_of_lt_of_le hprod_pos hle
  exact ⟨hδs, mu, hmu_poly, hmu_pos⟩

end CubicProof

/-! ### 3. The Arity-56 Signature `f_56` and Lemma 4.4 (Section 1 & Section 4) -/

/-- The `5 × 1` all-zero block `H_0` (Section 1, L222). -/
def H0 : Fin 5 → Fin 1 → ZMod 2 := fun _ _ ↦ 0

/-- The `5 × 10` block `H_2` whose columns are all weight-2 vectors in `{0, 1}^5`
(Section 1, L227). -/
def H2 : Fin 5 → Fin 10 → ZMod 2
  | 0 => ![1, 1, 1, 1, 0, 0, 0, 0, 0, 0]
  | 1 => ![1, 0, 0, 0, 1, 1, 1, 0, 0, 0]
  | 2 => ![0, 1, 0, 0, 1, 0, 0, 1, 1, 0]
  | 3 => ![0, 0, 1, 0, 0, 1, 0, 1, 0, 1]
  | 4 => ![0, 0, 0, 1, 0, 0, 1, 0, 1, 1]

/-- The `5 × 5` block `H_4` with `0` on the diagonal and `1` off the diagonal
(Section 1, L236). -/
def H4 : Fin 5 → Fin 5 → ZMod 2 :=
  fun i j ↦ if i = j then 0 else 1

/-- The `5 × 56` matrix `R_56 = [H_0, H_2^{→4}, H_4^{→3}]` (Section 1, L245). -/
def R56 (i : Fin 5) (j : Fin 56) : ZMod 2 :=
  if h0 : j.val = 0 then
    H0 i ⟨0, by omega⟩
  else if h2 : j.val < 41 then
    H2 i ⟨(j.val - 1) % 10, Nat.mod_lt _ (by omega)⟩
  else
    H4 i ⟨(j.val - 41) % 5, Nat.mod_lt _ (by omega)⟩

/-- The smallest nontrivial quasi-polymorphism EO signature `f_56` of arity `56`
(Section 1, L212–249): `f_56(α) = 1` iff `α` is one of the five rows of `R_56`. -/
def f56 (α : Fin (2 * 28) → ZMod 2) : ℂ :=
  if ∃ i : Fin 5, R56 i = α then 1 else 0

/-- The five rows of `R_56` are pairwise distinct. -/
theorem R56_injective : Function.Injective R56 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       have h := congrFun hij ⟨41, by omega⟩
       revert h; decide)
    | (exfalso
       have h := congrFun hij ⟨42, by omega⟩
       revert h; decide)
    | (exfalso
       have h := congrFun hij ⟨43, by omega⟩
       revert h; decide)
    | (exfalso
       have h := congrFun hij ⟨44, by omega⟩
       revert h; decide)

/-- Every row `α^i` of `R_56` has Hamming weight `28` (Section 1, L248). -/
theorem hammingWeight_R56 (i : Fin 5) : hammingWeight (R56 i) = 28 := by
  rw [hammingWeight_eq_sum_val]
  fin_cases i <;> decide

/-- `f_56` is an EO signature of arity `56` (`2 * 28`). -/
theorem f56_isEOSignature : IsEOSignature f56 := by
  rw [isEOSignature_iff]
  intro α hα
  rw [Function.mem_support, f56] at hα
  have hex : ∃ i : Fin 5, R56 i = α := by
    by_contra h
    exact hα (ite_eq_right h)
  obtain ⟨i, rfl⟩ := hex
  rw [mem_hwEq_iff]
  exact hammingWeight_R56 i

/-- For any pairwise distinct `i, j, k ∈ Fin 5`, `wt(α^i ⊕ α^j ⊕ α^k) = 30 > 28`
(Section 1, L248; Lemma 4.4, L843). -/
theorem hammingWeight_xor3_R56 {i j k : Fin 5} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    hammingWeight (R56 i + R56 j + R56 k) = 30 := by
  rw [hammingWeight_eq_sum_val]
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hjk
    | exact absurd rfl hik
    | decide

/-- `f_56` admits `⊕_3` as an up-polymorphism (`f_56 ∈ Pol^↑(⊕_3)`). -/
theorem f56_isUpPolXor3 : IsUpPolXor3 f56 := by
  rw [isUpPolXor3_iff]
  intro α hα β hβ γ hγ
  have getIdx : ∀ x ∈ Function.support f56, ∃ i : Fin 5, R56 i = x := fun x hx ↦ by
    rw [Function.mem_support, f56] at hx
    by_contra h; exact hx (ite_eq_right h)
  obtain ⟨i, rfl⟩ := getIdx α hα
  obtain ⟨j, rfl⟩ := getIdx β hβ
  obtain ⟨k, rfl⟩ := getIdx γ hγ
  by_cases hij : i = j
  · subst hij
    left
    have hcancel : R56 i + R56 i + R56 k = R56 k := by
      ext t; simp only [Pi.add_apply]; rw [zmod2_add_self, zero_add]
    rw [hcancel]
    exact hγ
  · by_cases hjk : j = k
    · subst hjk
      left
      have hcancel : R56 i + R56 j + R56 j = R56 i := by
        ext t; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      rw [hcancel]
      exact hα
    · by_cases hik : i = k
      · subst hik
        left
        have hcancel : R56 i + R56 j + R56 i = R56 j := by
          ext t; simp only [Pi.add_apply]; rw [add_right_comm, zmod2_add_self, zero_add]
        rw [hcancel]
        exact hβ
      · right
        rw [mem_hwGt_iff, hammingWeight_xor3_R56 hij hjk hik]
        omega

/-- `f_56` does not admit `⊕_3` as an ordinary polymorphism (`f_56 ∉ Pol(⊕_3)`). -/
theorem f56_not_isPolXor3 : ¬ IsPolXor3 f56 := by
  intro hpol
  have hmem : ∀ i : Fin 5, R56 i ∈ Function.support f56 := fun i ↦ by
    rw [Function.mem_support, f56, ite_eq_left ⟨i, rfl⟩]
    exact one_ne_zero
  have h3 := (isPolXor3_iff.mp hpol) (R56 0) (hmem 0) (R56 1) (hmem 1) (R56 2) (hmem 2)
  have hwt28 : hammingWeight (R56 0 + R56 1 + R56 2) = 28 :=
    f56_isEOSignature.hammingWeight_eq h3
  have hwt30 : hammingWeight (R56 0 + R56 1 + R56 2) = 30 :=
    hammingWeight_xor3_R56 (by decide) (by decide) (by decide)
  omega

private theorem hammingWeight_comp_cast {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (α : Fin (2 * d₁) → ZMod 2) :
    hammingWeight (α ∘ Fin.cast (by rw [h])) = hammingWeight α := by
  subst h
  rfl

private theorem isUpPolXor3_of_cast {d : ℕ} (h : d = 28)
    {g : (Fin (2 * d) → ZMod 2) → ℂ}
    (hg : ∀ α : Fin (2 * d) → ZMod 2, g α = f56 (α ∘ Fin.cast (by rw [h]))) :
    IsUpPolXor3 g := by
  subst h
  have hsig : g = f56 := funext fun α ↦ by simpa using hg α
  rw [hsig]
  exact f56_isUpPolXor3

/-- **Lemma 4.4** (`f_56` special case, L835–849): in any `#EO({f_56})` instance, every vertex's
LP feasible support set `L(f_v)` contains at most `2` elements, hence is affine. -/
theorem card_lpFeasibleSupport_f56_le_two {V E : Type*} [Fintype V] [Fintype E]
    (Ω : SignatureGrid V E)
    (hf56 : ∀ v : V, ∃ h : Ω.halfArity v = 28,
      ∀ α : Fin (2 * Ω.halfArity v) → ZMod 2, Ω.sig v α = f56 (α ∘ Fin.cast (by rw [h])))
    (v : V) :
    ∀ α ∈ lpFeasibleSupport Ω v, ∀ β ∈ lpFeasibleSupport Ω v, ∀ γ ∈ lpFeasibleSupport Ω v,
      α = β ∨ β = γ ∨ α = γ := by
  have hup : ∀ w : V, IsUpPolXor3 (Ω.sig w) := fun w ↦ by
    obtain ⟨hw, heq⟩ := hf56 w
    exact isUpPolXor3_of_cast hw heq
  obtain ⟨hv, heq⟩ := hf56 v
  intro α hα β hβ γ hγ
  by_contra hdist
  push Not at hdist
  obtain ⟨hαβ, hβγ, hαγ⟩ := hdist
  have hxor := xor3_mem_support_of_mem_lpFeasibleSupport Ω (Or.inl hup) v hα hβ hγ
  let castV : (Fin (2 * Ω.halfArity v) → ZMod 2) → (Fin (2 * 28) → ZMod 2) :=
    fun x ↦ x ∘ Fin.cast (by rw [hv])
  have hcast_inj : Function.Injective castV := fun x y hxy ↦ by
    funext i
    have hi := congrFun hxy (Fin.cast (by rw [hv]) i)
    simpa [castV] using hi
  have hcast_supp :
      ∀ x ∈ Function.support (Ω.sig v), castV x ∈ Function.support f56 := fun x hx ↦ by
    rw [Function.mem_support, heq x] at hx
    exact hx
  have getIdx : ∀ x ∈ Function.support f56, ∃ i : Fin 5, R56 i = x := fun x hx ↦ by
    rw [Function.mem_support, f56] at hx
    by_contra h; exact hx (ite_eq_right h)
  obtain ⟨i, hi⟩ := getIdx (castV α) (hcast_supp α hα.1)
  obtain ⟨j, hj⟩ := getIdx (castV β) (hcast_supp β hβ.1)
  obtain ⟨k, hk⟩ := getIdx (castV γ) (hcast_supp γ hγ.1)
  have hij : i ≠ j := fun h ↦ hαβ (hcast_inj (by rw [← hi, ← hj, h]))
  have hjk : j ≠ k := fun h ↦ hβγ (hcast_inj (by rw [← hj, ← hk, h]))
  have hik : i ≠ k := fun h ↦ hαγ (hcast_inj (by rw [← hi, ← hk, h]))
  have hcast_xor : castV (α + β + γ) = R56 i + R56 j + R56 k := by
    funext t
    simp only [castV, Function.comp_apply, Pi.add_apply]
    have h1 := congrFun hi t
    have h2 := congrFun hj t
    have h3 := congrFun hk t
    simp only [castV, Function.comp_apply] at h1 h2 h3
    rw [h1, h2, h3]
  have hwt28 : hammingWeight (R56 i + R56 j + R56 k) = 28 := by
    rw [← hcast_xor]
    exact f56_isEOSignature.hammingWeight_eq (hcast_supp (α + β + γ) hxor)
  have hwt30 : hammingWeight (R56 i + R56 j + R56 k) = 30 := hammingWeight_xor3_R56 hij hjk hik
  omega

/-- **Lemma 4.4** (`f_56` affine corollary): `L(f_v)` is affine for `#EO({f_56})` instances. -/
theorem isAffineSet_lpFeasibleSupport_f56 {V E : Type*} [Fintype V] [Fintype E]
    (Ω : SignatureGrid V E)
    (hf56 : ∀ v : V, ∃ h : Ω.halfArity v = 28,
      ∀ α : Fin (2 * Ω.halfArity v) → ZMod 2, Ω.sig v α = f56 (α ∘ Fin.cast (by rw [h])))
    (v : V) : IsAffineSet (lpFeasibleSupport Ω v) :=
  isAffineSet_of_ncard_le_two (card_lpFeasibleSupport_f56_le_two Ω hf56 v)

end Papers.arxiv_2607_27961
