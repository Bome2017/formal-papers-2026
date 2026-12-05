module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "Third-Order Dynamical
   Systems for Generalized Inverse Mixed Variational Inequality Problems", arXiv:2602.11817 (v1),
   https://arxiv.org/abs/2602.11817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Operators, Projections, and Residuals for GIMVIPs

Foundational definitions, product-space monotonicity, generalized projection theory, and residual
estimates for Nam Van Tran, *Third-Order Dynamical Systems for Generalized Inverse Mixed
Variational Inequality Problems* (`arXiv:2602.11817v1`). All results are proved in Lean with
standard axioms.

## Main declarations

* `constrainedCost`, `IsProperOn`, `IsGimviSol`, `isGimviSol_coe_iff`,
  `isGimviSol_id_right_zero_iff`, `isGimviSol_id_left_zero_iff`.
* `TripleSpace`, `tripleMk`, `IsStronglyCoupledMonotoneOn`, `IsStronglyCoupledMonotone`,
  `le_mul_of_isStronglyCoupledMonotoneOn`, `le_of_isStronglyMonotoneOperator_of_norm_sub_le`.
* `genProj`, `genProj_mem`, `apply_genProj_ne_top`, `isMinOn_genProj_real`,
  `genProj_zero_eq_hilbertProjection`, `genProj_inner_add_sub_nonneg`,
  `not_inner_sub_genProj_nonneg_example`, `lipschitzWith_one_genProj`, `eq_genProj_iff`,
  `isGimviSol_iff_apply_eq_genProj`.
* `gimviResidual`, `gimviC`, `gimviC1`, `lipschitzWith_gimviResidual`, `gimviResidual_estimates`,
  `gimviResidual_paper_c_counterexample`, `not_gimviResidual_estimates_of_only_on_domain`.

## Source correspondence

Read against `third-order_GIMVIPs_-_v3.tex`:

* Section 1.1, Remark 4.5 (lines 1068–1089): `constrainedCost`,
  `IsGimviSol`, `isGimviSol_coe_iff`, `isGimviSol_id_right_zero_iff`,
  `isGimviSol_id_left_zero_iff`, `gimviResidual_id_right_zero`, `gimviResidual_id_left_zero`.
* Section 2.1 (lines 185–293, Lemma 2.4 `\label{lm2.1}`): `TripleSpace`, `tripleMk`,
  `IsStronglyCoupledMonotoneOn`, `IsStronglyCoupledMonotone`,
  `le_mul_of_isStronglyCoupledMonotoneOn`, `genProj`, `genProj_mem`,
  `genProj_zero_eq_hilbertProjection`, `genProj_inner_add_sub_nonneg`,
  `lipschitzWith_one_genProj`, `eq_genProj_iff`.
* Section 2.3 (lines 318–370, Lemma 2.9, eqs. `(5)–(8)`):
  `gimviResidual`, `gimviC`, `gimviC1`, `lipschitzWith_gimviResidual`, `gimviResidual_estimates`.

## Formalization Notes

* Lemma 2.4(i) (`\label{lm2.1}`, line 271) omits the cost-difference term
  `γ * (h(v) - h(P_Ω^{γ h}(w)))`; `not_inner_sub_genProj_nonneg_example` refutes the unmodified
  inequality for `h(v) = v` on `ℝ`, while `genProj_inner_add_sub_nonneg` proves the sharp form
  and `genProj_inner_nonneg_of_le` / `genProj_zero_inner_nonneg` prove the unmodified form when
  `h(v) ≠ ⊤` and `h(v) ≤ h(P_Ω^{γ h}(w))` (including `h = 0`).
* Lemma 2.9 (line 347, eq. `(6)` at line 357) and Assumption 1 (eq. `(11)` at line 476)
  write `c := λ + γ ζ - η^2 / 2 - γ^2 β / 2 - 1 / 2` without squaring `β` (which matches when
  `0 ≤ β ≤ 1`, since `β^2 ≤ β`), and Lemma 2.9 line 347 states strong monotonicity of `F` only
  on `Ω`. `gimviResidual_paper_c_counterexample` refutes all three inequalities of Lemma 2.9 when
  `β = 50 > 1` (`c_paper = 7 > 0`) on `EuclideanSpace ℝ (Fin 2)`, while
  `not_gimviResidual_estimates_of_only_on_domain` refutes them when `F` is strongly monotone only
  on `Ω`. `gimviResidual_estimates` proves the sharp inequalities using `β ^ 2` and global
  strong monotonicity.
-/

@[expose] public section

namespace Papers.arxiv_2602_11817

open Set Topology
open scoped InnerProductSpace NNReal

/-! ### Constrained Cost Functional and GIMVI Problem -/

section GimviProblem

section CostBasic
variable {H : Type*}

/-- Constrained extension of `h : H → EReal` to `Ω : Set H` (`h x` on `Ω`, `⊤` outside). -/
noncomputable def constrainedCost (Ω : Set H) (h : H → EReal) (x : H) : EReal := by
  classical exact if x ∈ Ω then h x else ⊤

/-- Definitional formula for `constrainedCost`. -/
theorem constrainedCost_def (Ω : Set H) (h : H → EReal) (x : H) :
    constrainedCost Ω h x = @ite EReal (x ∈ Ω) (Classical.propDecidable _) (h x) ⊤ := rfl

/-- On `Ω`, `constrainedCost Ω h` agrees with `h`. -/
@[simp] theorem constrainedCost_of_mem {Ω : Set H} {h : H → EReal} {x : H} (hx : x ∈ Ω) :
    constrainedCost Ω h x = h x := by classical simp only [constrainedCost, hx, ↓reduceIte]

/-- Outside `Ω`, `constrainedCost Ω h` takes the value `⊤`. -/
@[simp] theorem constrainedCost_of_notMem {Ω : Set H} {h : H → EReal} {x : H} (hx : x ∉ Ω) :
    constrainedCost Ω h x = ⊤ := by classical simp only [constrainedCost, hx, ↓reduceIte]

/-- Characterization of `constrainedCost` using any decidable membership instance on `Ω`. -/
theorem constrainedCost_eq_ite (Ω : Set H) [DecidablePred (· ∈ Ω)] (h : H → EReal) (x : H) :
    constrainedCost Ω h x = if x ∈ Ω then h x else ⊤ := by
  by_cases hx : x ∈ Ω <;> simp [constrainedCost_of_mem, constrainedCost_of_notMem, hx]

/-- Properness of `h : H → EReal` restricted to `Ω : Set H`. -/
def IsProperOn (Ω : Set H) (h : H → EReal) : Prop := TauCeti.IsProper (constrainedCost Ω h)

/-- Definitional equality for `IsProperOn`. -/
theorem isProperOn_def (Ω : Set H) (h : H → EReal) :
    IsProperOn Ω h = TauCeti.IsProper (constrainedCost Ω h) := rfl

/-- Logical equivalence unfolding `IsProperOn`. -/
@[simp, grind =] theorem isProperOn_iff {Ω : Set H} {h : H → EReal} :
    IsProperOn Ω h ↔ TauCeti.IsProper (constrainedCost Ω h) := Iff.rfl

/-- Pointwise characterization of properness of `constrainedCost Ω h`. -/
theorem isProper_constrainedCost_iff {Ω : Set H} {h : H → EReal} :
    TauCeti.IsProper (constrainedCost Ω h) ↔ (∀ x ∈ Ω, h x ≠ ⊥) ∧ ∃ x₀ ∈ Ω, h x₀ ≠ ⊤ := by
  rw [TauCeti.isProper_iff]
  refine and_congr ⟨fun hb x hx ↦ by simpa only [constrainedCost_of_mem hx] using hb x,
    fun hb x ↦ by
      by_cases hx : x ∈ Ω
      · simpa only [constrainedCost_of_mem hx] using hb x hx
      · simp [constrainedCost_of_notMem hx]⟩ ⟨?_, fun ⟨x₀, hx₀, ht⟩ ↦
      ⟨x₀, by simpa only [constrainedCost_of_mem hx₀] using ht⟩⟩
  rintro ⟨x₀, hx₀⟩
  by_cases hx : x₀ ∈ Ω
  · exact ⟨x₀, hx, by simpa only [constrainedCost_of_mem hx] using hx₀⟩
  · exact absurd (constrainedCost_of_notMem hx) hx₀

/-- Extending `0` by `⊤` outside a nonempty set `Ω` yields a proper functional. -/
theorem isProper_constrainedCost_zero {Ω : Set H} (hne : Ω.Nonempty) :
    TauCeti.IsProper (constrainedCost Ω 0) :=
  let ⟨x₀, hx₀⟩ := hne; isProper_constrainedCost_iff.mpr ⟨fun _ _ ↦ by simp, x₀, hx₀, by simp⟩

/-- Extending a real-valued function by `⊤` outside a nonempty set `Ω` is proper. -/
theorem isProper_constrainedCost_coe {Ω : Set H} (hne : Ω.Nonempty) (h₀ : H → ℝ) :
    TauCeti.IsProper (constrainedCost Ω fun x ↦ (h₀ x : EReal)) :=
  let ⟨x₀, hx₀⟩ := hne
  isProper_constrainedCost_iff.mpr ⟨fun _ _ ↦ EReal.coe_ne_bot _, x₀, hx₀, EReal.coe_ne_top _⟩

end CostBasic

section CostTopology

/-- A real-valued function convex on `Ω` and extended by `⊤` outside `Ω` has convex epigraph. -/
theorem convex_epigraph_constrainedCost_coe {H : Type*} [AddCommMonoid H] [SMul ℝ H]
    {Ω : Set H} {h₀ : H → ℝ} (hh₀ : ConvexOn ℝ Ω h₀) :
    Convex ℝ {p : H × ℝ | constrainedCost Ω (fun x ↦ (h₀ x : EReal)) p.1 ≤ p.2} := by
  classical
  have heq : constrainedCost Ω (fun y ↦ (h₀ y : EReal)) =
      fun x ↦ if x ∈ Ω then (h₀ x : EReal) else ⊤ := funext fun x ↦ constrainedCost_eq_ite Ω _ x
  rw [heq, ← TauCeti.convexOn_iff_convex_epigraph_ite]; exact hh₀

/-- The indicator extension `constrainedCost Ω 0` of a convex set `Ω` has convex epigraph. -/
theorem convex_epigraph_constrainedCost_zero {H : Type*} [AddCommMonoid H] [SMul ℝ H]
    {Ω : Set H} (hconv : Convex ℝ Ω) :
    Convex ℝ {p : H × ℝ | constrainedCost Ω 0 p.1 ≤ p.2} :=
  convex_epigraph_constrainedCost_coe (h₀ := fun _ ↦ (0 : ℝ)) (convexOn_const 0 hconv)

/-- Extending a lower semicontinuous function on a closed set `Ω` by `⊤` is lower semicontinuous. -/
theorem lowerSemicontinuous_constrainedCost {H : Type*} [TopologicalSpace H]
    {Ω : Set H} (hclosed : IsClosed Ω) {h : H → EReal} (hlsc : LowerSemicontinuousOn h Ω) :
    LowerSemicontinuous (constrainedCost Ω h) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r; rw [isOpen_iff_mem_nhds]; intro x hx
  simp only [Set.mem_preimage, Set.mem_Ioi] at hx ⊢
  rcases eq_or_lt_of_le (le_top : r ≤ ⊤) with rfl | hr_top
  · exact absurd hx (not_lt_of_ge le_top)
  by_cases hxΩ : x ∈ Ω
  · have hlt : r < h x := by simpa only [constrainedCost_of_mem hxΩ] using hx
    obtain ⟨U, hUsub, hUopen, hxU⟩ :=
      eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hlsc x hxΩ r hlt))
    refine mem_nhds_iff.mpr ⟨U, fun z hzU ↦ ?_, hUopen, hxU⟩
    by_cases hzΩ : z ∈ Ω
    · simpa only [Set.mem_preimage, Set.mem_Ioi, constrainedCost_of_mem hzΩ] using hUsub z hzU hzΩ
    · simpa only [Set.mem_preimage, Set.mem_Ioi, constrainedCost_of_notMem hzΩ] using hr_top
  · refine mem_nhds_iff.mpr ⟨Ωᶜ, fun z hz ↦ ?_, hclosed.isOpen_compl, hxΩ⟩
    simpa only [Set.mem_preimage, Set.mem_Ioi, constrainedCost_of_notMem hz] using hr_top

/-- The indicator extension `constrainedCost Ω 0` of a closed set `Ω` is lower semicontinuous. -/
theorem lowerSemicontinuous_constrainedCost_zero {H : Type*} [TopologicalSpace H]
    {Ω : Set H} (hclosed : IsClosed Ω) : LowerSemicontinuous (constrainedCost Ω 0) :=
  lowerSemicontinuous_constrainedCost hclosed continuousOn_const.lowerSemicontinuousOn

/-- Extending a continuous function on a closed set `Ω` by `⊤` yields an lsc functional. -/
theorem lowerSemicontinuous_constrainedCost_coe_of_continuousOn {H : Type*} [TopologicalSpace H]
    {Ω : Set H} (hclosed : IsClosed Ω) {h₀ : H → ℝ} (hcont : ContinuousOn h₀ Ω) :
    LowerSemicontinuous (constrainedCost Ω fun x ↦ (h₀ x : EReal)) :=
  lowerSemicontinuous_constrainedCost hclosed
    (continuous_coe_real_ereal.comp_continuousOn hcont).lowerSemicontinuousOn

end CostTopology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution predicate for the generalized inverse mixed variational inequality (GIMVI). -/
def IsGimviSol (Ω : Set H) (F g : H → H) (h : H → EReal) (wStar : H) : Prop :=
  F wStar ∈ Ω ∧ h (F wStar) ≠ ⊤ ∧ h (F wStar) ≠ ⊥ ∧
    ∀ v ∈ Ω, 0 ≤ ((⟪g wStar, v - F wStar⟫_ℝ : ℝ) : EReal) + h v - h (F wStar)

/-- Definitional equality for `IsGimviSol`. -/
theorem isGimviSol_def (Ω : Set H) (F g : H → H) (h : H → EReal) (wStar : H) :
    IsGimviSol Ω F g h wStar = (F wStar ∈ Ω ∧ h (F wStar) ≠ ⊤ ∧ h (F wStar) ≠ ⊥ ∧
      ∀ v ∈ Ω, 0 ≤ ((⟪g wStar, v - F wStar⟫_ℝ : ℝ) : EReal) + h v - h (F wStar)) := rfl

/-- Logical equivalence unfolding `IsGimviSol`. -/
@[simp, grind =] theorem isGimviSol_iff {Ω : Set H} {F g : H → H} {h : H → EReal} {wStar : H} :
    IsGimviSol Ω F g h wStar ↔ F wStar ∈ Ω ∧ h (F wStar) ≠ ⊤ ∧ h (F wStar) ≠ ⊥ ∧
      ∀ v ∈ Ω, 0 ≤ ((⟪g wStar, v - F wStar⟫_ℝ : ℝ) : EReal) + h v - h (F wStar) := Iff.rfl

/-- Membership `F wStar ∈ Ω` for a GIMVI solution `wStar`. -/
theorem IsGimviSol.apply_mem {Ω : Set H} {F g : H → H} {h : H → EReal} {wStar : H}
    (hsol : IsGimviSol Ω F g h wStar) : F wStar ∈ Ω := hsol.1

/-- Finiteness `h (F wStar) ≠ ⊤` for a GIMVI solution `wStar`. -/
theorem IsGimviSol.apply_ne_top {Ω : Set H} {F g : H → H} {h : H → EReal} {wStar : H}
    (hsol : IsGimviSol Ω F g h wStar) : h (F wStar) ≠ ⊤ := hsol.2.1

/-- Finiteness `h (F wStar) ≠ ⊥` for a GIMVI solution `wStar`. -/
theorem IsGimviSol.apply_ne_bot {Ω : Set H} {F g : H → H} {h : H → EReal} {wStar : H}
    (hsol : IsGimviSol Ω F g h wStar) : h (F wStar) ≠ ⊥ := hsol.2.2.1

/-- Variational inequality satisfied by a GIMVI solution `wStar` at `v ∈ Ω`. -/
theorem IsGimviSol.ineq {Ω : Set H} {F g : H → H} {h : H → EReal} {wStar : H}
    (hsol : IsGimviSol Ω F g h wStar) {v : H} (hv : v ∈ Ω) :
    0 ≤ ((⟪g wStar, v - F wStar⟫_ℝ : ℝ) : EReal) + h v - h (F wStar) := hsol.2.2.2 v hv

/-- Real-valued equivalence for `IsGimviSol` when `h` is coerced from `h₀ : H → ℝ`. -/
theorem isGimviSol_coe_iff {Ω : Set H} {F g : H → H} {h₀ : H → ℝ} {wStar : H} :
    IsGimviSol Ω F g (fun x ↦ (h₀ x : EReal)) wStar ↔
      F wStar ∈ Ω ∧ ∀ v ∈ Ω, 0 ≤ ⟪g wStar, v - F wStar⟫_ℝ + h₀ v - h₀ (F wStar) := by
  rw [isGimviSol_iff]
  simp only [EReal.coe_ne_top, ne_eq, not_false_eq_true, EReal.coe_ne_bot, true_and]
  exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ by norm_cast

/-- Real-representative equivalence for `IsGimviSol` when `h` never equals `⊥` on `Ω`. -/
theorem isGimviSol_toReal_iff {Ω : Set H} {F g : H → H} {h : H → EReal}
    (hbot : ∀ v ∈ Ω, h v ≠ ⊥) {wStar : H} :
    IsGimviSol Ω F g h wStar ↔ F wStar ∈ Ω ∧ h (F wStar) ≠ ⊤ ∧ h (F wStar) ≠ ⊥ ∧
      ∀ v ∈ Ω, h v ≠ ⊤ → 0 ≤ ⟪g wStar, v - F wStar⟫_ℝ + (h v).toReal - (h (F wStar)).toReal := by
  rw [isGimviSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hw_top ↦ and_congr_right fun hw_bot ↦
    ⟨fun H v hv hv_top ↦ ?_, fun H v hv ↦ ?_⟩
  · have hineq := H v hv
    rwa [← EReal.coe_toReal hv_top (hbot v hv), ← EReal.coe_toReal hw_top hw_bot,
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg] at hineq
  · rcases eq_or_ne (h v) ⊤ with hv_top | hv_top
    · rw [hv_top, EReal.coe_add_top, ← EReal.coe_toReal hw_top hw_bot, EReal.top_sub_coe]
      exact le_top
    · rw [← EReal.coe_toReal hv_top (hbot v hv), ← EReal.coe_toReal hw_top hw_bot,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg]
      exact H v hv hv_top

/-- Reduction of GIMVI with `g = id, h = 0` to `GameTheory.IsInverseVariationalInequalitySol`. -/
theorem isGimviSol_id_right_zero_iff {Ω : Set H} {F : H → H} {wStar : H} :
    IsGimviSol Ω F id 0 wStar ↔ GameTheory.IsInverseVariationalInequalitySol Ω F wStar := by
  rw [isGimviSol_iff, GameTheory.isInverseVariationalInequalitySol_iff]
  simp only [Pi.zero_apply, EReal.zero_ne_top, ne_eq, not_false_eq_true, EReal.zero_ne_bot,
    id_eq, add_zero, sub_zero, EReal.coe_nonneg, true_and]

/-- Reduction of GIMVI with `F = id, h = 0` to `GameTheory.IsVariationalInequalitySol`. -/
theorem isGimviSol_id_left_zero_iff {Ω : Set H} {g : H → H} {wStar : H} :
    IsGimviSol Ω id g 0 wStar ↔ GameTheory.IsVariationalInequalitySol Ω g wStar := by
  rw [isGimviSol_iff, GameTheory.isVariationalInequalitySol_iff]
  simp only [id_eq, Pi.zero_apply, EReal.zero_ne_top, ne_eq, not_false_eq_true,
    EReal.zero_ne_bot, add_zero, sub_zero, EReal.coe_nonneg, true_and]

end GimviProblem

/-! ### Product Space `H^3`, Coupled Monotonicity, and Modulus Inequalities -/

section ProductAndMonotonicity

/-- The Hilbert product space `H^3` equipped with the `L^2` inner product and norm. -/
abbrev TripleSpace (H : Type*) := PiLp 2 (fun _ : Fin 3 ↦ H)

/-- Constructor `(x, y, z) ↦ WithLp.toLp 2 ![x, y, z]` into `TripleSpace H`. -/
def tripleMk {H : Type*} (x y z : H) : TripleSpace H := WithLp.toLp 2 ![x, y, z]

/-- Definitional equality for `tripleMk`. -/
theorem tripleMk_def {H : Type*} (x y z : H) :
    tripleMk x y z = WithLp.toLp 2 ![x, y, z] := rfl

/-- Zeroth coordinate of `tripleMk x y z`. -/
@[simp] theorem tripleMk_apply_zero {H : Type*} (x y z : H) : tripleMk x y z 0 = x := rfl

/-- First coordinate of `tripleMk x y z`. -/
@[simp] theorem tripleMk_apply_one {H : Type*} (x y z : H) : tripleMk x y z 1 = y := rfl

/-- Second coordinate of `tripleMk x y z`. -/
@[simp] theorem tripleMk_apply_two {H : Type*} (x y z : H) : tripleMk x y z 2 = z := rfl

/-- Reconstructing a point of `TripleSpace H` from its three coordinates. -/
@[simp] theorem tripleMk_eta {H : Type*} (v : TripleSpace H) :
    tripleMk (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl

/-- Squared-norm identity on `TripleSpace H`. -/
theorem norm_sq_tripleSpace {H : Type*} [NormedAddCommGroup H] (v : TripleSpace H) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, add_assoc]

/-- Norm identity on `TripleSpace H`. -/
theorem norm_tripleSpace {H : Type*} [NormedAddCommGroup H] (v : TripleSpace H) :
    ‖v‖ = Real.sqrt (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
  rw [← norm_sq_tripleSpace, Real.sqrt_sq (norm_nonneg v)]

/-- Squared-norm identity for `tripleMk`. -/
theorem norm_sq_tripleMk {H : Type*} [NormedAddCommGroup H] (x y z : H) :
    ‖tripleMk x y z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := by simp [norm_sq_tripleSpace]

/-- Norm identity for `tripleMk`. -/
theorem norm_tripleMk {H : Type*} [NormedAddCommGroup H] (x y z : H) :
    ‖tripleMk x y z‖ = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by simp [norm_tripleSpace]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner product formula on `TripleSpace H`. -/
theorem inner_tripleSpace (u v : TripleSpace H) :
    ⟪u, v⟫_ℝ = ⟪u 0, v 0⟫_ℝ + ⟪u 1, v 1⟫_ℝ + ⟪u 2, v 2⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, add_assoc]

/-- Inner product formula for `tripleMk`. -/
theorem inner_tripleMk (x y z x' y' z' : H) :
    ⟪tripleMk x y z, tripleMk x' y' z'⟫_ℝ = ⟪x, x'⟫_ℝ + ⟪y, y'⟫_ℝ + ⟪z, z'⟫_ℝ := by
  simp [inner_tripleSpace]

/-- Strong coupled monotonicity of `(F, g)` on `Ω` with modulus `ζ`. -/
def IsStronglyCoupledMonotoneOn (Ω : Set H) (ζ : ℝ) (F g : H → H) : Prop :=
  ∀ w ∈ Ω, ∀ v ∈ Ω, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ

/-- Definitional equality for `IsStronglyCoupledMonotoneOn`. -/
theorem isStronglyCoupledMonotoneOn_def (Ω : Set H) (ζ : ℝ) (F g : H → H) :
    IsStronglyCoupledMonotoneOn Ω ζ F g =
      (∀ w ∈ Ω, ∀ v ∈ Ω, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ) := rfl

/-- Logical equivalence unfolding `IsStronglyCoupledMonotoneOn`. -/
@[simp, grind =] theorem isStronglyCoupledMonotoneOn_iff {Ω : Set H} {ζ : ℝ} {F g : H → H} :
    IsStronglyCoupledMonotoneOn Ω ζ F g ↔
      ∀ w ∈ Ω, ∀ v ∈ Ω, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ := Iff.rfl

/-- Global strong coupled monotonicity of `(F, g)` with modulus `ζ`. -/
def IsStronglyCoupledMonotone (ζ : ℝ) (F g : H → H) : Prop :=
  ∀ w v : H, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ

/-- Definitional equality for `IsStronglyCoupledMonotone`. -/
theorem isStronglyCoupledMonotone_def (ζ : ℝ) (F g : H → H) :
    IsStronglyCoupledMonotone ζ F g =
      (∀ w v : H, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ) := rfl

/-- Logical equivalence unfolding `IsStronglyCoupledMonotone`. -/
@[simp, grind =] theorem isStronglyCoupledMonotone_iff {ζ : ℝ} {F g : H → H} :
    IsStronglyCoupledMonotone ζ F g ↔ ∀ w v : H, ζ * ‖w - v‖ ^ 2 ≤ ⟪F w - F v, g w - g v⟫_ℝ :=
  Iff.rfl

/-- Global strong coupled monotonicity restricts to every subset `Ω`. -/
theorem IsStronglyCoupledMonotone.isStronglyCoupledMonotoneOn {ζ : ℝ} {F g : H → H}
    (h : IsStronglyCoupledMonotone ζ F g) (Ω : Set H) :
    IsStronglyCoupledMonotoneOn Ω ζ F g := fun w _ v _ ↦ h w v

/-- Global strong coupled monotonicity coincides with strong coupled monotonicity on `Set.univ`. -/
theorem isStronglyCoupledMonotoneOn_univ_iff {ζ : ℝ} {F g : H → H} :
    IsStronglyCoupledMonotoneOn Set.univ ζ F g ↔ IsStronglyCoupledMonotone ζ F g :=
  ⟨fun h w v ↦ h w (Set.mem_univ w) v (Set.mem_univ v), fun h w _ v _ ↦ h w v⟩

/-- Reduction of `IsStronglyCoupledMonotoneOn` at `g = id`. -/
theorem isStronglyCoupledMonotoneOn_id_right_iff {Ω : Set H} {ζ : ℝ} {F : H → H} :
    IsStronglyCoupledMonotoneOn Ω ζ F id ↔ GameTheory.IsStronglyMonotoneOperatorOn Ω ζ F :=
  Iff.rfl

/-- Reduction of `IsStronglyCoupledMonotone` at `g = id`. -/
theorem isStronglyCoupledMonotone_id_right_iff {ζ : ℝ} {F : H → H} :
    IsStronglyCoupledMonotone ζ F id ↔ IsStronglyMonotoneOperator ζ F := Iff.rfl

/-- Modulus bound `ζ ≤ η * β` on a nontrivial subset `Ω`. -/
theorem le_mul_of_isStronglyCoupledMonotoneOn {Ω : Set H} (hnt : Ω.Nontrivial) {ζ η β : ℝ}
    {F g : H → H} (hF : ∀ w ∈ Ω, ∀ v ∈ Ω, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hg : ∀ w ∈ Ω, ∀ v ∈ Ω, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotoneOn Ω ζ F g) : ζ ≤ η * β := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF x hx y hy)) hpos
  have h3 := mul_le_mul (hF x hx y hy) (hg x hx y hy) (norm_nonneg _) (mul_nonneg hη hpos.le)
  have h4 : (η * ‖x - y‖) * (β * ‖x - y‖) = (η * β) * ‖x - y‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right
    (((hcoupl x hx y hy).trans (real_inner_le_norm _ _)).trans (h3.trans_eq h4))
    (sq_pos_of_pos hpos)

/-- Global modulus bound `ζ ≤ η * β` on any nontrivial real inner product space. -/
theorem le_mul_of_isStronglyCoupledMonotone [Nontrivial H] {ζ η β : ℝ} {F g : H → H}
    (hF : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hg : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖)
    (hcoupl : IsStronglyCoupledMonotone ζ F g) : ζ ≤ η * β :=
  le_mul_of_isStronglyCoupledMonotoneOn (Ω := Set.univ) Set.nontrivial_univ
    (fun w _ v _ ↦ hF w v) (fun w _ v _ ↦ hg w v) (hcoupl.isStronglyCoupledMonotoneOn Set.univ)

/-- Global modulus bound `lam ≤ η` for a `lam`-strongly monotone, `η`-Lipschitz operator. -/
theorem le_of_isStronglyMonotoneOperator_of_norm_sub_le [Nontrivial H] {lam η : ℝ} {F : H → H}
    (hF : IsStronglyMonotoneOperator lam F) (hLip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) :
    lam ≤ η := hF.le_of_norm_sub_le hLip

end ProductAndMonotonicity

/-! ### Generalized `h`-Projection Operator -/

section GenProj

private lemma real_toNNReal_coe_pos {γ : ℝ} (hγ : 0 < γ) :
    ((Real.toNNReal γ : ℝ≥0) : ℝ) = γ := Real.coe_toNNReal γ hγ.le

private lemma mul_ereal_le_mul_of_pos {γ : ℝ} (hγ : 0 < γ) {a b : EReal} (hab : a ≤ b) :
    (γ : EReal) * a ≤ (γ : EReal) * b := by
  induction a using EReal.rec <;> induction b using EReal.rec
  · simp [EReal.coe_mul_bot_of_pos hγ]
  · simp [EReal.coe_mul_bot_of_pos hγ]
  · simp [EReal.coe_mul_bot_of_pos hγ]
  · exact absurd hab (by simp)
  · norm_cast at hab ⊢; exact mul_le_mul_of_nonneg_left hab hγ.le
  · simp [EReal.coe_mul_top_of_pos hγ]
  · exact absurd hab (by simp)
  · exact absurd hab (by simp)
  · simp [EReal.coe_mul_top_of_pos hγ]

private lemma mul_ereal_add_nonneg_coe {γ : ℝ} (hγ : 0 < γ) {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    (γ : EReal) * (a + (r : EReal)) = (γ : EReal) * a + ((γ * r : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => exact absurd rfl ha
  | coe x => norm_cast; ring
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hγ, EReal.top_add_coe]

/-- The generalized `h`-projection operator `P_Ω^{γ h}(w)`. -/
noncomputable def genProj {H : Type*} [NormedAddCommGroup H] (Ω : Set H) (h : H → EReal)
    (γ : ℝ) (w : H) : H := TauCeti.proximalMap (constrainedCost Ω h) (Real.toNNReal γ) w

/-- Definitional equality for `genProj`. -/
theorem genProj_def {H : Type*} [NormedAddCommGroup H] (Ω : Set H) (h : H → EReal)
    (γ : ℝ) (w : H) :
    genProj Ω h γ w = TauCeti.proximalMap (constrainedCost Ω h) (Real.toNNReal γ) w := rfl

section GenProjProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Set H} {h : H → EReal}
  (hφ : TauCeti.IsProper (constrainedCost Ω h))
  (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous (constrainedCost Ω h))
include hφ hconv hlsc

/-- `genProj Ω h γ w` belongs to the Moreau–Yosida resolvent of `constrainedCost Ω h`. -/
theorem genProj_mem_moreauYosidaResolvent {γ : ℝ} (hγ : 0 < γ) (w : H) :
    genProj Ω h γ w ∈ TauCeti.moreauYosidaResolvent (constrainedCost Ω h) (Real.toNNReal γ) w :=
  TauCeti.proximalMap_mem_moreauYosidaResolvent hφ hconv hlsc (Real.toNNReal_pos.mpr hγ) w

/-- `constrainedCost Ω h (genProj Ω h γ w)` is not `⊤`. -/
theorem constrainedCost_genProj_ne_top {γ : ℝ} (hγ : 0 < γ) (w : H) :
    constrainedCost Ω h (genProj Ω h γ w) ≠ ⊤ :=
  TauCeti.apply_proximalMap_ne_top hφ hconv hlsc (Real.toNNReal_pos.mpr hγ) w

/-- `genProj Ω h γ w ∈ Ω`. -/
theorem genProj_mem {γ : ℝ} (hγ : 0 < γ) (w : H) : genProj Ω h γ w ∈ Ω := by
  by_contra hnot
  exact constrainedCost_genProj_ne_top hφ hconv hlsc hγ w (constrainedCost_of_notMem hnot)

/-- `h (genProj Ω h γ w) ≠ ⊤`. -/
theorem apply_genProj_ne_top {γ : ℝ} (hγ : 0 < γ) (w : H) : h (genProj Ω h γ w) ≠ ⊤ := by
  simpa only [constrainedCost_of_mem (genProj_mem hφ hconv hlsc hγ w)] using
    constrainedCost_genProj_ne_top hφ hconv hlsc hγ w

/-- `h (genProj Ω h γ w) ≠ ⊥`. -/
theorem apply_genProj_ne_bot {γ : ℝ} (hγ : 0 < γ) (w : H) : h (genProj Ω h γ w) ≠ ⊥ := by
  simpa only [constrainedCost_of_mem (genProj_mem hφ hconv hlsc hγ w)] using
    hφ.ne_bot (genProj Ω h γ w)

/-- Extended-real quadratic minimization property of `genProj` over `Ω`. -/
theorem isMinOn_genProj_ereal {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H} (hv : v ∈ Ω) :
    (γ : EReal) * h (genProj Ω h γ w) + ((‖w - genProj Ω h γ w‖ ^ 2 / 2 : ℝ) : EReal) ≤
      (γ : EReal) * h v + ((‖w - v‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hτ : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  have hmin := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent hτ
    (genProj_mem_moreauYosidaResolvent hφ hconv hlsc hγ w) v
  rw [constrainedCost_of_mem (genProj_mem hφ hconv hlsc hγ w), constrainedCost_of_mem hv,
    real_toNNReal_coe_pos hγ, dist_eq_norm, dist_eq_norm] at hmin
  have hmul := mul_ereal_le_mul_of_pos hγ hmin
  rw [mul_ereal_add_nonneg_coe hγ (apply_genProj_ne_bot hφ hconv hlsc hγ w),
    mul_ereal_add_nonneg_coe hγ (by simpa [constrainedCost_of_mem hv] using hφ.ne_bot v)] at hmul
  have hhalf (x : H) : γ * (‖w - x‖ ^ 2 / (2 * γ)) = ‖w - x‖ ^ 2 / 2 := by field_simp [hγ.ne']
  simpa only [hhalf] using hmul

/-- Real-valued unique minimization characterization of `genProj` on `{v ∈ Ω | h v ≠ ⊤}`. -/
theorem isMinOn_genProj_real {γ : ℝ} (hγ : 0 < γ) (w : H) :
    ∃! p, p ∈ {v ∈ Ω | h v ≠ ⊤} ∧
      IsMinOn (fun v ↦ γ * (h v).toReal + (1 / 2 : ℝ) * ‖w - v‖ ^ 2) {v ∈ Ω | h v ≠ ⊤} p := by
  set D : Set H := {v ∈ Ω | h v ≠ ⊤}
  set J : H → ℝ := fun v ↦ γ * (h v).toReal + (1 / 2 : ℝ) * ‖w - v‖ ^ 2
  have hmin_at : ∀ v ∈ D, J (genProj Ω h γ w) ≤ J v := fun v hv ↦ by
    have he := isMinOn_genProj_ereal hφ hconv hlsc hγ w hv.1
    rw [← EReal.coe_toReal (apply_genProj_ne_top hφ hconv hlsc hγ w)
        (apply_genProj_ne_bot hφ hconv hlsc hγ w),
      ← EReal.coe_toReal hv.2 (by simpa [constrainedCost_of_mem hv.1] using hφ.ne_bot v),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at he
    simpa [J, one_div, inv_mul_eq_div] using he
  have huniq : ∀ p, p ∈ D ∧ IsMinOn J D p → p = genProj Ω h γ w := by
    rintro p ⟨⟨hpΩ, hp_top⟩, hpmin⟩
    have hτ : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
    refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).mpr ?_
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]; intro v
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ]
    rw [dist_eq_norm, dist_eq_norm, real_toNNReal_coe_pos hγ]
    by_cases hvΩ : v ∈ Ω
    · by_cases hv_top : h v = ⊤
      · simp [constrainedCost_of_mem hvΩ, hv_top]
      · have hp_bot : h p ≠ ⊥ := by simpa [constrainedCost_of_mem hpΩ] using hφ.ne_bot p
        have hv_bot : h v ≠ ⊥ := by simpa [constrainedCost_of_mem hvΩ] using hφ.ne_bot v
        rw [constrainedCost_of_mem hpΩ, constrainedCost_of_mem hvΩ,
          ← EReal.coe_toReal hp_top hp_bot, ← EReal.coe_toReal hv_top hv_bot,
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hle := hpmin ⟨hvΩ, hv_top⟩
        change J p ≤ J v at hle; dsimp only [J] at hle
        have h1 : γ * ((h p).toReal + ‖w - p‖ ^ 2 / (2 * γ)) = J p := by
          dsimp only [J]; field_simp [hγ.ne']
        have h2 : γ * ((h v).toReal + ‖w - v‖ ^ 2 / (2 * γ)) = J v := by
          dsimp only [J]; field_simp [hγ.ne']
        exact le_of_mul_le_mul_left (by rw [h1, h2]; exact hle) hγ
    · simp [constrainedCost_of_notMem hvΩ]
  exact ⟨genProj Ω h γ w, ⟨⟨genProj_mem hφ hconv hlsc hγ w,
    apply_genProj_ne_top hφ hconv hlsc hγ w⟩, hmin_at⟩, huniq⟩

/-- Variational characterization of `genProj`. -/
theorem eq_genProj_iff {γ : ℝ} (hγ : 0 < γ) {w wStar : H} :
    wStar = genProj Ω h γ w ↔ wStar ∈ Ω ∧ h wStar ≠ ⊤ ∧
      ∀ v ∈ Ω, 0 ≤ ((⟪wStar - w, v - wStar⟫_ℝ : ℝ) : EReal) +
        (γ : EReal) * h v - (γ : EReal) * h wStar := by
  have hτ : 0 < Real.toNNReal γ := Real.toNNReal_pos.mpr hγ
  rw [genProj_def, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ,
    TauCeti.mem_subdifferential_iff, real_toNNReal_coe_pos hγ]
  have hnt : constrainedCost Ω h wStar ≠ ⊤ ↔ wStar ∈ Ω ∧ h wStar ≠ ⊤ := by
    by_cases hw : wStar ∈ Ω <;> simp [constrainedCost_of_mem, constrainedCost_of_notMem, hw]
  constructor
  · rintro ⟨_, htop, hineq⟩
    obtain ⟨hwΩ, hw_top⟩ := hnt.mp htop
    have hw_bot : h wStar ≠ ⊥ := by simpa [constrainedCost_of_mem hwΩ] using hφ.ne_bot wStar
    refine ⟨hwΩ, hw_top, fun v hvΩ ↦ ?_⟩
    have hstep := hineq v
    rw [constrainedCost_of_mem hwΩ, constrainedCost_of_mem hvΩ, innerₗ_apply_apply,
      real_inner_smul_right] at hstep
    induction hhv : h v using EReal.rec with
    | bot => exact absurd hhv (by simpa [constrainedCost_of_mem hvΩ] using hφ.ne_bot v)
    | top =>
      rw [EReal.coe_mul_top_of_pos hγ, EReal.coe_add_top,
        ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_mul, EReal.top_sub_coe]; exact le_top
    | coe rv =>
      rw [hhv, ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
      rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg]
      have hsub : ⟪wStar - w, v - wStar⟫_ℝ = -⟪w - wStar, v - wStar⟫_ℝ := by
        rw [← inner_neg_left, neg_sub]
      have hmul := mul_le_mul_of_nonneg_left hstep hγ.le
      rw [mul_add, mul_inv_cancel_left₀ hγ.ne'] at hmul
      linarith [real_inner_comm (w - wStar) (v - wStar)]
  · rintro ⟨hwΩ, hw_top, hineq⟩
    have hw_bot : h wStar ≠ ⊥ := by simpa [constrainedCost_of_mem hwΩ] using hφ.ne_bot wStar
    refine ⟨hφ.ne_bot wStar, hnt.mpr ⟨hwΩ, hw_top⟩, fun v ↦ ?_⟩
    by_cases hvΩ : v ∈ Ω
    · rw [constrainedCost_of_mem hwΩ, constrainedCost_of_mem hvΩ, innerₗ_apply_apply,
        real_inner_smul_right]
      have hstep := hineq v hvΩ
      induction hhv : h v using EReal.rec with
      | bot =>
        rw [hhv, EReal.coe_mul_bot_of_pos hγ, EReal.add_bot, EReal.bot_sub] at hstep
        exact absurd hstep (by simp)
      | top => exact le_top
      | coe rv =>
        rw [hhv, ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_nonneg] at hstep
        rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have hsub : ⟪wStar - w, v - wStar⟫_ℝ = -⟪v - wStar, w - wStar⟫_ℝ := by
          rw [real_inner_comm, show wStar - w = -(w - wStar) from (neg_sub w wStar).symm,
            inner_neg_right]
        have hdiv := mul_nonneg (inv_nonneg.mpr hγ.le) hstep
        have hmul : γ⁻¹ * (⟪wStar - w, v - wStar⟫_ℝ + γ * rv - γ * (h wStar).toReal) =
            γ⁻¹ * ⟪wStar - w, v - wStar⟫_ℝ + rv - (h wStar).toReal := by field_simp [hγ.ne']
        rw [hsub] at hdiv hmul
        rw [mul_neg] at hmul
        linarith
    · rw [constrainedCost_of_notMem hvΩ]; exact le_top

/-- Sharp generalized projection inequality for `v ∈ Ω` with `h v ≠ ⊤`. -/
theorem genProj_inner_add_sub_nonneg {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H} (hv : v ∈ Ω)
    (hv_top : h v ≠ ⊤) :
    0 ≤ ⟪w - genProj Ω h γ w, genProj Ω h γ w - v⟫_ℝ +
      γ * ((h v).toReal - (h (genProj Ω h γ w)).toReal) := by
  have hineq := ((eq_genProj_iff hφ hconv hlsc hγ (w := w)
    (wStar := genProj Ω h γ w)).mp rfl).2.2 v hv
  have hv_bot : h v ≠ ⊥ := by simpa [constrainedCost_of_mem hv] using hφ.ne_bot v
  rw [← EReal.coe_toReal hv_top hv_bot,
    ← EReal.coe_toReal (apply_genProj_ne_top hφ hconv hlsc hγ w)
      (apply_genProj_ne_bot hφ hconv hlsc hγ w),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub,
    EReal.coe_nonneg] at hineq
  have hswap : ⟪w - genProj Ω h γ w, genProj Ω h γ w - v⟫_ℝ =
      ⟪genProj Ω h γ w - w, v - genProj Ω h γ w⟫_ℝ := by
    rw [← neg_sub (genProj Ω h γ w) w, ← neg_sub v (genProj Ω h γ w),
      inner_neg_left, inner_neg_right, neg_neg]
  linarith

/-- Unmodified projection inequality when `v ∈ Ω`, `h v ≠ ⊤`, and `h v ≤ h (genProj Ω h γ w)`. -/
theorem genProj_inner_nonneg_of_le {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H} (hv : v ∈ Ω)
    (hv_top : h v ≠ ⊤) (hle : h v ≤ h (genProj Ω h γ w)) :
    0 ≤ ⟪w - genProj Ω h γ w, genProj Ω h γ w - v⟫_ℝ := by
  have hsharp := genProj_inner_add_sub_nonneg hφ hconv hlsc hγ w hv hv_top
  have hv_bot : h v ≠ ⊥ := by simpa [constrainedCost_of_mem hv] using hφ.ne_bot v
  have hle_real := EReal.toReal_le_toReal hle hv_bot (apply_genProj_ne_top hφ hconv hlsc hγ w)
  linarith [mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr hle_real)]

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `genProj Ω h γ`. -/
theorem lipschitzWith_one_genProj {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (genProj Ω h γ) :=
  TauCeti.lipschitzWith_proximalMap hφ hconv hlsc (Real.toNNReal_pos.mpr hγ)

/-- Nonexpansive norm bound `‖genProj Ω h γ w - genProj Ω h γ v‖ ≤ ‖w - v‖`. -/
theorem norm_genProj_sub_le {γ : ℝ} (hγ : 0 < γ) (w v : H) :
    ‖genProj Ω h γ w - genProj Ω h γ v‖ ≤ ‖w - v‖ := by
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
    (lipschitzWith_one_genProj hφ hconv hlsc hγ).dist_le_mul w v

/-- Continuity of `genProj Ω h γ`. -/
theorem continuous_genProj {γ : ℝ} (hγ : 0 < γ) : Continuous (genProj Ω h γ) :=
  (lipschitzWith_one_genProj hφ hconv hlsc hγ).continuous

/-- Fixed-point reformulation of GIMVI via `genProj`. -/
theorem isGimviSol_iff_apply_eq_genProj {F g : H → H} {γ : ℝ} (hγ : 0 < γ) {wStar : H} :
    IsGimviSol Ω F g h wStar ↔ F wStar = genProj Ω h γ (F wStar - γ • g wStar) := by
  rw [isGimviSol_iff, eq_genProj_iff hφ hconv hlsc hγ]
  have hsub : F wStar - (F wStar - γ • g wStar) = γ • g wStar := by abel
  refine and_congr_right fun hwΩ ↦ and_congr_right fun hw_top ↦ ?_
  have hw_bot : h (F wStar) ≠ ⊥ := by simpa [constrainedCost_of_mem hwΩ] using hφ.ne_bot (F wStar)
  rw [iff_true_intro hw_bot, true_and]
  refine forall₂_congr fun v hvΩ ↦ ?_
  rw [hsub, real_inner_smul_left]
  have hv_bot : h v ≠ ⊥ := by simpa [constrainedCost_of_mem hvΩ] using hφ.ne_bot v
  induction hhv : h v using EReal.rec with
  | bot => exact absurd hhv hv_bot
  | top =>
    rw [EReal.coe_mul_top_of_pos hγ, EReal.coe_add_top, EReal.coe_add_top,
      ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_mul, EReal.top_sub_coe, EReal.top_sub_coe]
  | coe rv =>
    rw [← EReal.coe_toReal hw_top hw_bot]; norm_cast
    refine ⟨fun hineq ↦ by linarith [mul_le_mul_of_nonneg_left hineq hγ.le], fun hineq ↦ ?_⟩
    have hdiv := mul_le_mul_of_nonneg_left hineq (inv_pos.mpr hγ).le
    have hmul : γ⁻¹ * (γ * ⟪g wStar, v - F wStar⟫_ℝ + γ * rv - γ * (h (F wStar)).toReal) =
        ⟪g wStar, v - F wStar⟫_ℝ + rv - (h (F wStar)).toReal := by field_simp [hγ.ne']
    linarith

end GenProjProps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real-valued variational characterization of `genProj` when `h` is coerced from `h₀ : H → ℝ`. -/
theorem eq_genProj_iff_coe {Ω : Set H} {h₀ : H → ℝ}
    (hφ : TauCeti.IsProper (constrainedCost Ω fun x ↦ (h₀ x : EReal)))
    (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω (fun x ↦ (h₀ x : EReal)) p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous (constrainedCost Ω fun x ↦ (h₀ x : EReal)))
    {γ : ℝ} (hγ : 0 < γ) {w wStar : H} :
    wStar = genProj Ω (fun x ↦ (h₀ x : EReal)) γ w ↔
      wStar ∈ Ω ∧ ∀ v ∈ Ω, 0 ≤ ⟪wStar - w, v - wStar⟫_ℝ + γ * h₀ v - γ * h₀ wStar := by
  rw [eq_genProj_iff hφ hconv hlsc hγ]
  simp only [EReal.coe_ne_top, ne_eq, not_false_eq_true, true_and]
  exact and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ by norm_cast

/-- When `h = 0`, `genProj Ω 0 γ w` coincides with the Hilbert metric projection. -/
theorem genProj_zero_eq_hilbertProjection {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    genProj Ω 0 γ w = GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv w := by
  have hvar := (eq_genProj_iff (isProper_constrainedCost_zero hne)
    (convex_epigraph_constrainedCost_zero hconv) (lowerSemicontinuous_constrainedCost_zero hclosed)
    hγ (w := w) (wStar := genProj Ω 0 γ w)).mp rfl
  refine (GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv).mpr ⟨hvar.1, ?_⟩
  intro v hv; have hineq := hvar.2.2 v hv
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, EReal.coe_nonneg] at hineq
  rwa [← neg_sub w, inner_neg_left, neg_nonneg] at hineq

/-- Unmodified projection inequality in the indicator case `h = 0`. -/
theorem genProj_zero_inner_nonneg {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω)
    (hconv : Convex ℝ Ω) {γ : ℝ} (hγ : 0 < γ) (w : H) {v : H} (hv : v ∈ Ω) :
    0 ≤ ⟪w - genProj Ω 0 γ w, genProj Ω 0 γ w - v⟫_ℝ :=
  genProj_inner_nonneg_of_le (isProper_constrainedCost_zero hne)
    (convex_epigraph_constrainedCost_zero hconv)
    (lowerSemicontinuous_constrainedCost_zero hclosed) hγ w hv (by simp) (by simp)

/-- Counterexample showing `0 ≤ ⟪w - genProj Ω h γ w, genProj Ω h γ w - v⟫_ℝ` fails in
general: on `ℝ` with `Ω = Set.univ`, `h(x) = x`, `γ = 1`, `w = 0`, `v = 0`, one has
`genProj Ω h 1 0 = -1` and `⟪0 - genProj Ω h 1 0, genProj Ω h 1 0 - 0⟫_ℝ = -1 < 0`. -/
theorem not_inner_sub_genProj_nonneg_example :
    let Ω : Set ℝ := Set.univ
    let h : ℝ → EReal := fun x ↦ (x : EReal)
    TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : ℝ × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧
      (0 : ℝ) ∈ Ω ∧ genProj Ω h 1 0 = -1 ∧
      ⟪(0 : ℝ) - genProj Ω h 1 0, genProj Ω h 1 0 - 0⟫_ℝ < 0 := by
  intro Ω h
  have hφ := isProper_constrainedCost_coe Set.univ_nonempty id
  have hconv := convex_epigraph_constrainedCost_coe (convexOn_id convex_univ)
  have hlsc := lowerSemicontinuous_constrainedCost_coe_of_continuousOn isClosed_univ continuousOn_id
  have hp : (-1 : ℝ) = genProj Ω h 1 0 :=
    (eq_genProj_iff_coe hφ hconv hlsc one_pos (w := 0) (wStar := -1)).mpr
      ⟨Set.mem_univ _, fun v _ ↦ by simp only [RCLike.inner_apply, conj_trivial, id_eq]; linarith⟩
  refine ⟨hφ, hconv, hlsc, Set.mem_univ 0, hp.symm, ?_⟩
  rw [← hp]; norm_num

end GenProj

/-! ### Residual Operator `Ψ` and Monotonicity Estimates -/

section GimviResidual

/-- The GIMVI residual operator `Ψ(w) = F w - genProj Ω h γ (F w - γ • g w)`. -/
noncomputable def gimviResidual {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ω : Set H) (F g : H → H) (h : H → EReal) (γ : ℝ) (w : H) : H :=
  F w - genProj Ω h γ (F w - γ • g w)

/-- Definitional equality for `gimviResidual`. -/
theorem gimviResidual_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ω : Set H) (F g : H → H) (h : H → EReal) (γ : ℝ) (w : H) :
    gimviResidual Ω F g h γ w = F w - genProj Ω h γ (F w - γ • g w) := rfl

/-- Reduction of `gimviResidual` when `h = 0` to `F w - hilbertProjection Ω ...`. -/
theorem gimviResidual_zero_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (F g : H → H) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    gimviResidual Ω F g 0 γ w =
      F w - GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv (F w - γ • g w) := by
  rw [gimviResidual_def, genProj_zero_eq_hilbertProjection hne hclosed hconv hγ]

/-- Reduction of `gimviResidual` for `g = id` (inverse mixed variational inequality). -/
theorem gimviResidual_id_right {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ω : Set H) (F : H → H) (h : H → EReal) (γ : ℝ) (w : H) :
    gimviResidual Ω F id h γ w = F w - genProj Ω h γ (F w - γ • w) := rfl

/-- Reduction of `gimviResidual` for `g = id, h = 0` (inverse variational inequality). -/
theorem gimviResidual_id_right_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (F : H → H) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    gimviResidual Ω F id 0 γ w =
      F w - GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv (F w - γ • w) :=
  gimviResidual_zero_right hne hclosed hconv F id hγ w

/-- Reduction of `gimviResidual` for `F = id` (mixed variational inequality). -/
theorem gimviResidual_id_left {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Ω : Set H) (g : H → H) (h : H → EReal) (γ : ℝ) (w : H) :
    gimviResidual Ω id g h γ w = w - genProj Ω h γ (w - γ • g w) := rfl

/-- Reduction of `gimviResidual` for `F = id, h = 0` (variational inequality). -/
theorem gimviResidual_id_left_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (g : H → H) {γ : ℝ} (hγ : 0 < γ) (w : H) :
    gimviResidual Ω id g 0 γ w =
      w - GameTheory.hilbertProjection Ω hne hclosed.isComplete hconv (w - γ • g w) :=
  gimviResidual_zero_right hne hclosed hconv id g hγ w

/-- Sharp strong-monotonicity constant `c = λ + γ ζ - η^2 / 2 - γ^2 β^2 / 2 - 1 / 2`. -/
noncomputable def gimviC (lam η ζ β γ : ℝ) : ℝ :=
  lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2

/-- Definitional equality for `gimviC`. -/
theorem gimviC_def (lam η ζ β γ : ℝ) :
    gimviC lam η ζ β γ = lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β ^ 2 / 2 - 1 / 2 := rfl

/-- Cocoercivity constant `c₁ = c / (2 η + γ β)^2`. -/
noncomputable def gimviC1 (lam η ζ β γ : ℝ) : ℝ := gimviC lam η ζ β γ / (2 * η + γ * β) ^ 2

/-- Definitional equality for `gimviC1`. -/
theorem gimviC1_def (lam η ζ β γ : ℝ) :
    gimviC1 lam η ζ β γ = gimviC lam η ζ β γ / (2 * η + γ * β) ^ 2 := rfl

/-- When `0 ≤ β ≤ 1`, `gimviC` is at least the un-squared formula. -/
theorem gimviC_ge_paper_of_le_one {lam η ζ β γ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    lam + γ * ζ - η ^ 2 / 2 - γ ^ 2 * β / 2 - 1 / 2 ≤ gimviC lam η ζ β γ := by
  rw [gimviC_def]
  have hsq : β ^ 2 ≤ β := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)]

section ResidualBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Set H} {F g : H → H} {h : H → EReal}
  (hφ : TauCeti.IsProper (constrainedCost Ω h))
  (hconv : Convex ℝ {p : H × ℝ | constrainedCost Ω h p.1 ≤ p.2})
  (hlsc : LowerSemicontinuous (constrainedCost Ω h))
include hφ hconv hlsc

/-- `gimviResidual Ω F g h γ wStar = 0 ↔ IsGimviSol Ω F g h wStar`. -/
theorem gimviResidual_eq_zero_iff_isGimviSol {γ : ℝ} (hγ : 0 < γ) {wStar : H} :
    gimviResidual Ω F g h γ wStar = 0 ↔ IsGimviSol Ω F g h wStar := by
  rw [gimviResidual_def, sub_eq_zero, isGimviSol_iff_apply_eq_genProj hφ hconv hlsc hγ]

/-- Lipschitz norm bound for `gimviResidual Ω F g h γ`. -/
theorem norm_gimviResidual_sub_le {η β γ : ℝ} (hF : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hg : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hγ : 0 < γ) (w₁ w₂ : H) :
    ‖gimviResidual Ω F g h γ w₁ - gimviResidual Ω F g h γ w₂‖ ≤ (2 * η + γ * β) * ‖w₁ - w₂‖ := by
  rw [gimviResidual_def, gimviResidual_def]
  have hsplit : (F w₁ - genProj Ω h γ (F w₁ - γ • g w₁)) -
      (F w₂ - genProj Ω h γ (F w₂ - γ • g w₂)) =
      (F w₁ - F w₂) - (genProj Ω h γ (F w₁ - γ • g w₁) -
        genProj Ω h γ (F w₂ - γ • g w₂)) := by abel
  have hproj := norm_genProj_sub_le hφ hconv hlsc hγ (F w₁ - γ • g w₁) (F w₂ - γ • g w₂)
  have harg : ‖(F w₁ - γ • g w₁) - (F w₂ - γ • g w₂)‖ ≤ ‖F w₁ - F w₂‖ + γ * ‖g w₁ - g w₂‖ := by
    rw [show (F w₁ - γ • g w₁) - (F w₂ - γ • g w₂) = (F w₁ - F w₂) - γ • (g w₁ - g w₂) by
      rw [smul_sub]; abel]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγ.le])
  have htr := norm_sub_le (F w₁ - F w₂)
    (genProj Ω h γ (F w₁ - γ • g w₁) - genProj Ω h γ (F w₂ - γ • g w₂))
  rw [hsplit]
  calc ‖(F w₁ - F w₂) - (genProj Ω h γ (F w₁ - γ • g w₁) - genProj Ω h γ (F w₂ - γ • g w₂))‖
      ≤ ‖F w₁ - F w₂‖ + ‖genProj Ω h γ (F w₁ - γ • g w₁) - genProj Ω h γ (F w₂ - γ • g w₂)‖ :=
        htr
    _ ≤ ‖F w₁ - F w₂‖ + (‖F w₁ - F w₂‖ + γ * ‖g w₁ - g w₂‖) :=
        add_le_add le_rfl (hproj.trans harg)
    _ ≤ η * ‖w₁ - w₂‖ + (η * ‖w₁ - w₂‖ + γ * (β * ‖w₁ - w₂‖)) :=
        add_le_add (hF w₁ w₂) (add_le_add (hF w₁ w₂) (mul_le_mul_of_nonneg_left (hg w₁ w₂) hγ.le))
    _ = (2 * η + γ * β) * ‖w₁ - w₂‖ := by ring

/-- Global Lipschitz witness for `gimviResidual Ω F g h γ`. -/
theorem lipschitzWith_gimviResidual {η β γ : ℝ} (hF : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖)
    (hg : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hγ : 0 < γ) :
    LipschitzWith (Real.toNNReal (2 * η + γ * β)) (gimviResidual Ω F g h γ) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  by_cases hsub : Subsingleton H
  · rw [Subsingleton.elim w₁ w₂]; simp
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨x, y, hxy⟩ := exists_pair_ne H
    have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF x y)) hpos
    have hβ : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg x y)) hpos
    rw [Real.coe_toNNReal _ (by positivity)]
    exact norm_gimviResidual_sub_le hφ hconv hlsc hF hg hγ w₁ w₂

/-- Sharp inner-product lower bound for `gimviResidual Ω F g h γ`. -/
theorem gimviResidual_inner_ge {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar) (w : H) :
    gimviC lam η ζ β γ * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, gimviResidual Ω F g h γ w⟫_ℝ := by
  have hfix := (isGimviSol_iff_apply_eq_genProj hφ hconv hlsc hγ).mp hwStar
  set P := genProj Ω h γ
  have h1 : ‖P (F w - γ • g w) - F wStar‖ ^ 2 ≤ ‖(F w - F wStar) - γ • (g w - g wStar)‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    conv_lhs => rw [hfix]
    rw [← show (F w - γ • g w) - (F wStar - γ • g wStar) =
      (F w - F wStar) - γ • (g w - g wStar) by rw [smul_sub]; abel]
    exact norm_genProj_sub_le hφ hconv hlsc hγ _ _
  rw [norm_sub_sq_real (F w - F wStar), real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hγ.le, mul_pow] at h1
  have hF_sq : ‖F w - F wStar‖ ^ 2 ≤ η ^ 2 * ‖w - wStar‖ ^ 2 := by
    have := hF_lip w wStar; nlinarith [norm_nonneg (F w - F wStar)]
  have hg_sq : ‖g w - g wStar‖ ^ 2 ≤ β ^ 2 * ‖w - wStar‖ ^ 2 := by
    have := hg_lip w wStar; nlinarith [norm_nonneg (g w - g wStar)]
  have hP_sq : ‖P (F w - γ • g w) - F wStar‖ ^ 2 ≤
      (η ^ 2 - 2 * γ * ζ + γ ^ 2 * β ^ 2) * ‖w - wStar‖ ^ 2 := by
    nlinarith [hcoupl w wStar, sq_nonneg γ, hγ.le]
  have hsplit : gimviResidual Ω F g h γ w = (F w - F wStar) + (F wStar - P (F w - γ • g w)) := by
    rw [gimviResidual_def]; abel
  have hcs : -⟪w - wStar, F wStar - P (F w - γ • g w)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖w - wStar‖ ^ 2 + (1 / 2 : ℝ) * ‖P (F w - γ • g w) - F wStar‖ ^ 2 := by
    rw [← inner_neg_right, neg_sub]
    have := real_inner_le_norm (w - wStar) (P (F w - γ • g w) - F wStar)
    nlinarith [sq_nonneg (‖w - wStar‖ - ‖P (F w - γ • g w) - F wStar‖)]
  have hF_str : lam * ‖w - wStar‖ ^ 2 ≤ ⟪w - wStar, F w - F wStar⟫_ℝ := by
    simpa only [real_inner_comm] using hF_mon w wStar
  rw [hsplit, inner_add_right, gimviC_def]; linarith

/-- Negated inner-product upper bound for `gimviResidual Ω F g h γ`. -/
theorem gimviResidual_neg_inner_le {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar) (w : H) :
    ⟪-gimviResidual Ω F g h γ w, w - wStar⟫_ℝ ≤ -gimviC lam η ζ β γ * ‖w - wStar‖ ^ 2 := by
  have hge := gimviResidual_inner_ge hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hwStar w
  rw [inner_neg_left, real_inner_comm]; linarith

/-- Norm lower bound `gimviC * ‖w - wStar‖ ≤ ‖gimviResidual Ω F g h γ w‖`. -/
theorem gimviResidual_norm_ge {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar) (w : H) :
    gimviC lam η ζ β γ * ‖w - wStar‖ ≤ ‖gimviResidual Ω F g h γ w‖ := by
  by_cases hw : w = wStar
  · subst hw; simp [norm_nonneg]
  · have hge := gimviResidual_inner_ge hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hwStar w
    have hcs := real_inner_le_norm (w - wStar) (gimviResidual Ω F g h γ w)
    exact le_of_mul_le_mul_right (by nlinarith) (norm_sub_pos_iff.mpr hw)

/-- Cocoercivity-type quadratic bound for `gimviResidual Ω F g h γ` when `0 < gimviC`. -/
theorem gimviResidual_inner_ge_sq {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (w : H) :
    gimviC1 lam η ζ β γ * ‖gimviResidual Ω F g h γ w‖ ^ 2 ≤
      ⟪w - wStar, gimviResidual Ω F g h γ w⟫_ℝ := by
  have hzero := (gimviResidual_eq_zero_iff_isGimviSol hφ hconv hlsc hγ).mpr hwStar
  by_cases hw : w = wStar
  · subst hw; simp [hzero]
  · have hpos : 0 < ‖w - wStar‖ := norm_sub_pos_iff.mpr hw
    have hη_nn : 0 ≤ η := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hF_lip w wStar)) hpos
    have hβ_nn : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg_lip w wStar)) hpos
    have hη_pos : 0 < η := by
      by_contra hle; push Not at hle
      have hη0 : η = 0 := le_antisymm hle hη_nn
      have hF0 : F w - F wStar = 0 :=
        norm_le_zero_iff.mp ((hF_lip w wStar).trans_eq (by rw [hη0, zero_mul]))
      have hlam0 : lam ≤ 0 := nonpos_of_mul_nonpos_left
        (by simpa [hF0] using hF_mon w wStar) (sq_pos_of_pos hpos)
      have hζ0 : ζ ≤ 0 := nonpos_of_mul_nonpos_left
        (by simpa [hF0] using hcoupl w wStar) (sq_pos_of_pos hpos)
      have hγζ : γ * ζ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ.le hζ0
      rw [gimviC_def, hη0] at hc
      nlinarith [sq_nonneg γ, sq_nonneg β]
    have hden_pos : 0 < 2 * η + γ * β := by positivity
    have hlip := norm_gimviResidual_sub_le hφ hconv hlsc hF_lip hg_lip hγ w wStar
    rw [hzero, sub_zero] at hlip
    have hsq : ‖gimviResidual Ω F g h γ w‖ ^ 2 ≤
        ‖w - wStar‖ ^ 2 * (2 * η + γ * β) ^ 2 := by
      nlinarith [norm_nonneg (gimviResidual Ω F g h γ w)]
    have hdiv : ‖gimviResidual Ω F g h γ w‖ ^ 2 / (2 * η + γ * β) ^ 2 ≤ ‖w - wStar‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hden_pos)).mpr hsq
    calc gimviC1 lam η ζ β γ * ‖gimviResidual Ω F g h γ w‖ ^ 2
        = gimviC lam η ζ β γ * (‖gimviResidual Ω F g h γ w‖ ^ 2 / (2 * η + γ * β) ^ 2) := by
          rw [gimviC1_def]; ring
      _ ≤ gimviC lam η ζ β γ * ‖w - wStar‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hc.le
      _ ≤ ⟪w - wStar, gimviResidual Ω F g h γ w⟫_ℝ :=
          gimviResidual_inner_ge hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hwStar w

/-- Combined residual estimates for `gimviResidual Ω F g h γ` when `0 < gimviC`. -/
theorem gimviResidual_estimates {lam η ζ β γ : ℝ}
    (hF_lip : ∀ w v : H, ‖F w - F v‖ ≤ η * ‖w - v‖) (hF_mon : IsStronglyMonotoneOperator lam F)
    (hg_lip : ∀ w v : H, ‖g w - g v‖ ≤ β * ‖w - v‖) (hcoupl : IsStronglyCoupledMonotone ζ F g)
    (hγ : 0 < γ) (hc : 0 < gimviC lam η ζ β γ) {wStar : H} (hwStar : IsGimviSol Ω F g h wStar)
    (w : H) :
    gimviC1 lam η ζ β γ * ‖gimviResidual Ω F g h γ w‖ ^ 2 ≤
        ⟪w - wStar, gimviResidual Ω F g h γ w⟫_ℝ ∧
      gimviC lam η ζ β γ * ‖w - wStar‖ ≤ ‖gimviResidual Ω F g h γ w‖ ∧
      ⟪-gimviResidual Ω F g h γ w, w - wStar⟫_ℝ ≤ -gimviC lam η ζ β γ * ‖w - wStar‖ ^ 2 :=
  ⟨gimviResidual_inner_ge_sq hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hc hwStar w,
   gimviResidual_norm_ge hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hwStar w,
   gimviResidual_neg_inner_le hφ hconv hlsc hF_lip hF_mon hg_lip hcoupl hγ hwStar w⟩

end ResidualBounds

private lemma lineZero_props :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω := by
  refine ⟨⟨0, rfl⟩, isClosed_eq (EuclideanSpace.proj (ι := Fin 2) 0).continuous continuous_const,
    fun x hx y hy a b _ _ _ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]; ring

/-- Counterexample demonstrating that all three residual estimates fail when `β` is not squared
in `c = λ + γ ζ - η^2 / 2 - γ^2 β / 2 - 1 / 2`. -/
theorem gimviResidual_paper_c_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[40 * x 0 - 30 * x 1, 30 * x 0 + 40 * x 1]
    let h : EuclideanSpace ℝ (Fin 2) → EReal := 0
    let γ : ℝ := 1 / 5
    let cPaper : ℝ := 1 + γ * 40 - 1 ^ 2 / 2 - γ ^ 2 * 50 / 2 - 1 / 2
    let c1Paper : ℝ := cPaper / (2 * 1 + γ * 50) ^ 2
    let w : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧ IsStronglyMonotoneOperator 1 F ∧
      (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧ (∀ u v, ‖g u - g v‖ ≤ 50 * ‖u - v‖) ∧
      IsStronglyCoupledMonotone 40 F g ∧ (∃! w', IsGimviSol Ω F g h w') ∧ IsGimviSol Ω F g h 0 ∧
      0 < cPaper ∧ ‖gimviResidual Ω F g h γ w‖ < cPaper * ‖w - 0‖ ∧
      -cPaper * ‖w - 0‖ ^ 2 < ⟪-gimviResidual Ω F g h γ w, w - 0⟫_ℝ ∧
      ⟪w - 0, gimviResidual Ω F g h γ w⟫_ℝ < c1Paper * ‖gimviResidual Ω F g h γ w‖ ^ 2 := by
  intro Ω F g h γ cPaper c1Paper w
  obtain ⟨hne, hclosed, hconv⟩ := lineZero_props
  have hg_sub (u v : EuclideanSpace ℝ (Fin 2)) : g u - g v = g (u - v) := by
    ext i; fin_cases i <;> simp [g] <;> ring
  have hg_norm (u : EuclideanSpace ℝ (Fin 2)) : ‖g u‖ = 50 * ‖u‖ := by
    have : ‖g u‖ ^ 2 = (50 * ‖u‖) ^ 2 := by
      have h1 := EuclideanSpace.real_norm_sq_eq (g u)
      have h2 := EuclideanSpace.real_norm_sq_eq u
      rw [mul_pow, h1, h2, Fin.sum_univ_two, Fin.sum_univ_two]; simp [g]; ring
    nlinarith [norm_nonneg (g u), norm_nonneg u]
  have hcoupl : IsStronglyCoupledMonotone 40 F g := fun u v ↦ by
    rw [hg_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    simp_rw [Fin.sum_univ_two]
    simp only [F, id_eq, g, Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]; nlinarith
  have hsol_iff (w' : EuclideanSpace ℝ (Fin 2)) : IsGimviSol Ω F g h w' ↔ w' = 0 := by
    rw [isGimviSol_iff]
    refine ⟨fun ⟨hw0, _, _, hvi⟩ ↦ ?_, fun h0 ↦ by
      subst h0; exact ⟨rfl, by simp [h], by simp [h], fun v _ ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g, h]⟩⟩
    have h0 := hvi !₂[0, 0] rfl
    simp only [h, Pi.zero_apply, add_zero, sub_zero, EReal.coe_nonneg] at h0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    have hw0' : w' 0 = 0 := hw0
    simp only [F, id_eq, g, hw0', mul_zero, zero_sub, sub_zero, Fin.isValue, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h0
    have hw1 : w' 1 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  have hproj_w : genProj Ω h γ (F w - γ • g w) = !₂[0, -6] := by
    rw [genProj_zero_eq_hilbertProjection hne hclosed hconv (by norm_num : 0 < γ)]
    refine ((GameTheory.eq_hilbertProjection_iff hne hclosed.isComplete hconv).mpr ⟨rfl, ?_⟩).symm
    intro v hv; have hv0 : v 0 = 0 := hv
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [F, g, w, γ, hv0]; norm_num
  have hres : gimviResidual Ω F g h γ w = !₂[1, 6] := by
    rw [gimviResidual_def, hproj_w]; ext i; fin_cases i <;> simp [F, w]
  have hnw : ‖w - 0‖ = 1 := by
    have : ‖w - 0‖ ^ 2 = 1 := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [w]
    nlinarith [norm_nonneg (w - 0)]
  have hnres : ‖gimviResidual Ω F g h γ w‖ ^ 2 = 37 := by
    rw [hres, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hin : ⟪w - 0, gimviResidual Ω F g h γ w⟫_ℝ = 1 := by
    rw [hres, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp [w]
  refine ⟨hne, hclosed, hconv, isProper_constrainedCost_zero hne,
    convex_epigraph_constrainedCost_zero hconv, lowerSemicontinuous_constrainedCost_zero hclosed,
    fun u v ↦ by simp [F], fun u v ↦ by simp [F], fun u v ↦ by rw [hg_sub, hg_norm], hcoupl,
    ⟨0, (hsol_iff 0).mpr rfl, fun y hy ↦ (hsol_iff y).mp hy⟩, (hsol_iff 0).mpr rfl,
    by norm_num [cPaper, γ], ?_, ?_, ?_⟩
  · have hcpos : 0 < cPaper := by norm_num [cPaper, γ]
    have hsq : ‖gimviResidual Ω F g h γ w‖ ^ 2 < (cPaper * ‖w - 0‖) ^ 2 := by
      rw [hnres, hnw]; norm_num [cPaper, γ]
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (mul_nonneg hcpos.le (norm_nonneg (w - 0))) hge 2]
  · rw [inner_neg_left, real_inner_comm, hin, hnw]; norm_num [cPaper, γ]
  · rw [hin, hnres]; norm_num [c1Paper, cPaper, γ]

/-- Counterexample showing global strong monotonicity of `F` cannot be replaced by strong
monotonicity of `F` on `Ω` alone. -/
theorem not_gimviResidual_estimates_of_only_on_domain :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0}
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[-x 0, x 1]
    let h : EuclideanSpace ℝ (Fin 2) → EReal := 0
    Ω.Nonempty ∧ IsClosed Ω ∧ Convex ℝ Ω ∧ TauCeti.IsProper (constrainedCost Ω h) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | constrainedCost Ω h p.1 ≤ p.2} ∧
      LowerSemicontinuous (constrainedCost Ω h) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Ω 1 F ∧ (∀ u v, ‖F u - F v‖ ≤ 1 * ‖u - v‖) ∧
      IsStronglyCoupledMonotone 1 F F ∧ (∃! w', IsGimviSol Ω F F h w') ∧
      IsGimviSol Ω F F h 0 ∧ 0 < gimviC 1 1 1 1 1 ∧
      ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0, gimviResidual Ω F F h 1 !₂[1, 0]⟫_ℝ < 0 := by
  intro Ω F h
  obtain ⟨hne, hclosed, hconv⟩ := lineZero_props
  have hF_sub (u v : EuclideanSpace ℝ (Fin 2)) : F u - F v = F (u - v) := by
    ext i; fin_cases i <;> simp [F]; ring
  have hF_norm (u : EuclideanSpace ℝ (Fin 2)) : ‖F u‖ = ‖u‖ := by
    have : ‖F u‖ ^ 2 = ‖u‖ ^ 2 := by
      have h1 := EuclideanSpace.real_norm_sq_eq (F u)
      have h2 := EuclideanSpace.real_norm_sq_eq u
      rw [h1, h2, Fin.sum_univ_two, Fin.sum_univ_two]; simp [F]
    nlinarith [norm_nonneg (F u), norm_nonneg u]
  have hF_on : GameTheory.IsStronglyMonotoneOperatorOn Ω 1 F := fun u hu v hv ↦ by
    have hu0 : u 0 = 0 := hu; have hv0 : v 0 = 0 := hv
    rw [hF_sub, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]
    simp_rw [Fin.sum_univ_two]; simp [F, hu0, hv0]
  have hsol_iff (w' : EuclideanSpace ℝ (Fin 2)) : IsGimviSol Ω F F h w' ↔ w' = 0 := by
    rw [isGimviSol_iff]
    refine ⟨fun ⟨hw0, _, _, hvi⟩ ↦ ?_, fun h0 ↦ by
      subst h0; exact ⟨by simp [Ω, F], by simp [h], by simp [h], fun v _ ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [F, h]⟩⟩
    have hw0'' : w' 0 = 0 := by simpa [Ω, F] using hw0
    have h0 := hvi 0 rfl
    simp only [h, Pi.zero_apply, add_zero, sub_zero, EReal.coe_nonneg] at h0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp only [F, hw0'', neg_zero, zero_sub, Fin.isValue, PiLp.neg_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at h0
    have hw1 : w' 1 = 0 := by nlinarith
    ext i; fin_cases i <;> assumption
  have hproj : genProj Ω h 1 (F !₂[1, 0] - (1 : ℝ) • F !₂[1, 0]) = 0 := by
    rw [one_smul, sub_self, genProj_zero_eq_hilbertProjection hne hclosed hconv one_pos,
      GameTheory.hilbertProjection_eq_self hne hclosed.isComplete hconv rfl]
  have hres : gimviResidual Ω F F h 1 !₂[1, 0] = !₂[-1, 0] := by
    rw [gimviResidual_def, hproj, sub_zero]; ext i; fin_cases i <;> simp [F]
  refine ⟨hne, hclosed, hconv, isProper_constrainedCost_zero hne,
    convex_epigraph_constrainedCost_zero hconv, lowerSemicontinuous_constrainedCost_zero hclosed,
    hF_on, fun u v ↦ by rw [hF_sub, hF_norm, one_mul],
    fun u v ↦ by rw [hF_sub, real_inner_self_eq_norm_sq, hF_norm, one_mul],
    ⟨0, (hsol_iff 0).mpr rfl, fun y hy ↦ (hsol_iff y).mp hy⟩, (hsol_iff 0).mpr rfl,
    by norm_num [gimviC], ?_⟩
  rw [hres, sub_zero, PiLp.inner_apply, Fin.sum_univ_two]; simp

end GimviResidual

end Papers.arxiv_2602_11817
