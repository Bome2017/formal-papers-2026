module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Papers.arxiv_2607_23902.CoarseGrainingSymbolization
public import Papers.arxiv_2607_23902.WaveMemoryErasure

import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Autonomous Closure and Physically Internalized Transition Selection

Develops the autonomous closure criterion separating externally driven or externally interpreted
physical dynamics from closed physical computation: tripartite reservoir--readout--auxiliary state
decompositions, memoryless and stateful internal readout updates, action-map factorization and
multi-step autonomous operation schedules, conversion of externally controlled transition
preservation into internal state-dependent transition selection, a period-two toggle controller
separating closure from computational richness, deterministic and stochastic joint basin
realizations via Markov kernel pullbacks, operation-selection confusion matrices and the one-sided
conditional Shannon entropy diagnostic, nontrivial operation selection versus passive feedback, and
strict hierarchy separation on the stroboscopic Bessel walker.

## Main declarations

- `Papers.arxiv_2607_23902.tripartiteReadoutProj`,
  `Papers.arxiv_2607_23902.readoutFromSubsystems`,
  `Papers.arxiv_2607_23902.statefulReadoutStep`,
  `Papers.arxiv_2607_23902.closedLoopMap_iterate_eq_applySchedule`.
- `Papers.arxiv_2607_23902.implementsClosedControlledOn_of_preservesControlledOn`,
  `Papers.arxiv_2607_23902.implementsClosedComputationOn_of_preservesControlledOn`,
  `Papers.arxiv_2607_23902.closedLoopMap_iterate_proj_eq_of_preservesControlledOn`.
- `Papers.arxiv_2607_23902.toggleController`, `Papers.arxiv_2607_23902.toggleOpStep`,
  `Papers.arxiv_2607_23902.toggleClosedStep`,
  `Papers.arxiv_2607_23902.toggleClosedStep_closed_autonomous_period_two`.
- `Papers.arxiv_2607_23902.IsClosedBasinRealization`,
  `Papers.arxiv_2607_23902.IsNeighborhoodClosedBasinRealization`,
  `Papers.arxiv_2607_23902.closedLoopKernel`,
  `Papers.arxiv_2607_23902.IsStochasticClosedRealization`.
- `Papers.arxiv_2607_23902.opConfusionEntry`, `Papers.arxiv_2607_23902.HasReliableOpClosure`,
  `Papers.arxiv_2607_23902.condEntropy_op_eq_zero_of_closed`,
  `Papers.arxiv_2607_23902.not_closed_deterministic_of_condEntropy_pos`,
  `Papers.arxiv_2607_23902.condEntropy_const_schedule_eq_zero`,
  `Papers.arxiv_2607_23902.exists_bool_condEntropy_zero_without_nontrivial_selection`.
- `Papers.arxiv_2607_23902.hasNontrivialOperationSelection_iff_nontrivial_range`,
  `Papers.arxiv_2607_23902.closedLoopMap_eq_single_of_not_nontrivial`,
  `Papers.arxiv_2607_23902.not_autonomous_of_same_state_distinct_step`,
  `Papers.arxiv_2607_23902.exists_memory_without_transition_preservation`,
  `Papers.arxiv_2607_23902.walkerControlledStep_preservesControlledOn_phase`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §VII (`\label{sec:closure}`, Eqs. (29)--(33),
Criterion `[Closure]`, and the period-two controller Remark at lines 829--840) and
`s5_closureAutonomy.tex` (`\label{sec:S5}`, §§A5.1--A5.12, Proposition in §A5.9, and hierarchy
separation in §§A5.10--A5.11).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_23902

open InformationTheory MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real

universe u v w

/-! ### Tripartite Physical Decomposition, Readout Dynamics, and Autonomous Schedules -/

/-- Projection $p_Y(x_R, x_Y, x_Z) = x_Y$ onto the readout factor of $X_R \times X_Y \times X_Z$. -/
def tripartiteReadoutProj {X_R X_Y X_Z : Type*} (x : X_R × X_Y × X_Z) : X_Y := x.2.1
lemma tripartiteReadoutProj_def {X_R X_Y X_Z : Type*} (x : X_R × X_Y × X_Z) :
    tripartiteReadoutProj x = x.2.1 := rfl
@[simp, grind =] lemma tripartiteReadoutProj_mk {X_R X_Y X_Z : Type*}
    (x_R : X_R) (x_Y : X_Y) (x_Z : X_Z) : tripartiteReadoutProj (x_R, x_Y, x_Z) = x_Y := rfl

/-- Memoryless internal readout $y = D(x_R, x_Z)$ from reservoir and auxiliary variables. -/
def readoutFromSubsystems {X_R X_Y X_Z : Type*}
    (D : X_R × X_Z → X_Y) (x : X_R × X_Y × X_Z) : X_Y := D (x.1, x.2.2)
lemma readoutFromSubsystems_def {X_R X_Y X_Z : Type*}
    (D : X_R × X_Z → X_Y) (x : X_R × X_Y × X_Z) : readoutFromSubsystems D x = D (x.1, x.2.2) := rfl
@[simp, grind =] lemma readoutFromSubsystems_mk {X_R X_Y X_Z : Type*}
    (D : X_R × X_Z → X_Y) (x_R : X_R) (x_Y : X_Y) (x_Z : X_Z) :
    readoutFromSubsystems D (x_R, x_Y, x_Z) = D (x_R, x_Z) := rfl

/-- On $U$ where $x_Y = D(x_R, x_Z)$, `tripartiteReadoutProj` agrees with `readoutFromSubsystems`.
-/
theorem closedLoopMap_eqOn_of_tripartite_readout {X_R X_Y X_Z 𝓞 : Type*}
    (F : 𝓞 → X_R × X_Y × X_Z → X_R × X_Y × X_Z) (D : X_R × X_Z → X_Y) (C : X_Y → 𝓞)
    {U : Set (X_R × X_Y × X_Z)}
    (hD : ∀ x ∈ U, tripartiteReadoutProj x = readoutFromSubsystems D x) :
    Set.EqOn (closedLoopMap F tripartiteReadoutProj C)
      (closedLoopMap F (readoutFromSubsystems D) C) U := fun x hx ↦ by
  rw [closedLoopMap_def, closedLoopMap_def, hD x hx]

section ClosedLoopFactorization

variable {X : Type u} {X_Y : Type v} {𝓞 : Type w}

/-- Coupled stateful readout step $(x, y) \mapsto (F_{C(y)}(x), R(x, y))$ on $X \times X_Y$. -/
def statefulReadoutStep (F : 𝓞 → X → X) (C : X_Y → 𝓞) (R : X → X_Y → X_Y)
    (p : X × X_Y) : X × X_Y := (F (C p.2) p.1, R p.1 p.2)
lemma statefulReadoutStep_def (F : 𝓞 → X → X) (C : X_Y → 𝓞) (R : X → X_Y → X_Y) (p : X × X_Y) :
    statefulReadoutStep F C R p = (F (C p.2) p.1, R p.1 p.2) := rfl
@[simp, grind =] lemma statefulReadoutStep_fst (F : 𝓞 → X → X) (C : X_Y → 𝓞) (R : X → X_Y → X_Y)
    (p : X × X_Y) : (statefulReadoutStep F C R p).1 = F (C p.2) p.1 := rfl
@[simp, grind =] lemma statefulReadoutStep_snd (F : 𝓞 → X → X) (C : X_Y → 𝓞) (R : X → X_Y → X_Y)
    (p : X × X_Y) : (statefulReadoutStep F C R p).2 = R p.1 p.2 := rfl

/-- `statefulReadoutStep` equals `closedLoopMap` on $X \times X_Y$ with projection `Prod.snd`. -/
theorem statefulReadoutStep_eq_closedLoopMap (F : 𝓞 → X → X) (C : X_Y → 𝓞) (R : X → X_Y → X_Y) :
    statefulReadoutStep F C R =
      closedLoopMap (fun o (p : X × X_Y) ↦ (F o p.1, R p.1 p.2)) Prod.snd C := by
  funext p; rw [statefulReadoutStep_def, closedLoopMap_def]

/-- Concatenating two finite operation schedules applies the first schedule then the second. -/
theorem applySchedule_append {S : Type u} {Op : Type v}
    (step : Op → S → S) (ops₁ ops₂ : List Op) (s : S) :
    applySchedule step (ops₁ ++ ops₂) s = applySchedule step ops₂ (applySchedule step ops₁ s) := by
  induction ops₁ generalizing s with
  | nil => simp
  | cons o ops₁ ih => simp [ih]

/-- Iterating $\Phi = F_{C \circ p_Y}$ for $n$ steps equals applying the internally generated
operation sequence $o_k = C(p_Y(\Phi^k(x_0)))$ ($0 \le k < n$). -/
theorem closedLoopMap_iterate_eq_applySchedule
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (n : ℕ) (x₀ : X) :
    (closedLoopMap F p_Y C)^[n] x₀ = applySchedule F
      (List.ofFn fun k : Fin n ↦ C (p_Y ((closedLoopMap F p_Y C)^[k.1] x₀))) x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, applySchedule_append, Fin.val_last]
    simp only [Fin.val_castSucc, ← ih, applySchedule_cons, applySchedule_nil, ← closedLoopMap_def,
      Function.iterate_succ_apply']

end ClosedLoopFactorization

/-! ### Conversion of External Control into Internal Transition Selection -/

section InternalControlSelection

variable {X : Type u} {X_Y : Type v} {𝓞 : Type w} {𝓤 A : Type*}
  {F : 𝓞 → X → X} {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {proj : X → A} {U : Set X}

/-- External controlled transition preservation `PreservesControlledOn` converts under any internal
readout $p_Y$ and controller $C$ into `ImplementsClosedControlledOn`. -/
theorem implementsClosedControlledOn_of_preservesControlledOn
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (hCtrl : PreservesControlledOn F G Θ proj U) :
    ImplementsClosedControlledOn F p_Y C G Θ proj U := by
  rw [preservesControlledOn_iff] at hCtrl; rw [implementsClosedControlledOn_iff]
  exact fun x hx ↦ hCtrl (C (p_Y x)) x hx

/-- When $G_{\Theta(C(y))} = G_0$ on $p_Y(U)$, `ImplementsClosedControlledOn` specializes to
`ImplementsClosedComputationOn` for $G_0$. -/
theorem implementsClosedComputationOn_of_implementsClosedControlledOn
    {p_Y : X → X_Y} {C : X_Y → 𝓞} {G₀ : A → A} (hG₀ : ∀ y ∈ p_Y '' U, G (Θ (C y)) = G₀)
    (hClosed : ImplementsClosedControlledOn F p_Y C G Θ proj U) :
    ImplementsClosedComputationOn F p_Y C G₀ proj U := by
  rw [implementsClosedControlledOn_iff] at hClosed; rw [implementsClosedComputationOn_iff]
  intro x hx; rw [hClosed x hx, hG₀ (p_Y x) ⟨x, hx, rfl⟩]

/-- `PreservesControlledOn` with $G_{\Theta(C(y))} = G_0$ across $y \in p_Y(U)$ implies
`ImplementsClosedComputationOn` for $G_0$. -/
theorem implementsClosedComputationOn_of_preservesControlledOn
    {p_Y : X → X_Y} {C : X_Y → 𝓞} {G₀ : A → A}
    (hG₀ : ∀ y ∈ p_Y '' U, G (Θ (C y)) = G₀) (hCtrl : PreservesControlledOn F G Θ proj U) :
    ImplementsClosedComputationOn F p_Y C G₀ proj U :=
  implementsClosedComputationOn_of_implementsClosedControlledOn hG₀
    (implementsClosedControlledOn_of_preservesControlledOn p_Y C hCtrl)

/-- Operation-wise forward invariance of $U$ implies forward invariance under `closedLoopMap`. -/
theorem mapsTo_closedLoopMap (p_Y : X → X_Y) (C : X_Y → 𝓞)
    (hMaps : ∀ o : 𝓞, Set.MapsTo (F o) U U) :
    Set.MapsTo (closedLoopMap F p_Y C) U U := fun x hx ↦ by
  rw [closedLoopMap_def]; exact hMaps (C (p_Y x)) hx

/-- Under forward invariance of $U$ and `ImplementsClosedControlledOn`, $n$ autonomous steps
commute with the internally selected abstract schedule. -/
theorem closedLoopMap_iterate_proj_eq_of_implementsClosedControlledOn
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hMaps : Set.MapsTo (closedLoopMap F p_Y C) U U)
    (hClosed : ImplementsClosedControlledOn F p_Y C G Θ proj U) (n : ℕ) {x₀ : X} (hx₀ : x₀ ∈ U) :
    proj ((closedLoopMap F p_Y C)^[n] x₀) = applySchedule G
      (List.ofFn fun k : Fin n ↦ Θ (C (p_Y ((closedLoopMap F p_Y C)^[k.1] x₀)))) (proj x₀) := by
  rw [implementsClosedControlledOn_iff] at hClosed
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', closedLoopMap_def, hClosed _ (hMaps.iterate n hx₀), ih,
      List.ofFn_succ', List.concat_eq_append, applySchedule_append, Fin.val_last]
    simp only [Fin.val_castSucc, applySchedule_cons, applySchedule_nil]

/-- Under `∀ o, Set.MapsTo (F o) U U` and `PreservesControlledOn`, $n$ autonomous closed-loop steps
commute with the internally selected abstract transition sequence. -/
theorem closedLoopMap_iterate_proj_eq_of_preservesControlledOn
    (p_Y : X → X_Y) (C : X_Y → 𝓞) (hMaps : ∀ o : 𝓞, Set.MapsTo (F o) U U)
    (hCtrl : PreservesControlledOn F G Θ proj U) (n : ℕ) {x₀ : X} (hx₀ : x₀ ∈ U) :
    proj ((closedLoopMap F p_Y C)^[n] x₀) = applySchedule G
      (List.ofFn fun k : Fin n ↦ Θ (C (p_Y ((closedLoopMap F p_Y C)^[k.1] x₀)))) (proj x₀) :=
  closedLoopMap_iterate_proj_eq_of_implementsClosedControlledOn (mapsTo_closedLoopMap p_Y C hMaps)
    (implementsClosedControlledOn_of_preservesControlledOn p_Y C hCtrl) n hx₀

/-- Forward invariance of $U$ and `ImplementsClosedComputationOn` imply
`PreservesFiniteHorizonOn`. -/
theorem preservesFiniteHorizonOn_closedLoopMap {p_Y : X → X_Y} {C : X_Y → 𝓞} {G₀ : A → A}
    (hMaps : Set.MapsTo (closedLoopMap F p_Y C) U U)
    (hClosed : ImplementsClosedComputationOn F p_Y C G₀ proj U) (T : ℕ) :
    PreservesFiniteHorizonOn (closedLoopMap F p_Y C) G₀ proj U T := by
  refine preservesFiniteHorizonOn_of_preservesTransitionsOn hMaps ?_ T
  rw [preservesTransitionsOn_iff]; rw [implementsClosedComputationOn_iff] at hClosed
  intro x hx; rw [closedLoopMap_def]; exact hClosed x hx

end InternalControlSelection

/-! ### Closure Versus Computational Power: Two-State Period-Two Toggle Controller -/

/-- Two-state controller $C : \mathrm{Bool} \to \mathcal{O}$ mapping `false` to
$o_{\mathrm{normal}}$ and `true` to $o_\pi$. -/
def toggleController : Bool → WalkerOperation
  | false => .normal
  | true => .phaseShift
lemma toggleController_def (b : Bool) :
    toggleController b = match b with | false => .normal | true => .phaseShift := rfl
@[simp, grind =] lemma toggleController_false : toggleController false = .normal := rfl
@[simp, grind =] lemma toggleController_true : toggleController true = .phaseShift := rfl

/-- Two-state operation step setting the state to `true` under $o_{\mathrm{normal}}$ and `false`
under $o_\pi$. -/
def toggleOpStep : WalkerOperation → Bool → Bool
  | .normal => fun _ ↦ true
  | .phaseShift => fun _ ↦ false
lemma toggleOpStep_def (o : WalkerOperation) (b : Bool) :
    toggleOpStep o b = match o with | .normal => true | .phaseShift => false := by cases o <;> rfl
@[simp, grind =] lemma toggleOpStep_normal (b : Bool) : toggleOpStep .normal b = true := rfl
@[simp, grind =] lemma toggleOpStep_phaseShift (b : Bool) :
    toggleOpStep .phaseShift b = false := rfl

/-- Autonomous closed-loop evolution $\Phi = F_{C \circ \mathrm{id}}$ of the toggle controller. -/
def toggleClosedStep : Bool → Bool := closedLoopMap toggleOpStep id toggleController
lemma toggleClosedStep_def (b : Bool) :
    toggleClosedStep b = closedLoopMap toggleOpStep id toggleController b := rfl
@[simp, grind =] lemma toggleClosedStep_apply (b : Bool) : toggleClosedStep b = !b := by
  cases b <;> rw [toggleClosedStep_def, closedLoopMap_def] <;> rfl

/-- Each step of `toggleClosedStep` flips the selected operation $o_{\mathrm{normal}}
\leftrightarrow o_\pi$. -/
theorem toggleController_toggleClosedStep_ne (b : Bool) :
    toggleController (toggleClosedStep b) ≠ toggleController b := by cases b <;> decide

/-- The alternating two-state controller satisfies `ImplementsClosedComputationOn` for `Bool.not`
and `HasNontrivialOperationSelection`, yet realizes only a trivial period-two cycle. -/
theorem toggleClosedStep_closed_autonomous_period_two :
    ImplementsClosedComputationOn toggleOpStep id toggleController Bool.not id Set.univ ∧
      HasNontrivialOperationSelection toggleController ∧
      (∀ b : Bool, toggleClosedStep^[2] b = b ∧ toggleClosedStep b ≠ b) :=
  ⟨(implementsClosedComputationOn_iff ..).mpr fun b _ ↦ by cases b <;> rfl,
    (hasNontrivialOperationSelection_iff _).mpr ⟨false, true, by decide⟩,
    fun b ↦ by cases b <;> simp [Function.iterate_succ_apply']⟩

/-! ### Basin-Level Closed Finite-State Realization and Stochastic Closed-Loop Kernel -/

section BasinAndKernelRealization

variable {X A X_Y L 𝓞 𝓤 : Type*}

/-- Joint deterministic basin closure
$F_{c(\ell)}(B_a \cap p_Y^{-1}(Y_\ell)) \subseteq B_{G_{\Theta(c(\ell))}(a)}$. -/
def IsClosedBasinRealization (𝓑 : BasinRealization X A) (𝓨 : BasinRealization X_Y L)
    (p_Y : X → X_Y) (F : 𝓞 → X → X) (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) : Prop :=
  ∀ (a : A) (ℓ : L),
    F (c_basin ℓ) '' (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆ 𝓑.basin (G (Θ (c_basin ℓ)) a)
@[simp, grind =] lemma isClosedBasinRealization_iff (𝓑 : BasinRealization X A)
    (𝓨 : BasinRealization X_Y L) (p_Y : X → X_Y) (F : 𝓞 → X → X) (G : 𝓤 → A → A)
    (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) : IsClosedBasinRealization 𝓑 𝓨 p_Y F G Θ c_basin ↔
      ∀ (a : A) (ℓ : L), F (c_basin ℓ) '' (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆
        𝓑.basin (G (Θ (c_basin ℓ)) a) := Iff.rfl

/-- Disjoint abstract basins and basin-constant selection $C(y) = c(\ell)$ on $Y_\ell$ yield
`ImplementsClosedControlledOn` on `𝓑.domain ∩ p_Y ⁻¹' 𝓨.domain` under `𝓑.inducedProj`. -/
theorem implementsClosedControlledOn_of_isClosedBasinRealization [Nonempty A]
    {𝓑 : BasinRealization X A} {𝓨 : BasinRealization X_Y L} {p_Y : X → X_Y} {C : X_Y → 𝓞}
    {F : 𝓞 → X → X} {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {c_basin : L → 𝓞}
    (hDisj : Pairwise fun a b ↦ Disjoint (𝓑.basin a) (𝓑.basin b))
    (hC : ∀ (ℓ : L), ∀ y ∈ 𝓨.basin ℓ, C y = c_basin ℓ)
    (hClosed : IsClosedBasinRealization 𝓑 𝓨 p_Y F G Θ c_basin) :
    Set.MapsTo (closedLoopMap F p_Y C) (𝓑.domain ∩ p_Y ⁻¹' 𝓨.domain) 𝓑.domain ∧
      ImplementsClosedControlledOn F p_Y C G Θ 𝓑.inducedProj (𝓑.domain ∩ p_Y ⁻¹' 𝓨.domain) := by
  rw [isClosedBasinRealization_iff] at hClosed; refine ⟨fun x ⟨hxB, hxY⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, hxa⟩ := (𝓑.mem_domain_iff x).mp hxB
    obtain ⟨ℓ, hyℓ⟩ := (𝓨.mem_domain_iff (p_Y x)).mp hxY
    rw [closedLoopMap_def, hC ℓ (p_Y x) hyℓ]
    exact (𝓑.mem_domain_iff _).mpr ⟨G (Θ (c_basin ℓ)) a, hClosed a ℓ ⟨x, ⟨hxa, hyℓ⟩, rfl⟩⟩
  · rw [implementsClosedControlledOn_iff]; rintro x ⟨hxB, hxY⟩
    obtain ⟨a, hxa⟩ := (𝓑.mem_domain_iff x).mp hxB
    obtain ⟨ℓ, hyℓ⟩ := (𝓨.mem_domain_iff (p_Y x)).mp hxY
    rw [hC ℓ (p_Y x) hyℓ, 𝓑.inducedProj_eq_of_mem hDisj hxa,
      𝓑.inducedProj_eq_of_mem hDisj (hClosed a ℓ ⟨x, ⟨hxa, hyℓ⟩, rfl⟩)]

/-- Finite-resolution neighborhood joint basin closure
$F_{c(\ell)}(N_{\varepsilon_X}(B_a \cap p_Y^{-1}(Y_\ell))) \subseteq
N_{\varepsilon_X}(B_{G_{\Theta(c(\ell))}(a)})$. -/
def IsNeighborhoodClosedBasinRealization [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (𝓨 : BasinRealization X_Y L) (p_Y : X → X_Y)
    (F : 𝓞 → X → X) (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) (ε_X : ℝ) : Prop :=
  ∀ (a : A) (ℓ : L), F (c_basin ℓ) '' Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆
    Metric.cthickening ε_X (𝓑.basin (G (Θ (c_basin ℓ)) a))
@[simp, grind =] lemma isNeighborhoodClosedBasinRealization_iff [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (𝓨 : BasinRealization X_Y L) (p_Y : X → X_Y)
    (F : 𝓞 → X → X) (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) (ε_X : ℝ) :
    IsNeighborhoodClosedBasinRealization 𝓑 𝓨 p_Y F G Θ c_basin ε_X ↔
      ∀ (a : A) (ℓ : L),
        F (c_basin ℓ) '' Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆
          Metric.cthickening ε_X (𝓑.basin (G (Θ (c_basin ℓ)) a)) := Iff.rfl

/-- Contraction of $N_{\varepsilon_X}(B_a \cap p_Y^{-1}(Y_\ell))$ into $B_{G_{\Theta(c(\ell))}(a)}$
implies both exact and neighborhood joint basin closure. -/
theorem isNeighborhoodClosedBasinRealization_of_thickening_mapsTo_basin [PseudoEMetricSpace X]
    {𝓑 : BasinRealization X A} {𝓨 : BasinRealization X_Y L} {p_Y : X → X_Y}
    {F : 𝓞 → X → X} {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {c_basin : L → 𝓞} {ε_X : ℝ}
    (hStrong : ∀ (a : A) (ℓ : L),
      F (c_basin ℓ) '' Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆
        𝓑.basin (G (Θ (c_basin ℓ)) a)) :
    IsClosedBasinRealization 𝓑 𝓨 p_Y F G Θ c_basin ∧
      IsNeighborhoodClosedBasinRealization 𝓑 𝓨 p_Y F G Θ c_basin ε_X :=
  ⟨fun a ℓ ↦ (Set.image_mono (Metric.self_subset_cthickening _)).trans (hStrong a ℓ),
    fun a ℓ ↦ (hStrong a ℓ).trans (Metric.self_subset_cthickening _)⟩

section KernelRealization

variable [MeasurableSpace X] [MeasurableSpace X_Y] [MeasurableSpace 𝓞]

/-- Measurability of `closedLoopFactor p_Y C` for measurable $p_Y$ and $C$. -/
theorem measurable_closedLoopFactor {p_Y : X → X_Y} {C : X_Y → 𝓞}
    (hp_Y : Measurable p_Y) (hC : Measurable C) : Measurable (closedLoopFactor p_Y C) :=
  (hC.comp hp_Y).prodMk measurable_id

/-- Closed-loop transition kernel $K_{\mathrm{cl}}(x, dz) = K_{C(p_Y(x))}(x, dz)$ defined via
`Kernel.comap` along `closedLoopFactor p_Y C`. -/
def closedLoopKernel (K : Kernel (𝓞 × X) X) {p_Y : X → X_Y} {C : X_Y → 𝓞}
    (hp_Y : Measurable p_Y) (hC : Measurable C) : Kernel X X :=
  Kernel.comap K (closedLoopFactor p_Y C) (measurable_closedLoopFactor hp_Y hC)
lemma closedLoopKernel_def (K : Kernel (𝓞 × X) X) {p_Y : X → X_Y} {C : X_Y → 𝓞}
    (hp_Y : Measurable p_Y) (hC : Measurable C) : closedLoopKernel K hp_Y hC =
      Kernel.comap K (closedLoopFactor p_Y C) (measurable_closedLoopFactor hp_Y hC) := rfl
@[simp, grind =] lemma closedLoopKernel_apply (K : Kernel (𝓞 × X) X) {p_Y : X → X_Y} {C : X_Y → 𝓞}
    (hp_Y : Measurable p_Y) (hC : Measurable C) (x : X) :
    closedLoopKernel K hp_Y hC x = K (C (p_Y x), x) := rfl

/-- Markovianity of `closedLoopKernel` when $K$ is a Markov kernel. -/
instance instIsMarkovKernelClosedLoopKernel (K : Kernel (𝓞 × X) X) [IsMarkovKernel K]
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hp_Y : Measurable p_Y) (hC : Measurable C) :
    IsMarkovKernel (closedLoopKernel K hp_Y hC) :=
  Kernel.IsMarkovKernel.comap K (measurable_closedLoopFactor hp_Y hC)

/-- Deterministic action kernel pullback equals `Kernel.deterministic (closedLoopMap F p_Y C)`. -/
theorem closedLoopKernel_deterministic {F : 𝓞 → X → X} (hAct : Measurable (actionMap F))
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hp_Y : Measurable p_Y) (hC : Measurable C) :
    closedLoopKernel (Kernel.deterministic (actionMap F) hAct) hp_Y hC =
      Kernel.deterministic (closedLoopMap F p_Y C)
        (closedLoopMap_eq_actionMap_comp_factor F p_Y C ▸
          hAct.comp (measurable_closedLoopFactor hp_Y hC)) := by
  ext x s hs
  rw [closedLoopKernel_apply, Kernel.deterministic_apply' _ _ hs,
    Kernel.deterministic_apply' _ _ hs, closedLoopMap_eq_actionMap]

/-- Stochastic $(\varepsilon_X, \delta)$-closed realization requiring
$K_{\mathrm{cl}}(x, B_{G_{\Theta(c(\ell))}(a)}) \ge 1 - \delta$ on
$N_{\varepsilon_X}(B_a \cap p_Y^{-1}(Y_\ell))$. -/
def IsStochasticClosedRealization [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (𝓨 : BasinRealization X_Y L) (K : Kernel (𝓞 × X) X)
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hp_Y : Measurable p_Y) (hC : Measurable C)
    (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) (ε_X δ : ℝ) : Prop :=
  ∀ (a : A) (ℓ : L), ∀ x ∈ Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ),
    ENNReal.ofReal (1 - δ) ≤ closedLoopKernel K hp_Y hC x (𝓑.basin (G (Θ (c_basin ℓ)) a))
@[simp, grind =] lemma isStochasticClosedRealization_iff [PseudoEMetricSpace X]
    (𝓑 : BasinRealization X A) (𝓨 : BasinRealization X_Y L) (K : Kernel (𝓞 × X) X)
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hp_Y : Measurable p_Y) (hC : Measurable C)
    (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (c_basin : L → 𝓞) (ε_X δ : ℝ) :
    IsStochasticClosedRealization 𝓑 𝓨 K hp_Y hC G Θ c_basin ε_X δ ↔
      ∀ (a : A) (ℓ : L), ∀ x ∈ Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ),
        ENNReal.ofReal (1 - δ) ≤
          closedLoopKernel K hp_Y hC x (𝓑.basin (G (Θ (c_basin ℓ)) a)) := Iff.rfl

/-- Deterministic $(\varepsilon_X, 0)$-closed realization under robust selection and contraction. -/
theorem isStochasticClosedRealization_deterministic [PseudoEMetricSpace X]
    {𝓑 : BasinRealization X A} {𝓨 : BasinRealization X_Y L}
    {F : 𝓞 → X → X} (hAct : Measurable (actionMap F))
    {p_Y : X → X_Y} {C : X_Y → 𝓞} (hp_Y : Measurable p_Y) (hC : Measurable C)
    {G : 𝓤 → A → A} {Θ : 𝓞 → 𝓤} {c_basin : L → 𝓞} {ε_X : ℝ}
    (hSel : ∀ (a : A) (ℓ : L),
      ∀ x ∈ Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ), C (p_Y x) = c_basin ℓ)
    (hStrong : ∀ (a : A) (ℓ : L),
      F (c_basin ℓ) '' Metric.cthickening ε_X (𝓑.basin a ∩ p_Y ⁻¹' 𝓨.basin ℓ) ⊆
        𝓑.basin (G (Θ (c_basin ℓ)) a)) :
    IsStochasticClosedRealization 𝓑 𝓨 (Kernel.deterministic (actionMap F) hAct) hp_Y hC
      G Θ c_basin ε_X 0 := by
  rw [isStochasticClosedRealization_iff]; intro a ℓ x hx
  rw [closedLoopKernel_apply, Kernel.deterministic_apply, actionMap_mk, hSel a ℓ x hx,
    Measure.dirac_apply_of_mem (hStrong a ℓ ⟨x, hx, rfl⟩)]
  simp

end KernelRealization
end BasinAndKernelRealization

/-! ### Operation-Selection Confusion Matrix and One-Sided Conditional Entropy Diagnostic -/

section OperationClosure

variable {Ω X_Y L 𝓞 : Type*} [MeasurableSpace Ω]

/-- Confusion-matrix entry $M_{\ell o} = \mathbb{P}[O = o \mid Y \in Y_\ell]$. -/
def opConfusionEntry (P : Measure Ω) (Y_rv : Ω → X_Y) (O_rv : Ω → 𝓞)
    (𝓨 : BasinRealization X_Y L) (ℓ : L) (o : 𝓞) : ℝ :=
  P.real (O_rv ⁻¹' {o} ∩ Y_rv ⁻¹' 𝓨.basin ℓ) / P.real (Y_rv ⁻¹' 𝓨.basin ℓ)
lemma opConfusionEntry_def (P : Measure Ω) (Y_rv : Ω → X_Y) (O_rv : Ω → 𝓞)
    (𝓨 : BasinRealization X_Y L) (ℓ : L) (o : 𝓞) : opConfusionEntry P Y_rv O_rv 𝓨 ℓ o =
      P.real (O_rv ⁻¹' {o} ∩ Y_rv ⁻¹' 𝓨.basin ℓ) / P.real (Y_rv ⁻¹' 𝓨.basin ℓ) := rfl
@[simp] lemma opConfusionEntry_nonneg (P : Measure Ω) (Y_rv : Ω → X_Y) (O_rv : Ω → 𝓞)
    (𝓨 : BasinRealization X_Y L) (ℓ : L) (o : 𝓞) : 0 ≤ opConfusionEntry P Y_rv O_rv 𝓨 ℓ o :=
  div_nonneg measureReal_nonneg measureReal_nonneg

/-- $\delta_C$-reliable operation closure requiring $M_{\ell, c(\ell)} \ge 1 - \delta_C$. -/
def HasReliableOpClosure (P : Measure Ω) (Y_rv : Ω → X_Y) (O_rv : Ω → 𝓞)
    (𝓨 : BasinRealization X_Y L) (c_basin : L → 𝓞) (δ_C : ℝ) : Prop :=
  ∀ ℓ : L, 1 - δ_C ≤ opConfusionEntry P Y_rv O_rv 𝓨 ℓ (c_basin ℓ)
@[simp, grind =] lemma hasReliableOpClosure_iff (P : Measure Ω) (Y_rv : Ω → X_Y) (O_rv : Ω → 𝓞)
    (𝓨 : BasinRealization X_Y L) (c_basin : L → 𝓞) (δ_C : ℝ) :
    HasReliableOpClosure P Y_rv O_rv 𝓨 c_basin δ_C ↔
      ∀ ℓ : L, 1 - δ_C ≤ opConfusionEntry P Y_rv O_rv 𝓨 ℓ (c_basin ℓ) := Iff.rfl

/-- Deterministic selection $O = C(Y)$ with $C = c(\ell)$ on $Y_\ell$ and $P(Y \in Y_\ell) > 0$
yields $M_{\ell, c(\ell)} = 1$. -/
theorem opConfusionEntry_eq_one_of_deterministic {P : Measure Ω} {Y_rv : Ω → X_Y}
    {O_rv : Ω → 𝓞} {C : X_Y → 𝓞} {𝓨 : BasinRealization X_Y L} {c_basin : L → 𝓞} {ℓ : L}
    (hO : ∀ ω : Ω, O_rv ω = C (Y_rv ω)) (hC : ∀ y ∈ 𝓨.basin ℓ, C y = c_basin ℓ)
    (hPos : 0 < P.real (Y_rv ⁻¹' 𝓨.basin ℓ)) :
    opConfusionEntry P Y_rv O_rv 𝓨 ℓ (c_basin ℓ) = 1 := by
  rw [opConfusionEntry_def]
  have hInter : O_rv ⁻¹' {c_basin ℓ} ∩ Y_rv ⁻¹' 𝓨.basin ℓ = Y_rv ⁻¹' 𝓨.basin ℓ := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun hy ↦ ⟨(hO ω).trans (hC (Y_rv ω) hy), hy⟩⟩
  rw [hInter, div_self hPos.ne']

/-- Deterministic closed selection across positive-probability readout basins gives $\delta_C = 0$
reliability. -/
theorem hasReliableOpClosure_zero_of_deterministic {P : Measure Ω} {Y_rv : Ω → X_Y}
    {O_rv : Ω → 𝓞} {C : X_Y → 𝓞} {𝓨 : BasinRealization X_Y L} {c_basin : L → 𝓞}
    (hO : ∀ ω : Ω, O_rv ω = C (Y_rv ω)) (hC : ∀ (ℓ : L), ∀ y ∈ 𝓨.basin ℓ, C y = c_basin ℓ)
    (hPos : ∀ ℓ : L, 0 < P.real (Y_rv ⁻¹' 𝓨.basin ℓ)) :
    HasReliableOpClosure P Y_rv O_rv 𝓨 c_basin 0 :=
  (hasReliableOpClosure_iff ..).mpr fun ℓ ↦ by
    rw [sub_zero, opConfusionEntry_eq_one_of_deterministic hO (hC ℓ) (hPos ℓ)]

end OperationClosure

section EntropyDiagnostic

variable {Ω X_Y 𝓞 : Type*} [MeasurableSpace Ω]
  [Fintype X_Y] [MeasurableSpace X_Y] [MeasurableSingletonClass X_Y]
  [Fintype 𝓞] [MeasurableSpace 𝓞] [MeasurableSingletonClass 𝓞]

/-- Deterministic closed operation selection $O = C \circ Y$ implies $H(O \mid Y) = 0$. -/
theorem condEntropy_op_eq_zero_of_closed {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → X_Y} {O_rv : Ω → 𝓞} {C : X_Y → 𝓞}
    (hC : Measurable C) (hY : AEMeasurable Y_rv P) (hClosed : O_rv = C ∘ Y_rv) :
    InformationTheory.condEntropyRVReal O_rv Y_rv P = 0 := by
  rw [hClosed]; exact InformationTheory.condEntropyRVReal_comp_self hC hY

/-- Positive conditional entropy $H(O \mid Y) > 0$ rules out measurable closed deterministic
operation selection $O = C \circ Y$. -/
theorem not_closed_deterministic_of_condEntropy_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → X_Y} {O_rv : Ω → 𝓞} (hY : AEMeasurable Y_rv P)
    (hPos : 0 < InformationTheory.condEntropyRVReal O_rv Y_rv P) :
    ¬ ∃ C : X_Y → 𝓞, Measurable C ∧ O_rv = C ∘ Y_rv := fun ⟨_, hC, hEq⟩ ↦
  hPos.ne' (condEntropy_op_eq_zero_of_closed hC hY hEq)

/-- Constant externally scheduled operation $O \equiv o_0$ also yields $H(O \mid Y) = 0$. -/
theorem condEntropy_const_schedule_eq_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Y_rv : Ω → X_Y} (o₀ : 𝓞) (hY : AEMeasurable Y_rv P) :
    InformationTheory.condEntropyRVReal (fun _ : Ω ↦ o₀) Y_rv P = 0 :=
  InformationTheory.condEntropyRVReal_const_left o₀ hY

end EntropyDiagnostic

/-- Concrete failure of the converse to $H(O \mid Y) = 0$ on `Bool`: a constant operation $O$
under a uniform readout $Y = \mathrm{id}$ taking both `false` and `true` with probability $1 / 2$
has $H(O \mid Y) = 0$ without state-dependent selection (`¬ HasNontrivialOperationSelection`). -/
theorem exists_bool_condEntropy_zero_without_nontrivial_selection :
    ∃ (P : Measure Bool) (O_rv Y_rv : Bool → Bool),
      IsProbabilityMeasure P ∧ 0 < P.real (Y_rv ⁻¹' {false}) ∧ 0 < P.real (Y_rv ⁻¹' {true}) ∧
        InformationTheory.condEntropyRVReal O_rv Y_rv P = 0 ∧
        ∀ C : Bool → Bool, O_rv = C ∘ Y_rv → ¬ HasNontrivialOperationSelection C := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hProb : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨P, fun _ ↦ false, id, hProb, by simp [P, Measure.real], by simp [P, Measure.real],
    condEntropy_const_schedule_eq_zero false measurable_id.aemeasurable, fun C hEq hNontriv ↦ ?_⟩
  obtain ⟨y₁, y₂, hne⟩ := (hasNontrivialOperationSelection_iff C).mp hNontriv
  exact hne ((congr_fun hEq y₁).symm.trans (congr_fun hEq y₂))

/-! ### Operational Closure Versus Dynamical Feedback and Strict Hierarchy Separation -/

/-- `HasNontrivialOperationSelection C` holds iff `(Set.range C).Nontrivial`. -/
theorem hasNontrivialOperationSelection_iff_nontrivial_range {X_Y : Type u} {𝓞 : Type v}
    (C : X_Y → 𝓞) : HasNontrivialOperationSelection C ↔ (Set.range C).Nontrivial := by
  rw [hasNontrivialOperationSelection_iff]
  exact ⟨fun ⟨y₁, y₂, hne⟩ ↦ ⟨C y₁, ⟨y₁, rfl⟩, C y₂, ⟨y₂, rfl⟩, hne⟩,
    fun ⟨_, ⟨y₁, rfl⟩, _, ⟨y₂, rfl⟩, hne⟩ ↦ ⟨y₁, y₂, hne⟩⟩

/-- For finite $\mathrm{Im}(C)$, `HasNontrivialOperationSelection C` holds iff
$|\mathrm{Im}(C)| \ge 2$. -/
theorem hasNontrivialOperationSelection_iff_two_le_card_range {X_Y : Type u} {𝓞 : Type v}
    (C : X_Y → 𝓞) [Fintype (Set.range C)] :
    HasNontrivialOperationSelection C ↔ 2 ≤ Fintype.card (Set.range C) := by
  rw [hasNontrivialOperationSelection_iff_nontrivial_range, ← Set.nontrivial_coe_sort,
    ← Fintype.one_lt_card_iff_nontrivial]
  omega

/-- If `¬ HasNontrivialOperationSelection C` on nonempty $X_Y$, `closedLoopMap F p_Y C` collapses to
a single physical evolution $F_{o_0}$. -/
theorem closedLoopMap_eq_single_of_not_nontrivial {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    [Nonempty X_Y] (F : 𝓞 → X → X) (p_Y : X → X_Y) {C : X_Y → 𝓞}
    (hTriv : ¬ HasNontrivialOperationSelection C) :
    ∃ o₀ : 𝓞, closedLoopMap F p_Y C = F o₀ := by
  rw [hasNontrivialOperationSelection_iff] at hTriv; push Not at hTriv
  obtain ⟨y₀⟩ := ‹Nonempty X_Y›
  exact ⟨C y₀, funext fun x ↦ by rw [closedLoopMap_def, hTriv (p_Y x) y₀]⟩

/-- If $F_{o_1}(x) \neq F_{o_2}(x)$ at the same state $x \in X$, no state-determined
`closedLoopMap F p_Y C` can realize both steps $(x \mapsto F_{o_1}(x))$ and
$(x \mapsto F_{o_2}(x))$. -/
theorem not_autonomous_of_same_state_distinct_step {X : Type u} {X_Y : Type v} {𝓞 : Type w}
    {F : 𝓞 → X → X} {x : X} {o₁ o₂ : 𝓞} (hne : F o₁ x ≠ F o₂ x) :
    ¬ ∃ (p_Y : X → X_Y) (C : X_Y → 𝓞),
      closedLoopMap F p_Y C x = F o₁ x ∧ closedLoopMap F p_Y C x = F o₂ x :=
  fun ⟨_, _, h₁, h₂⟩ ↦ hne (h₁.symm.trans h₂)

private lemma besselJ_zero_abs (y : ℝ) : Real.besselJ 0 |y| = Real.besselJ 0 y := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, Real.even_besselJ_zero y]

/-- Injectivity of $\mathbf{r} \mapsto \psi_{\mathbf{r}} = h_0 J_0(k_F \lVert \cdot - \mathbf{r}
\rVert)$ on $\mathbb{R}^2$ whenever $h_0 \neq 0$ and $k_F > 0$. -/
theorem besselSource_injective {h₀ k_F : ℝ} (hh₀ : h₀ ≠ 0) (hk_F : 0 < k_F) :
    Function.Injective (besselSource h₀ k_F) := by
  intro r₁ r₂ hEq; by_contra hne
  set v : EuclideanPlane := r₁ - r₂
  have hd : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set P : ℝ := k_F * ‖v‖
  have hP : 0 < P := mul_pos hk_F hd
  have hPer : ∀ x : ℝ, Real.besselJ 0 (x + P) = Real.besselJ 0 x := fun x ↦ by
    let ρ : EuclideanPlane := r₂ + ((x + P) / P) • v
    have hρ₂ : ρ - r₂ = ((x + P) / P) • v := add_sub_cancel_left _ _
    have hρ₁ : ρ - r₁ = (x / P) • v := by
      have hsub : ρ - r₁ = ((x + P) / P) • v - (1 : ℝ) • v := by simp [ρ, v]; abel
      rw [hsub, ← sub_smul, add_div, div_self hP.ne', add_sub_cancel_right]
    have hn₂ : k_F * ‖ρ - r₂‖ = |x + P| := by
      rw [hρ₂, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hP]
      dsimp only [P]; field_simp [hk_F.ne', hd.ne']
    have hn₁ : k_F * ‖ρ - r₁‖ = |x| := by
      rw [hρ₁, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hP]
      dsimp only [P]; field_simp [hk_F.ne', hd.ne']
    have hEval := congr_fun hEq ρ
    rw [besselSource_def, besselSource_def, hn₁, hn₂, besselJ_zero_abs, besselJ_zero_abs,
      mul_eq_mul_left_iff] at hEval
    exact (hEval.resolve_right hh₀).symm
  have hd1 : ∀ x : ℝ, deriv (Real.besselJ 0) (x + P) = deriv (Real.besselJ 0) x := fun x ↦ by
    rw [← deriv_comp_add_const (f := Real.besselJ 0),
      show (fun y ↦ Real.besselJ 0 (y + P)) = Real.besselJ 0 from funext hPer]
  have hd2 : ∀ x : ℝ, deriv (deriv (Real.besselJ 0)) (x + P) =
      deriv (deriv (Real.besselJ 0)) x := fun x ↦ by
    rw [← deriv_comp_add_const (f := deriv (Real.besselJ 0)),
      show (fun y ↦ deriv (Real.besselJ 0) (y + P)) = deriv (Real.besselJ 0) from funext hd1]
  set z : ℝ := Real.besselJZero 1
  have hz0 : Real.besselJ 0 z = 0 := Real.besselJ_besselJZero le_rfl
  have hdz : deriv (Real.besselJ 0) z ≠ 0 :=
    Real.deriv_besselJ_zero_ne_zero_of_eq_zero (Real.besselJZero_pos le_rfl) hz0
  have hode1 := Real.besselJ_zero_ode z; have hode2 := Real.besselJ_zero_ode (z + P)
  rw [hd1 z, hd2 z, hPer z, hz0] at hode2; rw [hz0] at hode1
  have hd2z : deriv (deriv (Real.besselJ 0)) z = 0 :=
    (mul_eq_zero.mp (show P * deriv (deriv (Real.besselJ 0)) z = 0 by linarith)).resolve_left hP.ne'
  exact hdz (by linarith [mul_eq_zero_of_right z hd2z])

/-- Genuine Bessel walker witness possessing `HasTrajectoryMemory` across all $1$-step trajectories
while exhibiting `HasRepresentativeDependence` (hence `¬ ∃ G, PreservesTransitionsOn`) under
`posProj`. -/
theorem exists_memory_without_transition_preservation :
    ∃ (F : WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ))
      (D₁ : (EuclideanPlane → ℝ) → Fin 1 → EuclideanPlane),
      (∀ (seg : Fin 1 → EuclideanPlane) {ε_r : ℝ}, 0 < ε_r →
        HasTrajectoryMemory D₁
          (waveWritingMap (1 / 2) (besselSource 1 1) (fun _ ↦ 1) seg) seg ε_r) ∧
      HasRepresentativeDependence F posProj Set.univ ∧
      ¬ ∃ G : EuclideanPlane → EuclideanPlane, PreservesTransitionsOn F G posProj Set.univ := by
  let W : (Fin 1 → EuclideanPlane) → (EuclideanPlane → ℝ) :=
    waveWritingMap (1 / 2) (besselSource 1 1) (fun _ ↦ 1)
  have hW_inj : Function.Injective W := fun seg₁ seg₂ hEq ↦ by
    have h1 : W seg₁ = besselSource 1 1 (seg₁ 0) := by simp [W, waveWritingMap_def]
    have h2 : W seg₂ = besselSource 1 1 (seg₂ 0) := by simp [W, waveWritingMap_def]
    have hr := besselSource_injective one_ne_zero zero_lt_one (h1 ▸ h2 ▸ hEq)
    funext i; rw [Fin.eq_zero i, hr]
  let F := besselWalkerStep 1 0 0 1 (1 / 2) 1 1 0
  have hRep : HasRepresentativeDependence F posProj Set.univ := by
    rw [hasRepresentativeDependence_iff]
    let v₁ : EuclideanPlane := WithLp.toLp 2 ![1, 0]
    have hv₁ : v₁ ≠ 0 := fun h0 ↦ by
      have h := congr_fun (congr_arg WithLp.ofLp h0) 0; norm_num [v₁] at h
    refine ⟨⟨0, 0, 1, 0⟩, trivial, ⟨0, v₁, 1, 0⟩, trivial, rfl, ?_⟩
    simp only [F, besselWalkerStep_def, walkerStep_def, posProj_mk, nextVelocity_zero_noise,
      one_smul, zero_mul, zero_smul, sub_zero, nextPosition_def, zero_add]
    exact hv₁.symm
  exact ⟨F, Function.invFun W,
    fun seg _ hε ↦ hasTrajectoryMemory_of_decode_eq (Function.leftInverse_invFun hW_inj seg) hε,
    hRep, not_exists_transition_of_hasRepresentativeDependence hRep⟩

/-- Abstract bounce-phase operations on $\mathbb{Z}^\times$: identity under $o_{\mathrm{normal}}$
and sign negation $\sigma \mapsto -\sigma$ under $o_\pi$. -/
def phaseSignAbstractOp : WalkerOperation → ℤˣ → ℤˣ
  | .normal => id
  | .phaseShift => Neg.neg
lemma phaseSignAbstractOp_def (o : WalkerOperation) (σ : ℤˣ) :
    phaseSignAbstractOp o σ = match o with | .normal => σ | .phaseShift => -σ := by cases o <;> rfl
@[simp, grind =] lemma phaseSignAbstractOp_normal (σ : ℤˣ) :
    phaseSignAbstractOp .normal σ = σ := rfl
@[simp, grind =] lemma phaseSignAbstractOp_phaseShift (σ : ℤˣ) :
    phaseSignAbstractOp .phaseShift σ = -σ := rfl

/-- `walkerControlledStep (walkerStep ...)` satisfies `PreservesControlledOn` under
`WalkerPoint.phase`, yet at every walker point $x$ its normal and $\pi$-shifted steps differ,
ruling out any autonomous controller realizing both transitions from $x$ without an added internal
readout coordinate. -/
theorem walkerControlledStep_preservesControlledOn_phase (a κ χ T_F lam : ℝ)
    (V : EuclideanPlane → ℝ) (ψ : EuclideanPlane → EuclideanPlane → ℝ) :
    PreservesControlledOn (walkerControlledStep (walkerStep a κ χ T_F lam V ψ))
      phaseSignAbstractOp id WalkerPoint.phase Set.univ ∧
      ∀ (X_Y : Type u) (x : WalkerPoint (EuclideanPlane → ℝ)),
        ¬ ∃ (p_Y : WalkerPoint (EuclideanPlane → ℝ) → X_Y) (C : X_Y → WalkerOperation),
          closedLoopMap (walkerControlledStep (walkerStep a κ χ T_F lam V ψ)) p_Y C x =
              walkerControlledStep (walkerStep a κ χ T_F lam V ψ) .normal x ∧
            closedLoopMap (walkerControlledStep (walkerStep a κ χ T_F lam V ψ)) p_Y C x =
              walkerControlledStep (walkerStep a κ χ T_F lam V ψ) .phaseShift x := by
  refine ⟨(preservesControlledOn_iff ..).mpr fun o x _ ↦ ?_,
    fun X_Y x ↦ not_autonomous_of_same_state_distinct_step fun hEq ↦ ?_⟩
  · cases o <;> simp [phaseSignAbstractOp_def]
  · have hPhase := congr_arg WalkerPoint.phase hEq
    simp only [walkerControlledStep_normal, walkerControlledStep_phaseShift, walkerStep_phase,
      phaseShift_phase] at hPhase
    have hSign := congr_arg bounceSign hPhase
    rw [bounceSign_neg] at hSign
    exact bounceSign_ne_zero x.phase (by linarith)

end Papers.arxiv_2607_23902
