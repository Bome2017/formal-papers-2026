module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# History-Dependent Differential Stochastic Variational Inequalities: Definitions and Assumptions

Core mathematical definitions and standing assumptions for the history-dependent differential
stochastic variational inequality (DSVI) framework of Chen, Guo, Guo, and Wang
(`arXiv:2608.06923`, Sections 1–2):

1. **Stopped history paths and second-stage operator**: `historyPath`, `secondStageOp`,
   `IsSecondStageVISol`, and `secondStageSol` formulating the pathwise history-dependent
   variational inequality via `GameTheory.IsVariationalInequalitySol`.
2. **Closed-loop DSVI system**: `expectedDrift`, `projectedDrift`, and `IsClosedLoopDSVISol`
   coupling the Carathéodory projected ODE (via `GameTheory.hilbertProjection`) driven by the
   expected feedback drift with almost-sure second-stage variational inequality solutions.
3. **Domain admissibility and Assumption 1**: `IsAdmissibleStateSet`, `IsAdmissibleResponseSet`,
   `HasAssumptionA1`, `HasAssumptionA2`, `HasAssumptionA3`, `kappaY`, and `betaModulus`.
4. **Parametric optimization specialization**: `isSecondStageVISol_iff_isMinOn` bridging the
   second-stage variational inequality to parametric convex minimization when
   $R = \nabla_{\mathbf{y}} r$ and $F = \nabla_{\mathbf{y}} f$.

## Source correspondence

- Section 1 (`eq:closed_loop_model_projected_random`, `eq:second_VI`,
  `eq:closed_loop_model_projected_random_opt`): `historyPath`, `secondStageOp`,
  `IsSecondStageVISol`, `secondStageSol`, `expectedDrift`, `projectedDrift`,
  `IsClosedLoopDSVISol`, `isSecondStageVISol_iff_isMinOn`.
- Section 2 (`ass:existence_first_stage`): `IsAdmissibleStateSet`, `IsAdmissibleResponseSet`,
  `HasAssumptionA1`, `HasAssumptionA2`, `HasAssumptionA3`, `kappaY`, `betaModulus`.

-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_06923

/-! ### History Paths and Second-Stage Variational Inequality -/

section HistoryAndSecondStage

variable {ℓ n m : ℕ}

/-- Stopped history path $\gamma_{\cdot \wedge t}$ of a stochastic process $\xi$ on
$\mathbb{R}_{\ge 0}$ at sample $\omega$ and horizon $t$, mapping $s \in \mathbb{R}$ to
$\xi_{(s \wedge t)_+}(\omega)$. -/
noncomputable def historyPath {Ω : Type*} (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (ω : Ω) (s : ℝ) : EuclideanSpace ℝ (Fin ℓ) :=
  ξ (Real.toNNReal (min s t)) ω

/-- Definitional unfolding of `historyPath`. -/
lemma historyPath_def {Ω : Type*} (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (ω : Ω) (s : ℝ) :
    historyPath ξ t ω s = ξ (Real.toNNReal (min s t)) ω := by
  rfl

/-- Evaluation of `historyPath` for `s ≤ t`. -/
@[simp, grind =]
lemma historyPath_apply_of_le {Ω : Type*} (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    {t s : ℝ} (hst : s ≤ t) (ω : Ω) :
    historyPath ξ t ω s = ξ s.toNNReal ω := by
  simp only [historyPath_def, min_eq_left hst]

/-- Evaluation of `historyPath` at the terminal time `t`. -/
lemma historyPath_apply_self {Ω : Type*} (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (ω : Ω) :
    historyPath ξ t ω t = ξ t.toNNReal ω :=
  historyPath_apply_of_le ξ le_rfl ω

/-- If $\xi$ is $(\mathcal{F}_t)$-progressively measurable, then for every $t$ and $\omega$,
$s \mapsto \mathrm{historyPath}\;\xi\;t\;\omega\;s$ is Borel measurable on $\mathbb{R}$. -/
lemma measurable_historyPath {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹_›}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ : IsProgressive ℱ ξ)
    (t : ℝ) (ω : Ω) :
    Measurable (historyPath ξ t ω) := by
  let g : Set.Iic t.toNNReal × Ω → EuclideanSpace ℝ (Fin ℓ) :=
    fun p ↦ ξ p.1 p.2
  have hg : Measurable[Subtype.instMeasurableSpace.prod (ℱ t.toNNReal)] g :=
    hξ t.toNNReal
  have hsec : Measurable (fun u : Set.Iic t.toNNReal ↦ ξ u ω) :=
    hg.comp measurable_prodMk_right
  have hmap : Measurable (fun s : ℝ ↦
      (⟨Real.toNNReal (min s t), Set.mem_Iic.mpr
        (Real.toNNReal_le_toNNReal (min_le_right s t))⟩ : Set.Iic t.toNNReal)) :=
    (measurable_id.min measurable_const).real_toNNReal.subtype_mk
  exact hsec.comp hmap

/-- Joint `(borel (Icc 0 T) ⊗ ℱ T)`-measurability of
`(s, ω) ↦ ξ s.toNNReal ω` on `Set.Icc 0 T × Ω` for a progressive process `ξ`. -/
lemma measurable_historyPath_prod {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹_›}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} (hξ : IsProgressive ℱ ξ)
    (T : ℝ) :
    Measurable (fun p : Set.Icc (0 : ℝ) T × Ω ↦ ξ p.1.1.toNNReal p.2) := by
  have hg : Measurable[Subtype.instMeasurableSpace.prod (ℱ T.toNNReal)]
      (fun p : Set.Iic T.toNNReal × Ω ↦ ξ p.1 p.2) := hξ T.toNNReal
  have hg' : Measurable (fun p : Set.Iic T.toNNReal × Ω ↦ ξ p.1 p.2) :=
    hg.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T.toNNReal)) le_rfl
  have hmap : Measurable (fun p : Set.Icc (0 : ℝ) T × Ω ↦
      ((⟨p.1.1.toNNReal, Set.mem_Iic.mpr (Real.toNNReal_le_toNNReal p.1.2.2)⟩ :
        Set.Iic T.toNNReal), p.2)) :=
    ((measurable_subtype_coe.comp measurable_fst).real_toNNReal.subtype_mk).prodMk
      measurable_snd
  exact hg'.comp hmap

/-- The history-dependent second-stage variational inequality operator
$\Psi(t, \gamma, \mathbf{x}, \mathbf{y}) := \int_0^t R(s, \gamma(s), \mathbf{x}, \mathbf{y})\,ds +
F(t, \gamma(t), \mathbf{x}, \mathbf{y})$. -/
noncomputable def secondStageOp
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (∫ s in (0 : ℝ)..t, R s (γ s) x y) + F t (γ t) x y

/-- Definitional unfolding of `secondStageOp`. -/
lemma secondStageOp_def
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    secondStageOp R F t γ x y =
      (∫ s in (0 : ℝ)..t, R s (γ s) x y) + F t (γ t) x y := by
  rfl

/-- Characterization of the second-stage variational inequality `VI(Y(t, γ t), Ψ(t, γ, x, ·))`. -/
def IsSecondStageVISol
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  GameTheory.IsVariationalInequalitySol (Y t (γ t)) (secondStageOp R F t γ x) y

/-- Definitional unfolding of `IsSecondStageVISol`. -/
lemma isSecondStageVISol_def
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    IsSecondStageVISol R F Y t γ x y =
      GameTheory.IsVariationalInequalitySol (Y t (γ t)) (secondStageOp R F t γ x) y := by
  rfl

/-- Equivalence characterization of `IsSecondStageVISol`. -/
@[simp, grind =]
lemma isSecondStageVISol_iff
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    IsSecondStageVISol R F Y t γ x y ↔
      y ∈ Y t (γ t) ∧
        ∀ z ∈ Y t (γ t), 0 ≤ inner ℝ (secondStageOp R F t γ x y) (z - y) := by
  rw [isSecondStageVISol_def]
  exact GameTheory.isVariationalInequalitySol_iff

/-- Canonical second-stage variational inequality response $\mathbf{y}(t, \gamma, \mathbf{x})$,
equal to the unique solution of `IsSecondStageVISol R F Y t γ x` when one exists and `0`
otherwise. -/
noncomputable def secondStageSol
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (t : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ℓ))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : ∃! y, IsSecondStageVISol R F Y t γ x y then h.choose else 0

/-- Whenever `IsSecondStageVISol R F Y t γ x` admits a unique solution, `secondStageSol`
satisfies `IsSecondStageVISol`. -/
lemma isSecondStageVISol_secondStageSol_of_existsUnique
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)} {x : EuclideanSpace ℝ (Fin n)}
    (h : ∃! y, IsSecondStageVISol R F Y t γ x y) :
    IsSecondStageVISol R F Y t γ x (secondStageSol R F Y t γ x) := by
  classical
  simp only [secondStageSol, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.1

/-- Whenever `IsSecondStageVISol R F Y t γ x` admits a unique solution, any solution equals
`secondStageSol R F Y t γ x`. -/
lemma eq_secondStageSol_of_existsUnique
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)}
    (h : ∃! z, IsSecondStageVISol R F Y t γ x z)
    (hy : IsSecondStageVISol R F Y t γ x y) :
    y = secondStageSol R F Y t γ x := by
  classical
  simp only [secondStageSol, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.2 y hy

end HistoryAndSecondStage

/-! ### Domain Admissibility and Closed-Loop DSVI Solution -/

section DomainAndClosedLoop

variable {ℓ n m : ℕ}

/-- Admissibility of the first-stage state constraint set $\mathcal{X} \subseteq \mathbb{R}^n$:
nonempty, closed, and convex. -/
def IsAdmissibleStateSet (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ Convex ℝ X

/-- Definitional unfolding of `IsAdmissibleStateSet`. -/
lemma isAdmissibleStateSet_def (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsAdmissibleStateSet X = (X.Nonempty ∧ IsClosed X ∧ Convex ℝ X) := by
  rfl

/-- Equivalence characterization of `IsAdmissibleStateSet`. -/
@[simp, grind =]
lemma isAdmissibleStateSet_iff {X : Set (EuclideanSpace ℝ (Fin n))} :
    IsAdmissibleStateSet X ↔ X.Nonempty ∧ IsClosed X ∧ Convex ℝ X := by
  rfl

lemma IsAdmissibleStateSet.nonempty {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsAdmissibleStateSet X) : X.Nonempty :=
  hX.1

lemma IsAdmissibleStateSet.isClosed {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsAdmissibleStateSet X) : IsClosed X :=
  hX.2.1

lemma IsAdmissibleStateSet.convex {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsAdmissibleStateSet X) : Convex ℝ X :=
  hX.2.2

/-- Admissibility of the second-stage feasible-set mapping
$\mathcal{Y} : [0, T] \times \Xi \rightrightarrows \mathbb{R}^m$ bounded inside a compact set
$\overline{\mathcal{Y}} \subset \mathbb{R}^m$ with nonempty closed convex values. -/
def IsAdmissibleResponseSet (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (YBar : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsCompact YBar ∧ YBar.Nonempty ∧
    ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ,
      (Y t ξ).Nonempty ∧ IsClosed (Y t ξ) ∧ Convex ℝ (Y t ξ) ∧ Y t ξ ⊆ YBar

/-- Definitional unfolding of `IsAdmissibleResponseSet`. -/
lemma isAdmissibleResponseSet_def (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (YBar : Set (EuclideanSpace ℝ (Fin m))) :
    IsAdmissibleResponseSet T Ξ Y YBar =
      (IsCompact YBar ∧ YBar.Nonempty ∧
        ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ,
          (Y t ξ).Nonempty ∧ IsClosed (Y t ξ) ∧ Convex ℝ (Y t ξ) ∧ Y t ξ ⊆ YBar) := by
  rfl

/-- Equivalence characterization of `IsAdmissibleResponseSet`. -/
@[simp, grind =]
lemma isAdmissibleResponseSet_iff {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {YBar : Set (EuclideanSpace ℝ (Fin m))} :
    IsAdmissibleResponseSet T Ξ Y YBar ↔
      IsCompact YBar ∧ YBar.Nonempty ∧
        ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ,
          (Y t ξ).Nonempty ∧ IsClosed (Y t ξ) ∧ Convex ℝ (Y t ξ) ∧ Y t ξ ⊆ YBar := by
  rfl

/-- Expected first-stage feedback mapping
$\bar{\Phi}(t, \mathbf{x}) := \mathbb{E}[\Phi(t, \bm{\xi}_t, \mathbf{x},
\mathbf{y}(t, \bm{\xi}_{\cdot\wedge t}, \mathbf{x}))]$. -/
noncomputable def expectedDrift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ ω, Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x) ∂P

/-- Definitional unfolding of `expectedDrift`. -/
lemma expectedDrift_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    expectedDrift P R F Φ Y ξ t x =
      ∫ ω, Φ t (ξ t.toNNReal ω) x (secondStageSol R F Y t (historyPath ξ t ω) x) ∂P := by
  rfl

/-- Projected first-stage ODE vector field
$H(t, \mathbf{x}) := \Pi_{\mathcal{X}}(\mathbf{x} - \bar{\Phi}(t, \mathbf{x})) - \mathbf{x}$. -/
noncomputable def projectedDrift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
    (x - expectedDrift P R F Φ Y ξ t x) - x

/-- Definitional unfolding of `projectedDrift`. -/
lemma projectedDrift_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projectedDrift P X hX R F Φ Y ξ t x =
      GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
        (x - expectedDrift P R F Φ Y ξ t x) - x := by
  rfl

/-- A pair `(x, y)` is a solution to the closed-loop history-dependent DSVI system on `[0, T]` with
initial state `x0 ∈ X` if `x` is absolutely continuous on `[0, T]`, `x t ∈ X` for all `t ∈ [0, T]`,
`x 0 = x0`, `t ↦ Π_X(x t - E[Φ(t, ξ_t, x t, y(t, ξ_{·∧t}))]) - x t` is integrable on `[0, T]` with
`x t = x0 + ∫ s in 0..t, (Π_X(x s - E[Φ(...)]) - x s)`, and for every `t ∈ [0, T]`,
`y t (historyPath ξ t ω)` solves the second-stage VI for `P`-almost every `ω`. -/
def IsClosedLoopDSVISol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (x0 : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ (Fin m)) : Prop :=
  let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
  let drift := fun t ↦ ∫ ω, Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω)) ∂P
  let rhs := fun t ↦ proj (x t - drift t) - x t
  AbsolutelyContinuousOnInterval x 0 T ∧
    (∀ t ∈ Set.Icc 0 T, x t ∈ X) ∧
    x 0 = x0 ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      Integrable (fun ω ↦ Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω))) P) ∧
    IntegrableOn rhs (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, x t = x0 + ∫ s in (0 : ℝ)..t, rhs s) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
      IsSecondStageVISol R F Y t (historyPath ξ t ω) (x t) (y t (historyPath ξ t ω)))

/-- Definitional unfolding of `IsClosedLoopDSVISol`. -/
lemma isClosedLoopDSVISol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsAdmissibleStateSet X)
    (R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m)))
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ))
    (x0 : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (y : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ (Fin m)) :
    IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x y =
      (let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
      let drift := fun t ↦ ∫ ω, Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω)) ∂P
      let rhs := fun t ↦ proj (x t - drift t) - x t
      AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Set.Icc 0 T, x t ∈ X) ∧
        x 0 = x0 ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          Integrable (fun ω ↦ Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω))) P) ∧
        IntegrableOn rhs (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, x t = x0 + ∫ s in (0 : ℝ)..t, rhs s) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          IsSecondStageVISol R F Y t (historyPath ξ t ω) (x t) (y t (historyPath ξ t ω)))) := by
  rfl

/-- Characterization of `IsClosedLoopDSVISol`. -/
@[simp, grind =]
lemma isClosedLoopDSVISol_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} {X : Set (EuclideanSpace ℝ (Fin n))} {hX : IsAdmissibleStateSet X}
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)}
    {x0 : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {y : ℝ → (ℝ → EuclideanSpace ℝ (Fin ℓ)) → EuclideanSpace ℝ (Fin m)} :
    IsClosedLoopDSVISol P T X hX R F Φ Y ξ x0 x y ↔
      (let proj := GameTheory.hilbertProjection X hX.nonempty hX.isClosed.isComplete hX.convex
      let drift := fun t ↦ ∫ ω, Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω)) ∂P
      let rhs := fun t ↦ proj (x t - drift t) - x t
      AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ t ∈ Set.Icc 0 T, x t ∈ X) ∧
        x 0 = x0 ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          Integrable (fun ω ↦ Φ t (ξ t.toNNReal ω) (x t) (y t (historyPath ξ t ω))) P) ∧
        IntegrableOn rhs (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, x t = x0 + ∫ s in (0 : ℝ)..t, rhs s) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ ω ∂P,
          IsSecondStageVISol R F Y t (historyPath ξ t ω) (x t) (y t (historyPath ξ t ω)))) := by
  rfl

end DomainAndClosedLoop

/-! ### Assumption 1: Regularity, Monotonicity, and Integrability Conditions -/

section Assumptions

variable {ℓ n m : ℕ}

/-- **Assumption 1(A1)**: $R$ is continuous on $\mathbb{R}_+ \times \Xi \times \mathbb{R}^n
\times \mathbb{R}^m$, monotone in $\mathbf{y}$ for each fixed $(t, \xi, \mathbf{x})$, uniformly
bounded by an integrable function $a_{R,\mathcal{K}} \in L^1([0, T]; \mathbb{R}_+)$ on compact
state sets $\mathcal{K} \subset \mathbb{R}^n$ and $\mathbf{y} \in \overline{\mathcal{Y}}$, and
Lipschitz in $(\xi, \mathbf{x}, \mathbf{y})$ with modulus $\ell_R \in L^1([0, T]; \mathbb{R}_+)$.
-/
def HasAssumptionA1 (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (YBar : Set (EuclideanSpace ℝ (Fin m)))
    (R : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ℓR : ℝ → ℝ) : Prop :=
  ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ R p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
    (∀ t ≥ 0, ∀ ξ ∈ Ξ, ∀ x, GameTheory.IsMonotoneOperatorOn Set.univ (fun y ↦ R t ξ x y)) ∧
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
      ∃ aR : ℝ → ℝ, IntegrableOn aR (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ aR t) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x ∈ K, ∀ y ∈ YBar, ‖R t ξ x y‖ ≤ aR t) ∧
    IntegrableOn ℓR (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓR t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
      ‖R t ξ₁ x₁ y₁ - R t ξ₂ x₂ y₂‖ ≤
        ℓR t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖))

/-- Definitional unfolding of `HasAssumptionA1`. -/
lemma hasAssumptionA1_def (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (YBar : Set (EuclideanSpace ℝ (Fin m)))
    (R : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ℓR : ℝ → ℝ) :
    HasAssumptionA1 T Ξ YBar R ℓR =
      (ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ R p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        (∀ t ≥ 0, ∀ ξ ∈ Ξ, ∀ x, GameTheory.IsMonotoneOperatorOn Set.univ (fun y ↦ R t ξ x y)) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
          ∃ aR : ℝ → ℝ, IntegrableOn aR (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ aR t) ∧
            ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x ∈ K, ∀ y ∈ YBar, ‖R t ξ x y‖ ≤ aR t) ∧
        IntegrableOn ℓR (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓR t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖R t ξ₁ x₁ y₁ - R t ξ₂ x₂ y₂‖ ≤
            ℓR t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖))) := by
  rfl

/-- Equivalence characterization of `HasAssumptionA1`. -/
@[simp, grind =]
lemma hasAssumptionA1_iff {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    {YBar : Set (EuclideanSpace ℝ (Fin m))}
    {R : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ℓR : ℝ → ℝ} :
    HasAssumptionA1 T Ξ YBar R ℓR ↔
      ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ R p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        (∀ t ≥ 0, ∀ ξ ∈ Ξ, ∀ x, GameTheory.IsMonotoneOperatorOn Set.univ (fun y ↦ R t ξ x y)) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
          ∃ aR : ℝ → ℝ, IntegrableOn aR (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, 0 ≤ aR t) ∧
            ∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x ∈ K, ∀ y ∈ YBar, ‖R t ξ x y‖ ≤ aR t) ∧
        IntegrableOn ℓR (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓR t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖R t ξ₁ x₁ y₁ - R t ξ₂ x₂ y₂‖ ≤
            ℓR t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := by
  rfl

/-- **Assumption 1(A2)**: $F$ is continuous on $\mathbb{R}_+ \times \Xi \times \mathbb{R}^n
\times \mathbb{R}^m$, Lipschitz in $(\xi, \mathbf{x}, \mathbf{y})$ with modulus
$\ell_F \in L^1([0, T]; \mathbb{R}_+)$, and strongly monotone in $\mathbf{y}$ with constant
$m_F > 0$. -/
def HasAssumptionA2 (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ℓF : ℝ → ℝ) (mF : ℝ) : Prop :=
  ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
    IntegrableOn ℓF (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓF t) ∧
    0 < mF ∧
    (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
      ‖F t ξ₁ x₁ y₁ - F t ξ₂ x₂ y₂‖ ≤
        ℓF t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x,
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ mF (fun y ↦ F t ξ x y))

/-- Definitional unfolding of `HasAssumptionA2`. -/
lemma hasAssumptionA2_def (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (ℓF : ℝ → ℝ) (mF : ℝ) :
    HasAssumptionA2 T Ξ F ℓF mF =
      (ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        IntegrableOn ℓF (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓF t) ∧
        0 < mF ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖F t ξ₁ x₁ y₁ - F t ξ₂ x₂ y₂‖ ≤
            ℓF t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x,
          GameTheory.IsStronglyMonotoneOperatorOn Set.univ mF (fun y ↦ F t ξ x y))) := by
  rfl

/-- Equivalence characterization of `HasAssumptionA2`. -/
@[simp, grind =]
lemma hasAssumptionA2_iff {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    {F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ℓF : ℝ → ℝ} {mF : ℝ} :
    HasAssumptionA2 T Ξ F ℓF mF ↔
      ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ F p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        IntegrableOn ℓF (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓF t) ∧
        0 < mF ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖F t ξ₁ x₁ y₁ - F t ξ₂ x₂ y₂‖ ≤
            ℓF t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ ∈ Ξ, ∀ x,
          GameTheory.IsStronglyMonotoneOperatorOn Set.univ mF (fun y ↦ F t ξ x y)) := by
  rfl

/-- **Assumption 1(A3)**: $\Phi$ is continuous on $\mathbb{R}_+ \times \Xi \times \mathbb{R}^n
\times \mathbb{R}^m$, Lipschitz in $(\xi, \mathbf{x}, \mathbf{y})$ with modulus
$\ell_\Phi \in L^1([0, T]; \mathbb{R}_+)$, and $\|\Phi(t, \xi, 0, 0)\| \le b_\Phi(t, \xi)$ where
$b_\Phi(t, \bm{\xi}_t) \in L^1(\Omega; \mathbb{R}_+)$ for a.e. $t \in [0, T]$ with
$t \mapsto \mathbb{E}[b_\Phi(t, \bm{\xi}_t)] \in L^1([0, T]; \mathbb{R}_+)$. -/
def HasAssumptionA3 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓΦ : ℝ → ℝ) (bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)) : Prop :=
  ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin m) ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
    IntegrableOn ℓΦ (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓΦ t) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
      ‖Φ t ξ₁ x₁ y₁ - Φ t ξ₂ x₂ y₂‖ ≤
        ℓΦ t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ v ∈ Ξ, 0 ≤ bΦ t v ∧ ‖Φ t v 0 0‖ ≤ bΦ t v) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      Integrable (fun ω ↦ bΦ t (ξ t.toNNReal ω)) P) ∧
    IntegrableOn (fun t ↦ ∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) (Set.Icc 0 T)

/-- Definitional unfolding of `HasAssumptionA3`. -/
lemma hasAssumptionA3_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin ℓ)))
    (Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓΦ : ℝ → ℝ) (bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)) :
    HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ =
      (ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        IntegrableOn ℓΦ (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓΦ t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖Φ t ξ₁ x₁ y₁ - Φ t ξ₂ x₂ y₂‖ ≤
            ℓΦ t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ v ∈ Ξ, 0 ≤ bΦ t v ∧ ‖Φ t v 0 0‖ ≤ bΦ t v) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          Integrable (fun ω ↦ bΦ t (ξ t.toNNReal ω)) P) ∧
        IntegrableOn (fun t ↦ ∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) (Set.Icc 0 T)) := by
  rfl

/-- Equivalence characterization of `HasAssumptionA3`. -/
@[simp, grind =]
lemma hasAssumptionA3_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ} {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    {Φ : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓΦ : ℝ → ℝ} {bΦ : ℝ → EuclideanSpace ℝ (Fin ℓ) → ℝ}
    {ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin ℓ)} :
    HasAssumptionA3 P T Ξ Φ ℓΦ bΦ ξ ↔
      ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin n) ×
              EuclideanSpace ℝ (Fin m) ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.Ici 0 ×ˢ Ξ ×ˢ Set.univ ×ˢ Set.univ) ∧
        IntegrableOn ℓΦ (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, 0 ≤ ℓΦ t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ ξ₁ ∈ Ξ, ∀ ξ₂ ∈ Ξ, ∀ x₁ x₂ y₁ y₂,
          ‖Φ t ξ₁ x₁ y₁ - Φ t ξ₂ x₂ y₂‖ ≤
            ℓΦ t * (‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ v ∈ Ξ, 0 ≤ bΦ t v ∧ ‖Φ t v 0 0‖ ≤ bΦ t v) ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
          Integrable (fun ω ↦ bΦ t (ξ t.toNNReal ω)) P) ∧
        IntegrableOn (fun t ↦ ∫ ω, bΦ t (ξ t.toNNReal ω) ∂P) (Set.Icc 0 T) := by
  rfl

/-- State-Lipschitz modulus of the second-stage response:
$\kappa_Y(t) := (\ell_F(t) + \int_0^t \ell_R(s)\,ds) / m_F$. -/
noncomputable def kappaY (ℓR ℓF : ℝ → ℝ) (mF : ℝ) (t : ℝ) : ℝ :=
  (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) / mF

/-- Definitional unfolding of `kappaY`. -/
lemma kappaY_def (ℓR ℓF : ℝ → ℝ) (mF t : ℝ) :
    kappaY ℓR ℓF mF t = (ℓF t + ∫ s in (0 : ℝ)..t, ℓR s) / mF := by
  rfl

/-- Nonnegativity of `kappaY` for `t ∈ [0, T]` under Assumption 1(A1)–(A2). -/
lemma kappaY_nonneg {ℓR ℓF : ℝ → ℝ} {mF t : ℝ} (ht : 0 ≤ t) (hmF : 0 < mF)
    (hℓF : 0 ≤ ℓF t) (hℓR : ∀ s ∈ Set.Icc 0 t, 0 ≤ ℓR s) :
    0 ≤ kappaY ℓR ℓF mF t := by
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, ℓR s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hℓR s hs
  exact div_nonneg (add_nonneg hℓF hint) hmF.le

/-- Composite Lipschitz weight $\beta(t) := \ell_\Phi(t) \kappa_Y(t)$ bounding the projected
drift Lipschitz modulus. -/
noncomputable def betaModulus (ℓR ℓF ℓΦ : ℝ → ℝ) (mF : ℝ) (t : ℝ) : ℝ :=
  ℓΦ t * kappaY ℓR ℓF mF t

/-- Definitional unfolding of `betaModulus`. -/
lemma betaModulus_def (ℓR ℓF ℓΦ : ℝ → ℝ) (mF t : ℝ) :
    betaModulus ℓR ℓF ℓΦ mF t = ℓΦ t * kappaY ℓR ℓF mF t := by
  rfl

end Assumptions

/-! ### Parametric Optimization Specialization -/

section OptimizationSpecialCase

variable {ℓ n m : ℕ}

/-- **Parametric optimization equivalence (`eq:closed_loop_model_projected_random_opt`)**:
when $r(s, \gamma(s), \mathbf{x}, \cdot)$ and $f(t, \gamma(t), \mathbf{x}, \cdot)$ are convex and
differentiable on $\mathbb{R}^m$ with gradients $R(s, \gamma(s), \mathbf{x}, \cdot)$ and
$F(t, \gamma(t), \mathbf{x}, \cdot)$, and $R$ satisfies a local integrable domination bound in
$\mathbf{y}$ around a point $\mathbf{y}_0$, the second-stage variational inequality is equivalent to
the parametric convex optimization problem
$\mathbf{y} \in \mathrm{argmin}_{\mathbf{z} \in \mathcal{Y}(t, \gamma(t))}
\{\int_0^t r(s, \gamma(s), \mathbf{x}, \mathbf{z})\,ds +
f(t, \gamma(t), \mathbf{x}, \mathbf{z})\}$. -/
theorem isSecondStageVISol_iff_isMinOn
    {r f : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → ℝ}
    {R F : ℝ → EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Y : ℝ → EuclideanSpace ℝ (Fin ℓ) → Set (EuclideanSpace ℝ (Fin m))}
    {t : ℝ} (ht : 0 ≤ t) {γ : ℝ → EuclideanSpace ℝ (Fin ℓ)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv_Y : Convex ℝ (Y t (γ t)))
    (hr_conv : ∀ s ∈ Set.Icc 0 t, ConvexOn ℝ (Y t (γ t)) (fun z ↦ r s (γ s) x z))
    (hf_conv : ConvexOn ℝ (Y t (γ t)) (fun z ↦ f t (γ t) x z))
    (hr_int : ∀ z, IntervalIntegrable (fun s ↦ r s (γ s) x z) volume 0 t)
    (hR_int : ∀ z, IntervalIntegrable (fun s ↦ R s (γ s) x z) volume 0 t)
    (hr_grad : ∀ s ∈ Set.uIoc 0 t, ∀ z,
      HasGradientAt (fun w ↦ r s (γ s) x w) (R s (γ s) x z) z)
    (hf_grad : ∀ z ∈ Y t (γ t),
      HasGradientAt (fun w ↦ f t (γ t) x w) (F t (γ t) x z) z)
    (hdom : ∀ z ∈ Y t (γ t), ∃ (bound : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      IntervalIntegrable bound volume 0 t ∧
      ∀ s ∈ Set.uIoc 0 t, ∀ w ∈ Metric.ball z ε, ‖R s (γ s) x w‖ ≤ bound s)
    {y : EuclideanSpace ℝ (Fin m)} :
    IsSecondStageVISol R F Y t γ x y ↔
      y ∈ Y t (γ t) ∧
        IsMinOn (fun z ↦ (∫ s in (0 : ℝ)..t, r s (γ s) x z) + f t (γ t) x z)
          (Y t (γ t)) y := by
  let obj : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun z ↦ (∫ s in (0 : ℝ)..t, r s (γ s) x z) + f t (γ t) x z
  have hobj_conv : ConvexOn ℝ (Y t (γ t)) obj := by
    refine ConvexOn.add ?_ hf_conv
    refine ⟨hconv_Y, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hint_le : (∫ s in (0 : ℝ)..t, r s (γ s) x (a • z₁ + b • z₂)) ≤
        ∫ s in (0 : ℝ)..t, (a * r s (γ s) x z₁ + b * r s (γ s) x z₂) := by
      refine intervalIntegral.integral_mono_on ht (hr_int _)
        (((hr_int z₁).const_mul a).add ((hr_int z₂).const_mul b)) fun s hs ↦ ?_
      simpa only [smul_eq_mul] using (hr_conv s hs).2 hz₁ hz₂ ha hb hab
    have hint_eq : (∫ s in (0 : ℝ)..t, (a * r s (γ s) x z₁ + b * r s (γ s) x z₂)) =
        a * (∫ s in (0 : ℝ)..t, r s (γ s) x z₁) +
          b * (∫ s in (0 : ℝ)..t, r s (γ s) x z₂) := by
      rw [intervalIntegral.integral_add ((hr_int z₁).const_mul a) ((hr_int z₂).const_mul b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, ← hint_eq] using hint_le
  have hobj_grad : ∀ z ∈ Y t (γ t), HasGradientAt obj (secondStageOp R F t γ x z) z := by
    intro z hz
    obtain ⟨bound, ε, hε, hbound_int, hbound⟩ := hdom z hz
    have hfderiv_r : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → ∀ w ∈ Metric.ball z ε,
        HasFDerivAt (fun w' ↦ r s (γ s) x w')
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (R s (γ s) x w)) w :=
      Eventually.of_forall fun s _ w _ ↦ (hr_grad s (by assumption) w).hasFDerivAt
    have hbound_dual : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → ∀ w ∈ Metric.ball z ε,
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (R s (γ s) x w)‖ ≤ bound s :=
      Eventually.of_forall fun s hs w hw ↦ by
        rw [LinearIsometryEquiv.norm_map]
        exact hbound s hs w hw
    have hae_meas : ∀ᶠ w in 𝓝 z,
        AEStronglyMeasurable (fun s ↦ r s (γ s) x w) (volume.restrict (Set.uIoc 0 t)) :=
      Eventually.of_forall fun w ↦ Set.uIoc_of_le ht ▸ (hr_int w).aestronglyMeasurable
    have hR_ae : AEStronglyMeasurable
        (fun s ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (R s (γ s) x z))
        (volume.restrict (Set.uIoc 0 t)) := by
      rw [Set.uIoc_of_le ht]
      exact (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin m))).continuous.comp_aestronglyMeasurable
          (hR_int z).aestronglyMeasurable
    have hint_fderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (μ := volume) (a := 0) (b := t)
      (F := fun w s ↦ r s (γ s) x w)
      (F' := fun w s ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (R s (γ s) x w))
      (Metric.ball_mem_nhds z hε) hae_meas (hr_int z) hR_ae
      hbound_dual hbound_int hfderiv_r
    have hgrad_int : HasGradientAt (fun w ↦ ∫ s in (0 : ℝ)..t, r s (γ s) x w)
        (∫ s in (0 : ℝ)..t, R s (γ s) x z) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hcomm :
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)))
            (∫ s in (0 : ℝ)..t, R s (γ s) x z)) =
            ∫ s in (0 : ℝ)..t,
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))) (R s (γ s) x z) := by
        exact ((InnerProductSpace.toDual ℝ
          (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap.intervalIntegral_comp_comm
            (hR_int z)).symm
      rw [hcomm]
      exact hint_fderiv
    rw [hasGradientAt_iff_hasFDerivAt, secondStageOp_def, map_add]
    exact hgrad_int.hasFDerivAt.add (hf_grad z hz).hasFDerivAt
  rw [isSecondStageVISol_def]
  exact (GameTheory.mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn hobj_conv
    hobj_grad).symm

end OptimizationSpecialCase

end Papers.arxiv_2608_06923
