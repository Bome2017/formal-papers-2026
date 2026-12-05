module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Thomas, Sachin Shivakumar, Javad
   Mohammadpour Velni, "Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear
   PDEs", arXiv:2604.03399, https://arxiv.org/abs/2604.03399. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03399.Duality
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Linear PI Inequality Formulations and Optimal State-Feedback Controller Synthesis (Section IV)

This module formalizes Section IV of Tristan Thomas, Sachin Shivakumar, and Javad Mohammadpour
Velni, *"Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear PDEs"*
(`arXiv:2604.03399v1`):

* **Theorem 2 (`revised.tex:436-444`, proof `revised.tex:446-461`)**:
  Coercive Lyapunov LPI upper-bounding of the impulse-to-peak norm
  $\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$ via the storage
  function $V(\mathbf{x}) = \langle \mathcal{T}\mathbf{x}, \mathcal{Q}\mathcal{T}\mathbf{x}\rangle$
  under either:
  * **(i) Primal coercive LPI (`CoercivePrimalLPI`)**:
    $\gamma > 0$, $\mathcal{Q} \succeq 0$, $\mathcal{B}^*\mathcal{Q}\mathcal{B} \preceq I$,
    $\mathcal{A}^*\mathcal{Q}\mathcal{T} + \mathcal{T}^*\mathcal{Q}\mathcal{A} \preceq 0$,
    $\frac{1}{\gamma^2}\mathcal{C}^*\mathcal{C} \preceq \mathcal{T}^*\mathcal{Q}\mathcal{T}$;
  * **(ii) Dual coercive LPI (`CoerciveDualLPI`)**:
    $\gamma > 0$, $\mathcal{Q} \succeq 0$, $\mathcal{C}\mathcal{Q}\mathcal{C}^* \preceq I$,
    $\mathcal{A}\mathcal{Q}\mathcal{T}^* + \mathcal{T}\mathcal{Q}\mathcal{A}^* \preceq 0$,
    $\frac{1}{\gamma^2}\mathcal{B}\mathcal{B}^* \preceq \mathcal{T}\mathcal{Q}\mathcal{T}^*$.
* **Theorem 3 (`revised.tex:467-483`, proof `revised.tex:485-521`)**:
  Non-coercive (generalized) Lyapunov LPI upper-bounding of the impulse-to-peak norm
  $\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$ via the storage
  function $V(\mathbf{x}) = \langle \mathcal{T}\mathbf{x}, \mathcal{Q}\mathbf{x}\rangle$ under
  either:
  * **(i) Primal non-coercive LPI (`NoncoercivePrimalLPI`)**:
    $\mathcal{T}^*\mathcal{Q} = \mathcal{Q}^*\mathcal{T} \succeq 0$,
    $\mathcal{A}^*\mathcal{Q} + \mathcal{Q}^*\mathcal{A} \preceq 0$,
    $\begin{bmatrix} \gamma^2 I & \mathcal{C} \\ \mathcal{C}^* & \mathcal{Q}^*\mathcal{T}
    \end{bmatrix} \succeq 0$,
    $\begin{bmatrix} \mathcal{T}^*\mathcal{Q} & \mathcal{Q}^*\mathcal{B} \\
    \mathcal{B}^*\mathcal{Q} & I \end{bmatrix} \succeq 0$;
  * **(ii) Dual non-coercive LPI (`NoncoerciveDualLPI`)**:
    $\mathcal{T}\mathcal{Q} = \mathcal{Q}^*\mathcal{T}^* \succeq 0$,
    $\mathcal{A}\mathcal{Q} + \mathcal{Q}^*\mathcal{A}^* \preceq 0$,
    $\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{Q}^*\mathcal{T}^*
    \end{bmatrix} \succeq 0$,
    $\begin{bmatrix} \mathcal{T}\mathcal{Q} & \mathcal{Q}^*\mathcal{C}^* \\
    \mathcal{C}\mathcal{Q} & I \end{bmatrix} \succeq 0$.
* **Section IV-A & Corollary 1 (`revised.tex:527-623`,
  Eqs. (10)–(11) `\label{eq:PIEcontrol}`)**:
  Controlled PIE systems (`ControlledPIESystem`), closed-loop state-feedback synthesis
  $u(t) = \mathcal{K}\mathbf{x}(t)$ yielding
  $G(\mathcal{T}, \mathcal{A} + \mathcal{B}_2\mathcal{K}, \mathcal{B},
  \mathcal{C} + \mathcal{D}\mathcal{K})$ (`closedLoopSystem`), and **Corollary 1**
  (`controlSynthesis_coercive`, `controlSynthesis_noncoercive`, `controlSynthesis`) proving that
  under the convex change of variable $\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1}$
  (or $\mathcal{K}\mathcal{Q} = \mathcal{Z}$), satisfaction of either set of LPI conditions
  **(i)** (`ControllerSynthesisCoerciveLPI`) or **(ii)** (`ControllerSynthesisNoncoerciveLPI`)
  certifies the closed-loop impulse-to-peak norm bound $\sup_{\|v\|=1} \|z\|_\infty \le \gamma$.

## Main declarations

* `Papers.arxiv_2604_03399.coerciveStorage`
* `Papers.arxiv_2604_03399.CoercivePrimalLPI`
* `Papers.arxiv_2604_03399.CoerciveDualLPI`
* `Papers.arxiv_2604_03399.not_coercivePrimalLPI_nonpos`
* `Papers.arxiv_2604_03399.not_coerciveDualLPI_nonpos`
* `Papers.arxiv_2604_03399.normCoercive_primal`
* `Papers.arxiv_2604_03399.normCoercive_dual`
* `Papers.arxiv_2604_03399.normCoercive`
* `Papers.arxiv_2604_03399.noncoerciveStorage`
* `Papers.arxiv_2604_03399.NoncoercivePrimalLPI`
* `Papers.arxiv_2604_03399.NoncoerciveDualLPI`
* `Papers.arxiv_2604_03399.normNoncoercive_primal`
* `Papers.arxiv_2604_03399.normNoncoercive_dual`
* `Papers.arxiv_2604_03399.normNoncoercive`
* `Papers.arxiv_2604_03399.ControlledPIESystem`
* `Papers.arxiv_2604_03399.ControlledPIESystem.closedLoopSystem`
* `Papers.arxiv_2604_03399.ControllerSynthesisCoerciveLPI`
* `Papers.arxiv_2604_03399.ControllerSynthesisNoncoerciveLPI`
* `Papers.arxiv_2604_03399.controlSynthesis_coercive`
* `Papers.arxiv_2604_03399.controlSynthesis_noncoercive`
* `Papers.arxiv_2604_03399.controlSynthesis`
-/

public section

namespace Papers.arxiv_2604_03399

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

/-! ## 1. Helper Lemmas on Loewner Order and Differentiable Storage Functions -/

private theorem inner_le_inner_of_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : E →L[ℝ] E} (h : S ≤ T) (x : E) :
    ⟪x, S x⟫ ≤ ⟪x, T x⟫ := by
  simpa using ContinuousLinearMap.re_inner_right_le_of_le h x

private theorem inner_nonpos_of_le_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : E →L[ℝ] E} (h : S ≤ 0) (x : E) :
    ⟪x, S x⟫ ≤ 0 := by
  simpa using inner_le_inner_of_le h x

private theorem storage_le_zero_of_hasDerivAt_nonpos {V V' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt V (V' t) t)
    (hnonpos : ∀ t : ℝ, 0 ≤ t → V' t ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    V t ≤ V 0 := by
  have hcont : ContinuousOn V (Set.Ici (0 : ℝ)) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ V (interior (Set.Ici (0 : ℝ))) :=
    fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn V (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    rw [(hderiv s hs0).deriv]
    exact hnonpos s hs0
  exact hanti (Set.mem_Ici.mpr le_rfl) ht ht

/-! ## 2. Coercive Lyapunov LPI Bound (Theorem 2) -/

/-- The coercive storage function
$V(\mathbf{x}) = \langle \mathcal{T}\mathbf{x}, \mathcal{Q}\mathcal{T}\mathbf{x}\rangle$ from the
proof of Theorem 2 (`revised.tex:447`). -/
noncomputable def coerciveStorage {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T Q : H →L[ℝ] H) (x : H) : ℝ :=
  ⟪T x, Q (T x)⟫

theorem coerciveStorage_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T Q : H →L[ℝ] H) (x : H) :
    coerciveStorage T Q x = ⟪T x, Q (T x)⟫ := by rfl

theorem coerciveStorage_eq_inner_adjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T Q : H →L[ℝ] H) (x : H) :
    coerciveStorage T Q x = ⟪x, (T.adjoint ∘L Q ∘L T) x⟫ := by
  rw [coerciveStorage, comp_apply, comp_apply, adjoint_inner_right]

/-- Condition (i) of Theorem 2 (`\label{thm:Normcoercive}`, `revised.tex:438-440`):
$$\gamma > 0, \quad \mathcal{Q} \succeq 0, \quad
\mathcal{B}^*\mathcal{Q}\mathcal{B} \preceq I, \quad
\mathcal{A}^*\mathcal{Q}\mathcal{T} + \mathcal{T}^*\mathcal{Q}\mathcal{A} \preceq 0, \quad
\frac{1}{\gamma^2}\mathcal{C}^*\mathcal{C} \preceq \mathcal{T}^*\mathcal{Q}\mathcal{T}.$$ -/
structure CoercivePrimalLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) : Prop where
  /-- Strict positivity $\gamma > 0$ (`revised.tex:438`). -/
  γ_pos : 0 < γ
  /-- Positivity $\mathcal{Q} \succeq 0$. -/
  Q_nonneg : 0 ≤ Q
  /-- Initial-state operator inequality $\mathcal{B}^*\mathcal{Q}\mathcal{B} \preceq I$. -/
  init_le : sys.B.adjoint ∘L Q ∘L sys.B ≤ 1
  /-- Lyapunov dissipation inequality
  $\mathcal{A}^*\mathcal{Q}\mathcal{T} + \mathcal{T}^*\mathcal{Q}\mathcal{A} \preceq 0$. -/
  lyap_nonpos : sys.A.adjoint ∘L Q ∘L sys.T + sys.T.adjoint ∘L Q ∘L sys.A ≤ 0
  /-- Output operator inequality
  $\frac{1}{\gamma^2}\mathcal{C}^*\mathcal{C} \preceq \mathcal{T}^*\mathcal{Q}\mathcal{T}$. -/
  out_le : (1 / γ ^ 2 : ℝ) • (sys.C.adjoint ∘L sys.C) ≤ sys.T.adjoint ∘L Q ∘L sys.T

/-- Condition (ii) of Theorem 2 (`\label{thm:Normcoercive}`, `revised.tex:438, 441`):
$$\gamma > 0, \quad \mathcal{Q} \succeq 0, \quad
\mathcal{C}\mathcal{Q}\mathcal{C}^* \preceq I, \quad
\mathcal{A}\mathcal{Q}\mathcal{T}^* + \mathcal{T}\mathcal{Q}\mathcal{A}^* \preceq 0, \quad
\frac{1}{\gamma^2}\mathcal{B}\mathcal{B}^* \preceq \mathcal{T}\mathcal{Q}\mathcal{T}^*.$$ -/
structure CoerciveDualLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) : Prop where
  /-- Strict positivity $\gamma > 0$ (`revised.tex:438`). -/
  γ_pos : 0 < γ
  /-- Positivity $\mathcal{Q} \succeq 0$. -/
  Q_nonneg : 0 ≤ Q
  /-- Dual initial-state inequality $\mathcal{C}\mathcal{Q}\mathcal{C}^* \preceq I$. -/
  init_le : sys.C ∘L Q ∘L sys.C.adjoint ≤ 1
  /-- Dual Lyapunov dissipation inequality
  $\mathcal{A}\mathcal{Q}\mathcal{T}^* + \mathcal{T}\mathcal{Q}\mathcal{A}^* \preceq 0$. -/
  lyap_nonpos : sys.A ∘L Q ∘L sys.T.adjoint + sys.T ∘L Q ∘L sys.A.adjoint ≤ 0
  /-- Dual output inequality
  $\frac{1}{\gamma^2}\mathcal{B}\mathcal{B}^* \preceq \mathcal{T}\mathcal{Q}\mathcal{T}^*$. -/
  out_le : (1 / γ ^ 2 : ℝ) • (sys.B ∘L sys.B.adjoint) ≤ sys.T ∘L Q ∘L sys.T.adjoint

/-- Condition (ii) of Theorem 2 for `sys` is literally Condition (i) of Theorem 2 for the dual
system `sys.dual` (`revised.tex:460`). -/
theorem coerciveDualLPI_iff_primal_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) :
    CoerciveDualLPI sys γ Q ↔ CoercivePrimalLPI sys.dual γ Q := by
  constructor
  · rintro ⟨hγ, hQ, hinit, hlyap, hout⟩
    refine ⟨hγ, hQ, ?_, ?_, ?_⟩
    · simpa only [ImpulsePIESystem.dual_B, adjoint_adjoint] using hinit
    · simpa only [ImpulsePIESystem.dual_A, ImpulsePIESystem.dual_T, adjoint_adjoint] using hlyap
    · simpa only [ImpulsePIESystem.dual_C, ImpulsePIESystem.dual_T, adjoint_adjoint] using hout
  · rintro ⟨hγ, hQ, hinit, hlyap, hout⟩
    refine ⟨hγ, hQ, ?_, ?_, ?_⟩
    · simpa only [ImpulsePIESystem.dual_B, adjoint_adjoint] using hinit
    · simpa only [ImpulsePIESystem.dual_A, ImpulsePIESystem.dual_T, adjoint_adjoint] using hlyap
    · simpa only [ImpulsePIESystem.dual_C, ImpulsePIESystem.dual_T, adjoint_adjoint] using hout

/-- Non-positivity obstruction: `CoercivePrimalLPI` cannot hold when $\gamma \le 0$
(`revised.tex:438`). -/
theorem not_coercivePrimalLPI_nonpos {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {γ : ℝ} (hγ : γ ≤ 0) (Q : H →L[ℝ] H) :
    ¬ CoercivePrimalLPI sys γ Q :=
  fun hlpi ↦ not_lt_of_ge hγ hlpi.γ_pos

/-- Non-positivity obstruction: `CoerciveDualLPI` cannot hold when $\gamma \le 0$
(`revised.tex:438`). -/
theorem not_coerciveDualLPI_nonpos {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) {γ : ℝ} (hγ : γ ≤ 0) (Q : H →L[ℝ] H) :
    ¬ CoerciveDualLPI sys γ Q :=
  fun hlpi ↦ not_lt_of_ge hγ hlpi.γ_pos

/-- Initial storage bound $V(\mathbf{x}(0)) = \langle v, \mathcal{B}^*\mathcal{Q}\mathcal{B}v\rangle
\le \|v\|^2$ in the proof of Theorem 2(i) (`revised.tex:447`). -/
theorem coerciveStorage_zero_le {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} {Q : H →L[ℝ] H}
    (hlpi : CoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z) :
    coerciveStorage sys.T Q (x 0) ≤ ‖v‖ ^ 2 := by
  have h0 : coerciveStorage sys.T Q (x 0) = ⟪v, (sys.B.adjoint ∘L Q ∘L sys.B) v⟫ := by
    rw [coerciveStorage, hsol.init, comp_apply, comp_apply, adjoint_inner_right]
  rw [h0]
  calc ⟪v, (sys.B.adjoint ∘L Q ∘L sys.B) v⟫
      ≤ ⟪v, (1 : W →L[ℝ] W) v⟫ := inner_le_inner_of_le hlpi.init_le v
    _ = ‖v‖ ^ 2 := by rw [one_apply_eq_self, real_inner_self_eq_norm_sq]

/-- Time-derivative identity $\dot{V}(\mathbf{x}(t)) = \langle \mathbf{x}(t),
(\mathcal{A}^*\mathcal{Q}\mathcal{T} + \mathcal{T}^*\mathcal{Q}\mathcal{A})\mathbf{x}(t)\rangle$
in the proof of Theorem 2(i) (`revised.tex:449-450`). -/
theorem hasDerivAt_coerciveStorage {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {sys : ImpulsePIESystem H W Z} {Q : H →L[ℝ] H}
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ coerciveStorage sys.T Q (x s))
      ⟪x t, (sys.A.adjoint ∘L Q ∘L sys.T + sys.T.adjoint ∘L Q ∘L sys.A) (x t)⟫ t := by
  have hTx : HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t)) t := hsol.dyn ht
  have hQTx : HasDerivAt (fun s ↦ Q (sys.T (x s))) (Q (sys.A (x t))) t :=
    Q.hasFDerivAt.comp_hasDerivAt t hTx
  have hinner := hTx.inner ℝ hQTx
  have heq :
      ⟪sys.T (x t), Q (sys.A (x t))⟫ + ⟪sys.A (x t), Q (sys.T (x t))⟫ =
        ⟪x t, (sys.A.adjoint ∘L Q ∘L sys.T + sys.T.adjoint ∘L Q ∘L sys.A) (x t)⟫ := by
    rw [add_comm, add_apply, inner_add_right, comp_apply, comp_apply, comp_apply, comp_apply,
      adjoint_inner_right, adjoint_inner_right]
  change HasDerivAt (fun s ↦ coerciveStorage sys.T Q (x s)) _ t at hinner
  rwa [heq] at hinner

/-- Antitonicity $V(\mathbf{x}(t)) \le V(\mathbf{x}(0))$ for all $t \ge 0$ in the proof of
Theorem 2(i) (`revised.tex:449-457`). -/
theorem coerciveStorage_le_zero {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} {Q : H →L[ℝ] H}
    (hlpi : CoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    {t : ℝ} (ht : 0 ≤ t) :
    coerciveStorage sys.T Q (x t) ≤ coerciveStorage sys.T Q (x 0) := by
  refine storage_le_zero_of_hasDerivAt_nonpos
    (fun s hs ↦ hasDerivAt_coerciveStorage hsol hs)
    (fun s _ ↦ inner_nonpos_of_le_zero hlpi.lyap_nonpos (x s)) ht

/-- Output-to-storage bound $\frac{1}{\gamma^2}\|z(t)\|^2 \le V(\mathbf{x}(t))$ and
$\|z(t)\|^2 \le \gamma^2 V(\mathbf{x}(t))$ in the proof of Theorem 2(i) (`revised.tex:453-457`). -/
theorem norm_output_sq_le_coerciveStorage {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : CoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ^ 2 ≤ γ ^ 2 * coerciveStorage sys.T Q (x t) := by
  have h1 : (1 / γ ^ 2) * ‖z t‖ ^ 2 ≤ coerciveStorage sys.T Q (x t) := by
    rw [hsol.out ht, ← real_inner_self_eq_norm_sq, ← adjoint_inner_right sys.C]
    have hsmul :
        (1 / γ ^ 2) * ⟪x t, sys.C.adjoint (sys.C (x t))⟫ =
          ⟪x t, ((1 / γ ^ 2 : ℝ) • (sys.C.adjoint ∘L sys.C)) (x t)⟫ := by
      simp [inner_smul_right]
    rw [hsmul, coerciveStorage_eq_inner_adjoint]
    exact inner_le_inner_of_le hlpi.out_le (x t)
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  calc ‖z t‖ ^ 2 = γ ^ 2 * ((1 / γ ^ 2) * ‖z t‖ ^ 2) := by field_simp
    _ ≤ γ ^ 2 * coerciveStorage sys.T Q (x t) :=
      mul_le_mul_of_nonneg_left h1 hγ2.le

/-- Pointwise output bound $\|z(t)\| \le \gamma \|v\|$ for all $t \ge 0$ under Theorem 2(i)
(`revised.tex:457`). -/
theorem norm_output_le_of_coercivePrimalLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : CoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤ γ * ‖v‖ := by
  have hsq : ‖z t‖ ^ 2 ≤ (γ * ‖v‖) ^ 2 := by
    calc ‖z t‖ ^ 2 ≤ γ ^ 2 * coerciveStorage sys.T Q (x t) :=
          norm_output_sq_le_coerciveStorage hγ hlpi hsol ht
      _ ≤ γ ^ 2 * coerciveStorage sys.T Q (x 0) :=
          mul_le_mul_of_nonneg_left (coerciveStorage_le_zero hlpi hsol ht) (sq_nonneg γ)
      _ ≤ γ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (coerciveStorage_zero_le hlpi hsol) (sq_nonneg γ)
      _ = (γ * ‖v‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hγ.le (norm_nonneg v))).2

/-- **Theorem 2(i) (`revised.tex:436-444`)**:
Under the primal coercive Lyapunov LPI conditions (i),
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normCoercive_primal {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : CoercivePrimalLPI sys γ Q) :
    impulseToPeakNorm sys ≤ γ := by
  refine impulseToPeakNorm_le_of_forall sys hγ.le fun v x z hv hsol t ht ↦ ?_
  simpa [hv] using norm_output_le_of_coercivePrimalLPI hγ hlpi hsol ht

/-- **Theorem 2(ii) (`revised.tex:436-444, 460`)**:
Under the dual coercive Lyapunov LPI conditions (ii), the dual system satisfies
$\|G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)\|_{ip} \le \gamma$, and by
Theorem 1 (`dualityI2P`) the primal system satisfies
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normCoercive_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : CoerciveDualLPI sys γ Q)
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb) :
    familyImpulseToPeakNorm z ≤ γ := by
  rw [dualityI2P hwp]
  have hdual_lpi : CoercivePrimalLPI sys.dual γ Q :=
    (coerciveDualLPI_iff_primal_dual sys γ Q).mp hlpi
  refine familyImpulseToPeakNorm_le_of_forall_le fun vb hvb t ht ↦ ?_
  have hsol_dual : SatisfiesAuxPIE sys.dual vb (xb vb) (zb vb) := by
    rw [← satisfiesDualAuxPIE_eq]
    exact hwp.dual_sol vb
  simpa [hvb] using
    norm_output_le_of_coercivePrimalLPI hγ hdual_lpi hsol_dual ht

/-- **Theorem 2 (`revised.tex:436-444`)**:
Combined primal-or-dual coercive LPI upper bound
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normCoercive {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb)
    (hcond : CoercivePrimalLPI sys γ Q ∨ CoerciveDualLPI sys γ Q) :
    familyImpulseToPeakNorm z ≤ γ := by
  rcases hcond with hprimal | hdual
  · refine familyImpulseToPeakNorm_le_of_forall_le fun v hv t ht ↦ ?_
    simpa [hv] using norm_output_le_of_coercivePrimalLPI hγ hprimal (hwp.primal_sol v) ht
  · exact normCoercive_dual hγ hdual hwp

/-! ## 3. Non-Coercive Lyapunov LPI Bound (Theorem 3) -/

/-- The non-coercive storage function
$V(\mathbf{x}) = \langle \mathcal{T}\mathbf{x}, \mathcal{Q}\mathbf{x}\rangle$ from the proof of
Theorem 3 (`revised.tex:487`). -/
noncomputable def noncoerciveStorage {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T Q : H →L[ℝ] H) (x : H) : ℝ :=
  ⟪T x, Q x⟫

theorem noncoerciveStorage_def {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T Q : H →L[ℝ] H) (x : H) :
    noncoerciveStorage T Q x = ⟪T x, Q x⟫ := by rfl

theorem noncoerciveStorage_eq_inner_T_adjoint_Q {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T Q : H →L[ℝ] H) (x : H) :
    noncoerciveStorage T Q x = ⟪x, (T.adjoint ∘L Q) x⟫ := by
  rw [noncoerciveStorage, comp_apply, adjoint_inner_right]

theorem noncoerciveStorage_eq_inner_Q_adjoint_T {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T Q : H →L[ℝ] H) (x : H) :
    noncoerciveStorage T Q x = ⟪x, (Q.adjoint ∘L T) x⟫ := by
  rw [noncoerciveStorage, real_inner_comm, comp_apply, adjoint_inner_right]

/-- Condition (i) of Theorem 3 (`\label{thm:Normnoncoercive}`, `revised.tex:469-475`):
$$\mathcal{T}^*\mathcal{Q} = \mathcal{Q}^*\mathcal{T} \succeq 0, \quad
\mathcal{A}^*\mathcal{Q} + \mathcal{Q}^*\mathcal{A} \preceq 0,$$
$$\begin{bmatrix} \gamma^2 I & \mathcal{C} \\ \mathcal{C}^* & \mathcal{Q}^*\mathcal{T}
\end{bmatrix} \succeq 0, \quad
\begin{bmatrix} \mathcal{T}^*\mathcal{Q} & \mathcal{Q}^*\mathcal{B} \\ \mathcal{B}^*\mathcal{Q} & I
\end{bmatrix} \succeq 0.$$ -/
structure NoncoercivePrimalLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) : Prop where
  /-- Symmetry condition $\mathcal{T}^*\mathcal{Q} = \mathcal{Q}^*\mathcal{T}$. -/
  symm_TQ : sys.T.adjoint ∘L Q = Q.adjoint ∘L sys.T
  /-- Positivity $\mathcal{T}^*\mathcal{Q} \succeq 0$. -/
  TQ_nonneg : 0 ≤ sys.T.adjoint ∘L Q
  /-- Lyapunov dissipation inequality
  $\mathcal{A}^*\mathcal{Q} + \mathcal{Q}^*\mathcal{A} \preceq 0$. -/
  lyap_nonpos : sys.A.adjoint ∘L Q + Q.adjoint ∘L sys.A ≤ 0
  /-- Output block positivity
  $\begin{bmatrix} \gamma^2 I & \mathcal{C} \\ \mathcal{C}^* & \mathcal{Q}^*\mathcal{T}
  \end{bmatrix} \succeq 0$. -/
  out_block_nonneg :
    0 ≤ blockOp (γ ^ 2 • (1 : Z →L[ℝ] Z)) sys.C sys.C.adjoint (Q.adjoint ∘L sys.T)
  /-- Initial-state block positivity
  $\begin{bmatrix} \mathcal{T}^*\mathcal{Q} & \mathcal{Q}^*\mathcal{B} \\
  \mathcal{B}^*\mathcal{Q} & I \end{bmatrix} \succeq 0$. -/
  init_block_nonneg :
    0 ≤ blockOp (sys.T.adjoint ∘L Q) (Q.adjoint ∘L sys.B) (sys.B.adjoint ∘L Q) (1 : W →L[ℝ] W)

/-- Condition (ii) of Theorem 3 (`\label{thm:Normnoncoercive}`, `revised.tex:476-480`):
$$\mathcal{T}\mathcal{Q} = \mathcal{Q}^*\mathcal{T}^* \succeq 0, \quad
\mathcal{A}\mathcal{Q} + \mathcal{Q}^*\mathcal{A}^* \preceq 0,$$
$$\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{Q}^*\mathcal{T}^*
\end{bmatrix} \succeq 0, \quad
\begin{bmatrix} \mathcal{T}\mathcal{Q} & \mathcal{Q}^*\mathcal{C}^* \\ \mathcal{C}\mathcal{Q} & I
\end{bmatrix} \succeq 0.$$ -/
structure NoncoerciveDualLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) : Prop where
  /-- Dual symmetry condition $\mathcal{T}\mathcal{Q} = \mathcal{Q}^*\mathcal{T}^*$. -/
  symm_TQ : sys.T ∘L Q = Q.adjoint ∘L sys.T.adjoint
  /-- Dual positivity $\mathcal{T}\mathcal{Q} \succeq 0$. -/
  TQ_nonneg : 0 ≤ sys.T ∘L Q
  /-- Dual Lyapunov dissipation inequality
  $\mathcal{A}\mathcal{Q} + \mathcal{Q}^*\mathcal{A}^* \preceq 0$. -/
  lyap_nonpos : sys.A ∘L Q + Q.adjoint ∘L sys.A.adjoint ≤ 0
  /-- Dual output block positivity
  $\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{Q}^*\mathcal{T}^*
  \end{bmatrix} \succeq 0$. -/
  out_block_nonneg :
    0 ≤ blockOp (γ ^ 2 • (1 : W →L[ℝ] W)) sys.B.adjoint sys.B (Q.adjoint ∘L sys.T.adjoint)
  /-- Dual initial-state block positivity
  $\begin{bmatrix} \mathcal{T}\mathcal{Q} & \mathcal{Q}^*\mathcal{C}^* \\
  \mathcal{C}\mathcal{Q} & I \end{bmatrix} \succeq 0$. -/
  init_block_nonneg :
    0 ≤ blockOp (sys.T ∘L Q) (Q.adjoint ∘L sys.C.adjoint) (sys.C ∘L Q) (1 : Z →L[ℝ] Z)

/-- Condition (ii) of Theorem 3 for `sys` is literally Condition (i) of Theorem 3 for the dual
system `sys.dual` (`revised.tex:514`). -/
theorem noncoerciveDualLPI_iff_primal_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ImpulsePIESystem H W Z) (γ : ℝ) (Q : H →L[ℝ] H) :
    NoncoerciveDualLPI sys γ Q ↔ NoncoercivePrimalLPI sys.dual γ Q := by
  constructor
  · rintro ⟨hsym, hTQ, hlyap, hout, hinit⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [ImpulsePIESystem.dual_T, adjoint_adjoint] using hsym
    · simpa only [ImpulsePIESystem.dual_T, adjoint_adjoint] using hTQ
    · simpa only [ImpulsePIESystem.dual_A, adjoint_adjoint] using hlyap
    · simpa only [ImpulsePIESystem.dual_C, ImpulsePIESystem.dual_T, adjoint_adjoint] using hout
    · simpa only [ImpulsePIESystem.dual_B, ImpulsePIESystem.dual_T, adjoint_adjoint] using hinit
  · rintro ⟨hsym, hTQ, hlyap, hout, hinit⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [ImpulsePIESystem.dual_T, adjoint_adjoint] using hsym
    · simpa only [ImpulsePIESystem.dual_T, adjoint_adjoint] using hTQ
    · simpa only [ImpulsePIESystem.dual_A, adjoint_adjoint] using hlyap
    · simpa only [ImpulsePIESystem.dual_C, ImpulsePIESystem.dual_T, adjoint_adjoint] using hout
    · simpa only [ImpulsePIESystem.dual_B, ImpulsePIESystem.dual_T, adjoint_adjoint] using hinit

/-- Initial storage bound $V(\mathbf{x}(0)) \le \|v\|^2$ in the proof of Theorem 3(i)
(`revised.tex:506-512`), proven directly by evaluating the block operator
$\begin{bmatrix} \mathcal{T}^*\mathcal{Q} & \mathcal{Q}^*\mathcal{B} \\
\mathcal{B}^*\mathcal{Q} & I \end{bmatrix} \succeq 0$ on
$\begin{bmatrix} \mathbf{x}(0) \\ -v \end{bmatrix}$:
$$0 \le \left\langle \begin{bmatrix} \mathbf{x}(0) \\ -v \end{bmatrix},
  \begin{bmatrix} \mathcal{T}^*\mathcal{Q} & \mathcal{Q}^*\mathcal{B} \\
  \mathcal{B}^*\mathcal{Q} & I \end{bmatrix}
  \begin{bmatrix} \mathbf{x}(0) \\ -v \end{bmatrix}\right\rangle =
  \|v\|^2 - V(\mathbf{x}(0)).$$ -/
theorem noncoerciveStorage_zero_le {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} {Q : H →L[ℝ] H}
    (hlpi : NoncoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z) :
    noncoerciveStorage sys.T Q (x 0) ≤ ‖v‖ ^ 2 := by
  let u : WithLp 2 (H × W) := WithLp.toLp 2 (x 0, -v)
  have hpos := (nonneg_iff_isPositive.mp hlpi.init_block_nonneg).inner_nonneg_right u
  rw [inner_blockOp_apply] at hpos
  simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, inner_neg_left, inner_neg_right,
    neg_neg] at hpos
  rw [one_apply_eq_self, real_inner_self_eq_norm_sq] at hpos
  have h1 : ⟪x 0, (sys.T.adjoint ∘L Q) (x 0)⟫ = noncoerciveStorage sys.T Q (x 0) :=
    (noncoerciveStorage_eq_inner_T_adjoint_Q sys.T Q (x 0)).symm
  have h2 : ⟪x 0, (Q.adjoint ∘L sys.B) v⟫ = noncoerciveStorage sys.T Q (x 0) := by
    rw [comp_apply, ← hsol.init, ← comp_apply,
      ← noncoerciveStorage_eq_inner_Q_adjoint_T sys.T Q (x 0)]
  have h3 : ⟪v, (sys.B.adjoint ∘L Q) (x 0)⟫ = noncoerciveStorage sys.T Q (x 0) := by
    rw [comp_apply, adjoint_inner_right, ← hsol.init, noncoerciveStorage]
  linarith

/-- Time-derivative identity
$\dot{V}(\mathbf{x}(t)) =
\langle \mathbf{x}(t), (\mathcal{A}^*\mathcal{Q} + \mathcal{Q}^*\mathcal{A})\mathbf{x}(t)\rangle$
in the proof of Theorem 3(i) (`revised.tex:490-496`). -/
theorem hasDerivAt_noncoerciveStorage {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {sys : ImpulsePIESystem H W Z} {Q : H →L[ℝ] H}
    (hsym : sys.T.adjoint ∘L Q = Q.adjoint ∘L sys.T)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    (hx : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ x τ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ noncoerciveStorage sys.T Q (x s))
      ⟪x t, (sys.A.adjoint ∘L Q + Q.adjoint ∘L sys.A) (x t)⟫ t := by
  have hTx : HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t)) t := hsol.dyn ht
  have hQx : HasDerivAt (fun s ↦ Q (x s)) (Q (deriv x t)) t :=
    Q.hasFDerivAt.comp_hasDerivAt t (hx t ht).hasDerivAt
  have hTx' : HasDerivAt (fun s ↦ sys.T (x s)) (sys.T (deriv x t)) t :=
    sys.T.hasFDerivAt.comp_hasDerivAt t (hx t ht).hasDerivAt
  have hTderiv : sys.T (deriv x t) = sys.A (x t) := hTx'.unique hTx
  have hinner := hTx.inner ℝ hQx
  have heq :
      ⟪sys.T (x t), Q (deriv x t)⟫ + ⟪sys.A (x t), Q (x t)⟫ =
        ⟪x t, (sys.A.adjoint ∘L Q + Q.adjoint ∘L sys.A) (x t)⟫ := by
    rw [add_comm, add_apply, inner_add_right, comp_apply, comp_apply, adjoint_inner_right]
    congr 1
    rw [← adjoint_inner_right sys.T, ← comp_apply, hsym, comp_apply, hTderiv]
  change HasDerivAt (fun s ↦ noncoerciveStorage sys.T Q (x s)) _ t at hinner
  rwa [heq] at hinner

/-- Antitonicity $V(\mathbf{x}(t)) \le V(\mathbf{x}(0))$ for all $t \ge 0$ in the proof of
Theorem 3(i) (`revised.tex:488, 513`). -/
theorem noncoerciveStorage_le_zero {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} {Q : H →L[ℝ] H}
    (hlpi : NoncoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    (hx : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ x τ)
    {t : ℝ} (ht : 0 ≤ t) :
    noncoerciveStorage sys.T Q (x t) ≤ noncoerciveStorage sys.T Q (x 0) := by
  refine storage_le_zero_of_hasDerivAt_nonpos
    (fun s hs ↦ hasDerivAt_noncoerciveStorage hlpi.symm_TQ hsol hx hs)
    (fun s _ ↦ inner_nonpos_of_le_zero hlpi.lyap_nonpos (x s)) ht

/-- Output-to-storage bound $\|z(t)\|^2 \le \gamma^2 V(\mathbf{x}(t))$ in the proof of Theorem 3(i)
(`revised.tex:488, 504`), proven directly by evaluating
$\begin{bmatrix} \gamma^2 I & \mathcal{C} \\ \mathcal{C}^* & \mathcal{Q}^*\mathcal{T}
\end{bmatrix} \succeq 0$ on $\begin{bmatrix} -\gamma^{-2} \mathcal{C}\mathbf{x}(t) \\
\mathbf{x}(t) \end{bmatrix}$. -/
theorem norm_output_sq_le_noncoerciveStorage {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : NoncoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ^ 2 ≤ γ ^ 2 * noncoerciveStorage sys.T Q (x t) := by
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  let u : WithLp 2 (Z × H) := WithLp.toLp 2 (-(γ ^ 2)⁻¹ • z t, x t)
  have hpos := (nonneg_iff_isPositive.mp hlpi.out_block_nonneg).inner_nonneg_right u
  rw [inner_blockOp_apply] at hpos
  simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, smul_apply] at hpos
  have hz : sys.C (x t) = z t := (hsol.out ht).symm
  have hCz : ⟪x t, sys.C.adjoint (z t)⟫ = ‖z t‖ ^ 2 := by
    rw [adjoint_inner_right, hz, real_inner_self_eq_norm_sq]
  have hV : ⟪x t, (Q.adjoint ∘L sys.T) (x t)⟫ = noncoerciveStorage sys.T Q (x t) :=
    (noncoerciveStorage_eq_inner_Q_adjoint_T sys.T Q (x t)).symm
  rw [one_apply_eq_self, hz, real_inner_self_eq_norm_sq, hCz, hV] at hpos
  have halg :
      -(γ ^ 2)⁻¹ * (γ ^ 2 * (-(γ ^ 2)⁻¹ * ‖z t‖ ^ 2)) + -(γ ^ 2)⁻¹ * ‖z t‖ ^ 2 +
        -(γ ^ 2)⁻¹ * ‖z t‖ ^ 2 + noncoerciveStorage sys.T Q (x t) =
        noncoerciveStorage sys.T Q (x t) - (γ ^ 2)⁻¹ * ‖z t‖ ^ 2 := by
    field_simp [hγ2.ne']
    ring
  rw [halg, sub_nonneg] at hpos
  calc ‖z t‖ ^ 2 = γ ^ 2 * ((γ ^ 2)⁻¹ * ‖z t‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ2.ne', one_mul]
    _ ≤ γ ^ 2 * noncoerciveStorage sys.T Q (x t) :=
        mul_le_mul_of_nonneg_left hpos hγ2.le

/-- Pointwise output bound $\|z(t)\| \le \gamma \|v\|$ for all $t \ge 0$ under Theorem 3(i)
(`revised.tex:513`). -/
theorem norm_output_le_of_noncoercivePrimalLPI {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : NoncoercivePrimalLPI sys γ Q)
    {v : W} {x : ℝ → H} {z : ℝ → Z} (hsol : SatisfiesAuxPIE sys v x z)
    (hx : ∀ τ : ℝ, 0 ≤ τ → DifferentiableAt ℝ x τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ≤ γ * ‖v‖ := by
  have hsq : ‖z t‖ ^ 2 ≤ (γ * ‖v‖) ^ 2 := by
    calc ‖z t‖ ^ 2 ≤ γ ^ 2 * noncoerciveStorage sys.T Q (x t) :=
          norm_output_sq_le_noncoerciveStorage hγ hlpi hsol ht
      _ ≤ γ ^ 2 * noncoerciveStorage sys.T Q (x 0) :=
          mul_le_mul_of_nonneg_left (noncoerciveStorage_le_zero hlpi hsol hx ht) (sq_nonneg γ)
      _ ≤ γ ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (noncoerciveStorage_zero_le hlpi hsol) (sq_nonneg γ)
      _ = (γ * ‖v‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hγ.le (norm_nonneg v))).2

/-- **Theorem 3(i) (`revised.tex:467-483`)**:
Under the primal non-coercive Lyapunov LPI conditions (i),
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normNoncoercive_primal {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : NoncoercivePrimalLPI sys γ Q)
    {x : W → ℝ → H} {z : W → ℝ → Z}
    (hsol : ∀ v : W, SatisfiesAuxPIE sys v (x v) (z v))
    (hx : ∀ (v : W) (t : ℝ), 0 ≤ t → DifferentiableAt ℝ (x v) t) :
    familyImpulseToPeakNorm z ≤ γ := by
  refine familyImpulseToPeakNorm_le_of_forall_le fun v hv t ht ↦ ?_
  simpa [hv] using norm_output_le_of_noncoercivePrimalLPI hγ hlpi (hsol v) (hx v) ht

/-- **Theorem 3(ii) (`revised.tex:467-483, 514`)**:
Under the dual non-coercive Lyapunov LPI conditions (ii), the dual system satisfies
$\|G(\mathcal{T}^*, \mathcal{A}^*, \mathcal{C}^*, \mathcal{B}^*)\|_{ip} \le \gamma$, and by
Theorem 1 (`dualityI2P`) the primal system satisfies
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normNoncoercive_dual {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    (hlpi : NoncoerciveDualLPI sys γ Q)
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb) :
    familyImpulseToPeakNorm z ≤ γ := by
  rw [dualityI2P hwp]
  have hdual_lpi : NoncoercivePrimalLPI sys.dual γ Q :=
    (noncoerciveDualLPI_iff_primal_dual sys γ Q).mp hlpi
  have hsol_dual : ∀ vb : Z, SatisfiesAuxPIE sys.dual vb (xb vb) (zb vb) := by
    intro vb
    rw [← satisfiesDualAuxPIE_eq]
    exact hwp.dual_sol vb
  exact normNoncoercive_primal hγ hdual_lpi hsol_dual hwp.dual_diff

/-- **Theorem 3 (`revised.tex:467-483`)**:
Combined primal-or-dual non-coercive LPI upper bound
$\|G(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C})\|_{ip} \le \gamma$. -/
theorem normNoncoercive {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ImpulsePIESystem H W Z} {γ : ℝ} (hγ : 0 < γ) {Q : H →L[ℝ] H}
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE sys x z xb zb)
    (hx : ∀ (v : W) (t : ℝ), 0 ≤ t → DifferentiableAt ℝ (x v) t)
    (hcond : NoncoercivePrimalLPI sys γ Q ∨ NoncoerciveDualLPI sys γ Q) :
    familyImpulseToPeakNorm z ≤ γ := by
  rcases hcond with hprimal | hdual
  · exact normNoncoercive_primal hγ hprimal hwp.primal_sol hx
  · exact normNoncoercive_dual hγ hdual hwp

/-! ## 4. Optimal State-Feedback Controller Synthesis (Section IV-A & Corollary 1) -/

/-- Section IV-A Eq. (10) (`\label{eq:PIEcontrol}`, `revised.tex:530-533`): A PIE system with both
impulsive disturbance input $w(t) \in W$ and control input $u(t) \in U$:
$$\partial_t(\mathcal{T}\mathbf{x})(t) =
  \mathcal{A}\mathbf{x}(t) + \mathcal{B}w(t) + \mathcal{B}_2 u(t), \quad
z(t) = \mathcal{C}\mathbf{x}(t) + \mathcal{D}u(t).$$ -/
@[ext]
structure ControlledPIESystem (H W U Z : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  /-- Differential state operator $\mathcal{T} : H \toL[\mathbb{R}] H$. -/
  T : H →L[ℝ] H
  /-- Open-loop dynamics operator $\mathcal{A} : H \toL[\mathbb{R}] H$. -/
  A : H →L[ℝ] H
  /-- Disturbance input operator $\mathcal{B} : W \toL[\mathbb{R}] H$. -/
  B : W →L[ℝ] H
  /-- Control input operator $\mathcal{B}_2 : U \toL[\mathbb{R}] H$. -/
  B₂ : U →L[ℝ] H
  /-- State output operator $\mathcal{C} : H \toL[\mathbb{R}] Z$. -/
  C : H →L[ℝ] Z
  /-- Control feedthrough operator $\mathcal{D} : U \toL[\mathbb{R}] Z$. -/
  D : U →L[ℝ] Z

/-- Closed-loop impulse-input PIE system
$G(\mathcal{T}, \mathcal{A} + \mathcal{B}_2\mathcal{K}, \mathcal{B},
\mathcal{C} + \mathcal{D}\mathcal{K})$ under state-feedback control
$u(t) = \mathcal{K}\mathbf{x}(t)$ (`revised.tex:536-542`, Eq. (11) `\label{eqn:PIEauxwinput}`). -/
noncomputable def ControlledPIESystem.closedLoopSystem {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ControlledPIESystem H W U Z) (K : H →L[ℝ] U) :
    ImpulsePIESystem H W Z where
  T := sys.T
  A := sys.A + sys.B₂ ∘L K
  B := sys.B
  C := sys.C + sys.D ∘L K

@[simp]
theorem ControlledPIESystem.closedLoopSystem_T {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ControlledPIESystem H W U Z) (K : H →L[ℝ] U) :
    (sys.closedLoopSystem K).T = sys.T := by rfl

@[simp]
theorem ControlledPIESystem.closedLoopSystem_A {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ControlledPIESystem H W U Z) (K : H →L[ℝ] U) :
    (sys.closedLoopSystem K).A = sys.A + sys.B₂ ∘L K := by rfl

@[simp]
theorem ControlledPIESystem.closedLoopSystem_B {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ControlledPIESystem H W U Z) (K : H →L[ℝ] U) :
    (sys.closedLoopSystem K).B = sys.B := by rfl

@[simp]
theorem ControlledPIESystem.closedLoopSystem_C {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : ControlledPIESystem H W U Z) (K : H →L[ℝ] U) :
    (sys.closedLoopSystem K).C = sys.C + sys.D ∘L K := by rfl

/-- Condition (i) of Corollary 1 (`\label{cor:control}`, `revised.tex:575-577`):
$$\mathcal{Q} \succ 0, \quad
\mathcal{A}\mathcal{Q}\mathcal{T}^* + \mathcal{B}_2\mathcal{Z}\mathcal{T}^* +
\mathcal{T}\mathcal{Q}\mathcal{A}^* + \mathcal{T}\mathcal{Z}^*\mathcal{B}_2^* \preceq 0,$$
$$\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{T}\mathcal{Q}\mathcal{T}^*
\end{bmatrix} \succeq 0, \quad
\begin{bmatrix} I & (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z}) \\
(\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z})^* & \mathcal{Q} \end{bmatrix} \succeq 0.$$ -/
structure ControllerSynthesisCoerciveLPI {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ControlledPIESystem H W U Z) (γ : ℝ) (Q : H →L[ℝ] H) (Z_op : H →L[ℝ] U) : Prop where
  /-- Strict positivity $\mathcal{Q} \succ 0$. -/
  Q_pos : IsStrictlyPositive Q
  /-- Convexified closed-loop Lyapunov dissipation inequality
  $\mathcal{A}\mathcal{Q}\mathcal{T}^* + \mathcal{B}_2\mathcal{Z}\mathcal{T}^* +
  \mathcal{T}\mathcal{Q}\mathcal{A}^* + \mathcal{T}\mathcal{Z}^*\mathcal{B}_2^* \preceq 0$. -/
  lyap_nonpos :
    sys.A ∘L Q ∘L sys.T.adjoint + sys.B₂ ∘L Z_op ∘L sys.T.adjoint +
      sys.T ∘L Q ∘L sys.A.adjoint + sys.T ∘L Z_op.adjoint ∘L sys.B₂.adjoint ≤ 0
  /-- Disturbance block positivity
  $\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{T}\mathcal{Q}\mathcal{T}^*
  \end{bmatrix} \succeq 0$. -/
  dist_block_nonneg :
    0 ≤ blockOp (γ ^ 2 • (1 : W →L[ℝ] W)) sys.B.adjoint sys.B
      (sys.T ∘L Q ∘L sys.T.adjoint)
  /-- Regulated output block positivity
  $\begin{bmatrix} I & (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z}) \\
  (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z})^* & \mathcal{Q} \end{bmatrix} \succeq 0$. -/
  out_block_nonneg :
    0 ≤ blockOp (1 : Z →L[ℝ] Z) (sys.C ∘L Q + sys.D ∘L Z_op)
      (sys.C ∘L Q + sys.D ∘L Z_op).adjoint Q

/-- Condition (ii) of Corollary 1 (`\label{cor:control}`, `revised.tex:579-583`):
$$\mathcal{Q}^*\mathcal{T}^* = \mathcal{T}\mathcal{Q}, \quad
\mathcal{A}\mathcal{Q} + \mathcal{B}_2\mathcal{Z} +
\mathcal{Q}^*\mathcal{A}^* + \mathcal{Z}^*\mathcal{B}_2^* \preceq 0,$$
$$\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{Q}^*\mathcal{T}^*
\end{bmatrix} \succeq 0, \quad
\begin{bmatrix} I & (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z}) \\
(\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z})^* & \mathcal{Q}^*\mathcal{T}^*
\end{bmatrix} \succeq 0.$$ -/
structure ControllerSynthesisNoncoerciveLPI {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (sys : ControlledPIESystem H W U Z) (γ : ℝ) (Q : H →L[ℝ] H) (Z_op : H →L[ℝ] U) : Prop where
  /-- Symmetry condition $\mathcal{Q}^*\mathcal{T}^* = \mathcal{T}\mathcal{Q}$. -/
  symm_QT : Q.adjoint ∘L sys.T.adjoint = sys.T ∘L Q
  /-- Convexified non-coercive closed-loop Lyapunov dissipation inequality
  $\mathcal{A}\mathcal{Q} + \mathcal{B}_2\mathcal{Z} +
  \mathcal{Q}^*\mathcal{A}^* + \mathcal{Z}^*\mathcal{B}_2^* \preceq 0$. -/
  lyap_nonpos :
    sys.A ∘L Q + sys.B₂ ∘L Z_op + Q.adjoint ∘L sys.A.adjoint +
      Z_op.adjoint ∘L sys.B₂.adjoint ≤ 0
  /-- Disturbance block positivity
  $\begin{bmatrix} \gamma^2 I & \mathcal{B}^* \\ \mathcal{B} & \mathcal{Q}^*\mathcal{T}^*
  \end{bmatrix} \succeq 0$. -/
  dist_block_nonneg :
    0 ≤ blockOp (γ ^ 2 • (1 : W →L[ℝ] W)) sys.B.adjoint sys.B (Q.adjoint ∘L sys.T.adjoint)
  /-- Regulated output block positivity
  $\begin{bmatrix} I & (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z}) \\
  (\mathcal{C}\mathcal{Q} + \mathcal{D}\mathcal{Z})^* & \mathcal{Q}^*\mathcal{T}^*
  \end{bmatrix} \succeq 0$. -/
  out_block_nonneg :
    0 ≤ blockOp (1 : Z →L[ℝ] Z) (sys.C ∘L Q + sys.D ∘L Z_op)
      (sys.C ∘L Q + sys.D ∘L Z_op).adjoint (Q.adjoint ∘L sys.T.adjoint)

/-- Key reduction in the proof of Corollary 1(i) (`revised.tex:588-605`): under the change of
variable $\mathcal{K}\mathcal{Q} = \mathcal{Z}$ (which holds whenever
$\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1}$ for $\mathcal{Q} \succ 0$), Condition (i) of
Corollary 1 implies Condition (ii) of Theorem 2 (`CoerciveDualLPI`) for the closed-loop PIE system
$G(\mathcal{T}, \mathcal{A} + \mathcal{B}_2\mathcal{K}, \mathcal{B},
\mathcal{C} + \mathcal{D}\mathcal{K})$. -/
theorem coerciveDualLPI_closedLoop_of_controllerSynthesis {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ControlledPIESystem H W U Z} {γ : ℝ} (hγ : 0 < γ)
    {Q : H →L[ℝ] H} {Z_op K : H →L[ℝ] U}
    (hlpi : ControllerSynthesisCoerciveLPI sys γ Q Z_op)
    (hKQ : K ∘L Q = Z_op) :
    CoerciveDualLPI (sys.closedLoopSystem K) γ Q := by
  have hQ0 : 0 ≤ Q := hlpi.Q_pos.nonneg
  have hQsa : Q.adjoint = Q :=
    (nonneg_iff_isPositive.mp hQ0).isSelfAdjoint.adjoint_eq
  set C_cl : H →L[ℝ] Z := sys.C + sys.D ∘L K
  have hCQ : sys.C ∘L Q + sys.D ∘L Z_op = C_cl ∘L Q := by
    rw [← hKQ]; ext x; simp [C_cl]
  refine ⟨hγ, hQ0, ?_, ?_, ?_⟩
  · -- Prove `C_cl ∘L Q ∘L C_cl.adjoint ≤ 1` from `out_block_nonneg`
    have hsa_diff : IsSelfAdjoint ((1 : Z →L[ℝ] Z) - C_cl ∘L Q ∘L C_cl.adjoint) := by
      refine (IsSelfAdjoint.one _).sub ?_
      rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hQsa, comp_assoc]
    rw [ControlledPIESystem.closedLoopSystem_C, show sys.C + sys.D ∘L K = C_cl from rfl,
      le_def, isPositive_def', and_iff_right hsa_diff]
    intro vb
    rw [reApplyInnerSelf, RCLike.re_to_real]
    let u : WithLp 2 (Z × H) := WithLp.toLp 2 (vb, -C_cl.adjoint vb)
    have hpos := (nonneg_iff_isPositive.mp hlpi.out_block_nonneg).inner_nonneg_right u
    rw [hCQ, inner_blockOp_apply] at hpos
    simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, adjoint_comp, hQsa, comp_apply] at hpos
    rw [one_apply_eq_self] at hpos
    have h1 : ⟪C_cl.adjoint vb, Q (C_cl.adjoint vb)⟫ = ⟪vb, C_cl (Q (C_cl.adjoint vb))⟫ := by
      rw [adjoint_inner_left]
    rw [real_inner_comm, sub_apply, one_apply_eq_self, comp_apply, comp_apply, inner_sub_right]
    linarith [h1]
  · -- Prove `A_cl ∘L Q ∘L T* + T ∘L Q ∘L A_cl* ≤ 0` from `lyap_nonpos`
    have hlyap_eq :
        (sys.closedLoopSystem K).A ∘L Q ∘L (sys.closedLoopSystem K).T.adjoint +
          (sys.closedLoopSystem K).T ∘L Q ∘L (sys.closedLoopSystem K).A.adjoint =
          sys.A ∘L Q ∘L sys.T.adjoint + sys.B₂ ∘L Z_op ∘L sys.T.adjoint +
            sys.T ∘L Q ∘L sys.A.adjoint + sys.T ∘L Z_op.adjoint ∘L sys.B₂.adjoint := by
      simp only [ControlledPIESystem.closedLoopSystem_A, ControlledPIESystem.closedLoopSystem_T,
        ← hKQ, map_add, adjoint_comp, hQsa, add_comp, comp_add, comp_assoc]
      abel_nf
    rw [hlyap_eq]
    exact hlpi.lyap_nonpos
  · -- Prove `(1 / γ^2) • (B ∘L B*) ≤ T ∘L Q ∘L T*` from `dist_block_nonneg`
    have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
    have hsa_diff :
        IsSelfAdjoint
          (sys.T ∘L Q ∘L sys.T.adjoint - (1 / γ ^ 2 : ℝ) • (sys.B ∘L sys.B.adjoint)) := by
      refine IsSelfAdjoint.sub ?_ ?_
      · rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hQsa, comp_assoc]
      · rw [isSelfAdjoint_iff', map_smul, adjoint_comp, adjoint_adjoint]
    rw [ControlledPIESystem.closedLoopSystem_B, ControlledPIESystem.closedLoopSystem_T,
      le_def, isPositive_def', and_iff_right hsa_diff]
    intro x
    rw [reApplyInnerSelf, RCLike.re_to_real]
    let u : WithLp 2 (W × H) := WithLp.toLp 2 (-(γ ^ 2)⁻¹ • sys.B.adjoint x, x)
    have hpos := (nonneg_iff_isPositive.mp hlpi.dist_block_nonneg).inner_nonneg_right u
    rw [inner_blockOp_apply] at hpos
    simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, map_smul, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, smul_apply, real_inner_self_eq_norm_sq,
      comp_apply] at hpos
    have hBx : ⟪x, sys.B (sys.B.adjoint x)⟫ = ‖sys.B.adjoint x‖ ^ 2 := by
      rw [← adjoint_inner_left sys.B, real_inner_self_eq_norm_sq]
    rw [one_apply_eq_self, real_inner_self_eq_norm_sq, hBx] at hpos
    have halg :
        -(γ ^ 2)⁻¹ * (γ ^ 2 * (-(γ ^ 2)⁻¹ * ‖sys.B.adjoint x‖ ^ 2)) +
          -(γ ^ 2)⁻¹ * ‖sys.B.adjoint x‖ ^ 2 +
          -(γ ^ 2)⁻¹ * ‖sys.B.adjoint x‖ ^ 2 +
          ⟪x, sys.T (Q (sys.T.adjoint x))⟫ =
          ⟪x, sys.T (Q (sys.T.adjoint x))⟫ - (1 / γ ^ 2) * ‖sys.B.adjoint x‖ ^ 2 := by
      field_simp [hγ2.ne']
      ring
    rw [halg] at hpos
    rw [real_inner_comm, sub_apply, smul_apply, comp_apply, comp_apply, comp_apply,
      inner_sub_right, inner_smul_right, hBx]
    exact hpos

/-- Key reduction in the proof of Corollary 1(ii) (`revised.tex:588, 607-622`): under the change of
variable $\mathcal{K}\mathcal{Q} = \mathcal{Z}$, Condition (ii) of Corollary 1 implies
Condition (ii) of Theorem 3 (`NoncoerciveDualLPI`) for the closed-loop PIE system
$G(\mathcal{T}, \mathcal{A} + \mathcal{B}_2\mathcal{K}, \mathcal{B},
\mathcal{C} + \mathcal{D}\mathcal{K})$. -/
theorem noncoerciveDualLPI_closedLoop_of_controllerSynthesis {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {sys : ControlledPIESystem H W U Z} {γ : ℝ}
    {Q : H →L[ℝ] H} {Z_op K : H →L[ℝ] U}
    (hlpi : ControllerSynthesisNoncoerciveLPI sys γ Q Z_op)
    (hKQ : K ∘L Q = Z_op) :
    NoncoerciveDualLPI (sys.closedLoopSystem K) γ Q := by
  set C_cl : H →L[ℝ] Z := sys.C + sys.D ∘L K
  have hCQ : sys.C ∘L Q + sys.D ∘L Z_op = C_cl ∘L Q := by
    rw [← hKQ]; ext x; simp [C_cl]
  have hTQ_nonneg : 0 ≤ sys.T ∘L Q := by
    rw [← hlpi.symm_QT]
    exact nonneg_right_of_blockOp_nonneg hlpi.dist_block_nonneg
  refine ⟨hlpi.symm_QT.symm, hTQ_nonneg, ?_, hlpi.dist_block_nonneg, ?_⟩
  · have hlyap_eq :
        (sys.closedLoopSystem K).A ∘L Q +
          Q.adjoint ∘L (sys.closedLoopSystem K).A.adjoint =
          sys.A ∘L Q + sys.B₂ ∘L Z_op + Q.adjoint ∘L sys.A.adjoint +
            Z_op.adjoint ∘L sys.B₂.adjoint := by
      simp only [ControlledPIESystem.closedLoopSystem_A, ← hKQ, map_add, adjoint_comp,
        add_comp, comp_add, comp_assoc]
      abel_nf
    rw [hlyap_eq]
    exact hlpi.lyap_nonpos
  · -- Swap the two blocks of `hlpi.out_block_nonneg`
    have hout := hlpi.out_block_nonneg
    rw [hCQ, hlpi.symm_QT] at hout
    have hpos_out := nonneg_iff_isPositive.mp hout
    rw [ControlledPIESystem.closedLoopSystem_T, ControlledPIESystem.closedLoopSystem_C,
      show sys.C + sys.D ∘L K = C_cl from rfl, nonneg_iff_isPositive, isPositive_def']
    have hsa_TQ : IsSelfAdjoint (sys.T ∘L Q) :=
      (nonneg_iff_isPositive.mp hTQ_nonneg).isSelfAdjoint
    have hsa_blk :
        IsSelfAdjoint (blockOp (sys.T ∘L Q) (Q.adjoint ∘L C_cl.adjoint) (C_cl ∘L Q) 1) := by
      rw [isSelfAdjoint_blockOp_iff]
      exact ⟨hsa_TQ, IsSelfAdjoint.one _, by simp [adjoint_comp]⟩
    refine ⟨hsa_blk, fun u ↦ ?_⟩
    rw [reApplyInnerSelf, RCLike.re_to_real]
    let u_swap : WithLp 2 (Z × H) := WithLp.toLp 2 (u.snd, u.fst)
    have hinner := hpos_out.inner_nonneg_right u_swap
    rw [inner_blockOp_apply] at hinner
    rw [real_inner_comm, inner_blockOp_apply]
    simp only [u_swap, WithLp.toLp_fst, WithLp.toLp_snd, adjoint_comp] at hinner
    linarith

/-- If $\mathcal{Q} \succ 0$ (`IsStrictlyPositive Q`) and
$\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1}$ (`K = Z_op ∘L Ring.inverse Q`), then
$\mathcal{K}\mathcal{Q} = \mathcal{Z}$ (`revised.tex:585, 588`). -/
theorem comp_eq_of_eq_comp_ringInverse {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {Q : H →L[ℝ] H} (hQ : IsStrictlyPositive Q) {Z_op K : H →L[ℝ] U}
    (hK : K = Z_op ∘L Ring.inverse Q) :
    K ∘L Q = Z_op := by
  rw [hK, comp_assoc]
  have hinv : Ring.inverse Q ∘L Q = 1 := Ring.inverse_mul_cancel Q hQ.isUnit
  rw [hinv, one_def, comp_id]

/-- **Corollary 1(i) (`revised.tex:570-586`)**:
Under the coercive synthesis LPI conditions (i) and state-feedback gain
$\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1}$, the closed-loop system satisfies
$\sup_{\|v\|=1} \|z\|_\infty \le \gamma$. -/
theorem controlSynthesis_coercive {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ControlledPIESystem H W U Z} {γ : ℝ} (hγ : 0 < γ)
    {Q : H →L[ℝ] H} {Z_op K : H →L[ℝ] U}
    (hlpi : ControllerSynthesisCoerciveLPI sys γ Q Z_op)
    (hK : K = Z_op ∘L Ring.inverse Q)
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE (sys.closedLoopSystem K) x z xb zb) :
    familyImpulseToPeakNorm z ≤ γ := by
  have hKQ : K ∘L Q = Z_op := comp_eq_of_eq_comp_ringInverse hlpi.Q_pos hK
  exact normCoercive_dual hγ
    (coerciveDualLPI_closedLoop_of_controllerSynthesis hγ hlpi hKQ) hwp

/-- **Corollary 1(ii) (`revised.tex:570-586`)**:
Under the non-coercive synthesis LPI conditions (ii) and state-feedback gain satisfying
$\mathcal{K}\mathcal{Q} = \mathcal{Z}$ (e.g., $\mathcal{K} = \mathcal{Z}\mathcal{Q}^{-1}$ for
invertible $\mathcal{Q}$), the closed-loop system satisfies
$\sup_{\|v\|=1} \|z\|_\infty \le \gamma$. -/
theorem controlSynthesis_noncoercive {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ControlledPIESystem H W U Z} {γ : ℝ} (hγ : 0 < γ)
    {Q : H →L[ℝ] H} {Z_op K : H →L[ℝ] U}
    (hlpi : ControllerSynthesisNoncoerciveLPI sys γ Q Z_op)
    (hKQ : K ∘L Q = Z_op)
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE (sys.closedLoopSystem K) x z xb zb) :
    familyImpulseToPeakNorm z ≤ γ := by
  exact normNoncoercive_dual hγ
    (noncoerciveDualLPI_closedLoop_of_controllerSynthesis hlpi hKQ) hwp

/-- **Corollary 1 (`revised.tex:570-586`)**:
Combined state-feedback controller synthesis guarantee under either Condition (i) or Condition (ii)
with $\mathcal{K}\mathcal{Q} = \mathcal{Z}$. -/
theorem controlSynthesis {H W U Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] [Nontrivial W]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [Nontrivial Z]
    {sys : ControlledPIESystem H W U Z} {γ : ℝ} (hγ : 0 < γ)
    {Q : H →L[ℝ] H} {Z_op K : H →L[ℝ] U}
    (hKQ : K ∘L Q = Z_op)
    {x : W → ℝ → H} {z : W → ℝ → Z} {xb : Z → ℝ → H} {zb : Z → ℝ → W}
    (hwp : WellPosedAuxPIE (sys.closedLoopSystem K) x z xb zb)
    (hcond :
      ControllerSynthesisCoerciveLPI sys γ Q Z_op ∨
        ControllerSynthesisNoncoerciveLPI sys γ Q Z_op) :
    familyImpulseToPeakNorm z ≤ γ := by
  rcases hcond with hcoer | hnoncoer
  · exact normCoercive_dual hγ
      (coerciveDualLPI_closedLoop_of_controllerSynthesis hγ hcoer hKQ) hwp
  · exact controlSynthesis_noncoercive hγ hnoncoer hKQ hwp

end Papers.arxiv_2604_03399
