module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.EvolutionTransfer
public import Papers.arxiv_2608_05606.FiniteDissipation

import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

/-!
# The Magneto--Quasistatic Subsystem

Formalizes Section 4 (`sec:mqs`) and Subsection 4.1 (`sec:contraction`) of
`paper_weak.tex` (`arXiv:2608.05606`) under standard Lean axioms.

## Main declarations

* `mqsDissipationOp`, `finiteDissipationEquivGraphSpace`, `finiteDissipationDualEquiv`: the closed
  densely defined dissipation operator $K : V_B \subset X_B \to Y$ and exact linear isometry
  equivalences identifying $V_B$ and $V_B'$ with the graph space of $K$ and its strong dual.
* `mqsForm`, `mqsFormOpL`: the closed symmetric nonnegative form $\mathfrak a$ and bounded form
  operator $\mathcal A : V_B \toL V_B'$.
* `mqsRealizationOp`, `mqsGeneratorOp`, `mqsSemigroup`, `selfadjoint_realization`: self-adjoint
  realization $G = K^* K$, m-dissipative generator $A = -G$, and $C_0$-contraction semigroup
  $(T(t))_{t \ge 0}$ on $X_B$.
* `mqsHalfSemigroup`, `mqsExtrapolatedSemigroup`: Hilbert-scale semigroups $T_{1/2}$ on $V_B$ and
  $T_{-1/2}$ on $V_B'$.
* `existsUnique_inhomogeneous_mqs`, `inhomogeneous_mqs_voc`,
  `inhomogeneous_mqs_energy_identity`, `inhomogeneous_mqs_apriori_estimate`,
  `inhomogeneous_mqs_continuous_dependence`, `inhomogeneous_mqs_linfty_estimate`: well-posedness,
  variation of constants, energy identity, Gronwall a priori estimates, continuous dependence, and
  short-time $L^\infty$ bound for the inhomogeneous MQS evolution equation.
* `mqs_test_function_identity`, `mqs_test_function_identity_faraday`: weak test identities.
* `emInputL`, `emInputL_apply_eq_integral`, `emInputL_apply_faradayTest`,
  `exists_emInputL_form_bound`: the impressed-current input operator $\mathcal B_{\mathrm{em}}$.

Source discrepancies: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_05606

open Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti (EvolutionSpace)
open TauCeti.Semigroups (StronglyContinuousSemigroup ContractionSemigroup IsDissipative
  IsMDissipative)
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

/-! ### 1. Dissipation Operator `K`, Graph Space Isometry, Form `𝔞`, and Operator `𝒜` -/

section DissipationOperator

variable {m : ℕ} (b : EddyCurrentBrake m)

private lemma finiteDissipation_norm_sq_split (v : FiniteDissipationSpace b) :
    ‖v‖ ^ 2 = ‖FiniteDissipationSpace.fieldL b v‖ ^ 2 +
      ‖FiniteDissipationSpace.outputL b v‖ ^ 2 := by
  rw [FiniteDissipationSpace.outputL_norm_sq_eq, FiniteDissipationSpace.norm_sq_eq]; ring

/-- Closed densely defined dissipation operator
$K : V_B \subset X_B \to L^2(\Omega_{\mathrm c};\mathbb{R}^3) \times
L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$ mapping $B$ to $(q, h)$ for $(B, q, h) \in V_B$. -/
@[expose] def mqsDissipationOp : MagneticEnergySpace b →ₗ.[ℝ] DissipationOutputSpace b :=
  mkDissipationOp (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b)

/-- Evaluation formula for `mqsDissipationOp` on elements of `FiniteDissipationSpace`. -/
@[simp]
theorem mqsDissipationOp_apply_fieldL (v : FiniteDissipationSpace b) :
    mqsDissipationOp b ⟨FiniteDissipationSpace.fieldL b v, ⟨v, rfl⟩⟩ =
      FiniteDissipationSpace.outputL b v :=
  mkDissipationOp_apply (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) v

/-- Exact linear isometry equivalence identifying `FiniteDissipationSpace b` with
`(mqsDissipationOp b).GraphSpace`. -/
def finiteDissipationEquivGraphSpace :
    FiniteDissipationSpace b ≃ₗᵢ[ℝ] (mqsDissipationOp b).GraphSpace :=
  mkGraphEquiv (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b)

/-- `finiteDissipationEquivGraphSpace` intertwines `fieldL` and `graphInclL`. -/
theorem finiteDissipationEquivGraphSpace_incl (v : FiniteDissipationSpace b) :
    (mqsDissipationOp b).graphInclL (finiteDissipationEquivGraphSpace b v) =
      FiniteDissipationSpace.fieldL b v :=
  mkGraphEquiv_incl (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b) v

/-- `finiteDissipationEquivGraphSpace` intertwines `outputL` and `graphEvalL`. -/
theorem finiteDissipationEquivGraphSpace_eval (v : FiniteDissipationSpace b) :
    (mqsDissipationOp b).graphEvalL (finiteDissipationEquivGraphSpace b v) =
      FiniteDissipationSpace.outputL b v :=
  mkGraphEquiv_eval (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b) v

/-- The dissipation operator `mqsDissipationOp b` is closed. -/
theorem mqsDissipationOp_isClosed : (mqsDissipationOp b).IsClosed :=
  mkDissipationOp_isClosed (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b)

/-- The dissipation operator `mqsDissipationOp b` is densely defined in $X_B$. -/
theorem mqsDissipationOp_dense :
    Dense ((mqsDissipationOp b).domain : Set (MagneticEnergySpace b)) :=
  FiniteDissipationSpace.fieldL_denseRange b

/-- Dual linear isometry equivalence identifying $V_B'$ with the strong dual of
`(mqsDissipationOp b).GraphSpace`. -/
def finiteDissipationDualEquiv :
    StrongDual ℝ (FiniteDissipationSpace b) ≃ₗᵢ[ℝ]
      StrongDual ℝ (mqsDissipationOp b).GraphSpace :=
  mkDualEquiv (finiteDissipationEquivGraphSpace b)

/-- Symmetric nonnegative closed dissipation form
$\mathfrak a(B, C) = \langle K B, K C \rangle_Y$ on $V_B$. -/
def mqsForm (u v : FiniteDissipationSpace b) : ℝ :=
  ⟪FiniteDissipationSpace.outputL b u, FiniteDissipationSpace.outputL b v⟫_ℝ

/-- Decomposition of `mqsForm` into conducting-domain and absorbing-boundary terms. -/
theorem mqsForm_eq_add (u v : FiniteDissipationSpace b) :
    mqsForm b u v =
      ⟪FiniteDissipationSpace.currentL b u, FiniteDissipationSpace.currentL b v⟫_ℝ +
        ⟪FiniteDissipationSpace.bdryFieldL b u, FiniteDissipationSpace.bdryFieldL b v⟫_ℝ :=
  FiniteDissipationSpace.outputL_inner_eq b u v

/-- Symmetry of the dissipation form $\mathfrak a$. -/
theorem mqsForm_symm (u v : FiniteDissipationSpace b) : mqsForm b u v = mqsForm b v u :=
  real_inner_comm _ _

/-- Diagonal evaluation of the dissipation form: $\mathfrak a(u, u) = \|K u\|_Y^2$. -/
theorem mqsForm_self_eq (u : FiniteDissipationSpace b) :
    mqsForm b u u = ‖FiniteDissipationSpace.outputL b u‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

/-- Nonnegativity of the dissipation form $\mathfrak a(u, u) \ge 0$. -/
theorem mqsForm_self_nonneg (u : FiniteDissipationSpace b) : 0 ≤ mqsForm b u u := by
  rw [mqsForm_self_eq]; exact sq_nonneg _

/-- Bounded linear form operator $\mathcal A : V_B \toL V_B'$ induced by $\mathfrak a$. -/
def mqsFormOpL : FiniteDissipationSpace b →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b) :=
  mkFormOpL (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b)

/-- Evaluation formula $\langle \mathcal A u, v \rangle_{V_B', V_B} = \mathfrak a(u, v)$. -/
@[simp]
theorem mqsFormOpL_apply (u v : FiniteDissipationSpace b) :
    mqsFormOpL b u v = mqsForm b u v :=
  mkFormOpL_apply (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b) u v

/-- Contraction bound $\|\mathcal A\|_{\mathcal L(V_B, V_B')} \le 1$. -/
theorem norm_mqsFormOpL_le : ‖mqsFormOpL b‖ ≤ 1 :=
  norm_mkFormOpL_le (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b)

/-- Exact energy norm identity $\langle \mathcal A u, u \rangle + \|u\|_{X_B}^2 = \|u\|_{V_B}^2$. -/
theorem mqsFormOpL_add_field_sq (u : FiniteDissipationSpace b) :
    mqsFormOpL b u u + ‖FiniteDissipationSpace.fieldL b u‖ ^ 2 = ‖u‖ ^ 2 :=
  mkFormOpL_add_field_sq (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b) u

end DissipationOperator

/-! ### 2. Self-Adjoint Realization `G = K^* K`, Generator `A = -G`, and Extrapolated Semigroup -/

section SelfAdjointRealization

variable {m : ℕ} (b : EddyCurrentBrake m)

/-- Unbounded operator $G$ on $X_B$ associated with the closed form $\mathfrak a$. -/
def mqsRealizationOp : MagneticEnergySpace b →ₗ.[ℝ] MagneticEnergySpace b :=
  (mqsDissipationOp b).formOperator

/-- Unbounded MQS semigroup generator $A = -K^* K$ on $X_B$. -/
def mqsGeneratorOp : MagneticEnergySpace b →ₗ.[ℝ] MagneticEnergySpace b :=
  -(mqsDissipationOp b).adjointComp

/-- Strongly continuous contraction semigroup $(T(t))_{t \ge 0}$ on $X_B$ generated by $A$. -/
def mqsSemigroup : ContractionSemigroup (MagneticEnergySpace b) :=
  (mqsDissipationOp b).negAdjointCompSemigroup
    (mqsDissipationOp_isClosed b) (mqsDissipationOp_dense b)

/-- Self-adjoint MQS realization: $G = K^* K$ is self-adjoint and nonnegative, $A = -G$ is
self-adjoint, dissipative, and maximally dissipative, and $A$ generates `mqsSemigroup b`. -/
theorem selfadjoint_realization :
    mqsRealizationOp b = (mqsDissipationOp b).adjointComp ∧
    IsSelfAdjoint (mqsRealizationOp b) ∧
    (∀ x : (mqsRealizationOp b).domain,
      0 ≤ ⟪mqsRealizationOp b x, (x : MagneticEnergySpace b)⟫_ℝ) ∧
    IsSelfAdjoint (mqsGeneratorOp b) ∧
    IsDissipative (mqsGeneratorOp b) ∧
    IsMDissipative (mqsGeneratorOp b) ∧
    (mqsSemigroup b).toStronglyContinuousSemigroup.generator = mqsGeneratorOp b := by
  have hcl := mqsDissipationOp_isClosed b
  have hd := mqsDissipationOp_dense b
  have hmd := (mqsDissipationOp b).isMDissipative_neg_adjointComp hcl hd
  exact ⟨(mqsDissipationOp b).formOperator_eq_adjointComp hd,
    (mqsDissipationOp b).isSelfAdjoint_formOperator hcl hd,
    (mqsDissipationOp b).isNonnegative_formOperator hd,
    isSelfAdjoint_neg_of_dense ((mqsDissipationOp b).dense_adjointComp_domain hcl hd)
      ((mqsDissipationOp b).isSelfAdjoint_adjointComp hcl hd),
    hmd.isDissipative, hmd, (mqsDissipationOp b).negAdjointCompSemigroup_generator hcl hd⟩

/-- Restricted $C_0$-contraction semigroup $(T_{1/2}(t))_{t \ge 0}$ on $X_{1/2} = V_B$. -/
def mqsHalfSemigroup : ContractionSemigroup (FiniteDissipationSpace b) :=
  transferredHalfSemigroup (FiniteDissipationSpace.fieldL b) (FiniteDissipationSpace.outputL b)
    (FiniteDissipationSpace.fieldL_injective b) (finiteDissipation_norm_sq_split b)
    (mqsDissipationOp_dense b)

/-- Extrapolated $C_0$-contraction semigroup $(T_{-1/2}(t))_{t \ge 0}$ on $X_{-1/2} = V_B'$. -/
def mqsExtrapolatedSemigroup : ContractionSemigroup (StrongDual ℝ (FiniteDissipationSpace b)) :=
  transferredExtrapolatedSemigroup (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b)

/-- `fieldL b` intertwines `mqsHalfSemigroup b` and `mqsSemigroup b`. -/
theorem mqsHalfSemigroup_intertwine (t : ℝ≥0) (v : FiniteDissipationSpace b) :
    FiniteDissipationSpace.fieldL b (mqsHalfSemigroup b t v) =
      mqsSemigroup b t (FiniteDissipationSpace.fieldL b v) :=
  transferredHalfSemigroup_intertwine (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) t v

/-- Dual-action formula for `mqsExtrapolatedSemigroup`:
$(T_{-1/2}(t) \ell)(v) = \ell(T_{1/2}(t) v)$. -/
@[simp]
theorem mqsExtrapolatedSemigroup_apply (t : ℝ≥0)
    (ℓ : StrongDual ℝ (FiniteDissipationSpace b)) (v : FiniteDissipationSpace b) :
    mqsExtrapolatedSemigroup b t ℓ v = ℓ (mqsHalfSemigroup b t v) :=
  transferredExtrapolatedSemigroup_apply (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) t ℓ v

/-- Real-time dual-action formula for `mqsExtrapolatedSemigroup`. -/
@[simp]
theorem mqsExtrapolatedSemigroup_realOperator_apply (t : ℝ)
    (ℓ : StrongDual ℝ (FiniteDissipationSpace b)) (v : FiniteDissipationSpace b) :
    (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator t ℓ v =
      ℓ ((mqsHalfSemigroup b).toStronglyContinuousSemigroup.realOperator t v) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, mqsExtrapolatedSemigroup_apply]

private lemma gelfandEmbedL_eq_gelfandDual :
    FiniteDissipationSpace.gelfandEmbedL b = (FiniteDissipationSpace.fieldL b).gelfandDual := by
  ext x v
  rw [FiniteDissipationSpace.gelfandEmbedL_apply, ContinuousLinearMap.gelfandDual_apply]

/-- `mqsExtrapolatedSemigroup` extends `mqsSemigroup` through `gelfandEmbedL`. -/
@[simp]
theorem mqsExtrapolatedSemigroup_gelfandEmbedL (t : ℝ≥0) (x : MagneticEnergySpace b) :
    mqsExtrapolatedSemigroup b t (FiniteDissipationSpace.gelfandEmbedL b x) =
      FiniteDissipationSpace.gelfandEmbedL b (mqsSemigroup b t x) := by
  rw [gelfandEmbedL_eq_gelfandDual]
  exact transferredExtrapolatedSemigroup_gelfandDual (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) t x

/-- Restriction of the extrapolated generator $A_{-1/2}$ to $V_B$: for every $v \in V_B$,
$A_{-1/2} v = -\mathcal A v$ in $V_B'$. -/
theorem mqsExtrapolatedSemigroup_generator_restrict (v : FiniteDissipationSpace b) :
    ∃ hmem : FiniteDissipationSpace.gelfandEmbedL b (FiniteDissipationSpace.fieldL b v) ∈
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.generator.domain,
      (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.generator
          ⟨FiniteDissipationSpace.gelfandEmbedL b (FiniteDissipationSpace.fieldL b v), hmem⟩ =
        -mqsFormOpL b v := by
  rw [gelfandEmbedL_eq_gelfandDual]
  exact transferredExtrapolatedSemigroup_generator_restrict (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) v

end SelfAdjointRealization

/-! ### 3. Inhomogeneous MQS Evolution Equation, Variation of Constants, and A Priori Estimates -/

section InhomogeneousMQS

variable {m : ℕ} (b : EddyCurrentBrake m)

private lemma separableSpace_dissipationOutputSpace :
    SeparableSpace (DissipationOutputSpace b) := by
  have := secondCountableTopology_lp_euclid3 (volume.restrict b.geom.conducting)
  have : SecondCountableTopology (DissipationOutputSpace b) :=
    (WithLp.homeomorphProd 2 (L2On b.geom.conducting)
      b.WeightedTangentialL2).secondCountableTopology
  infer_instance

/-- Existence and uniqueness for the inhomogeneous MQS equation: for $T > 0$, $B_0 \in X_B$, and
$f \in L^2(0, T; V_B')$, there exists a unique weak solution in
$L^2(0, T; V_B) \cap H^1(0, T; V_B') \cap C([0, T]; X_B)$ with $\dot B + \mathcal A B = f$ and
$B(0) = B_0$. -/
theorem existsUnique_inhomogeneous_mqs {T : ℝ} (hT : 0 < T)
    (B₀ : MagneticEnergySpace b) {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ∃! u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T,
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ) ∧
      EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ := by
  have _ : SeparableSpace (DissipationOutputSpace b) := separableSpace_dissipationOutputSpace b
  exact existsUnique_transferred_formEvolution (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) hT B₀ hf

/-- Variation-of-constants formula in $V_B'$ for weak solutions of the inhomogeneous MQS
equation: $B(t) = T(t) B_0 + \int_0^t T_{-1/2}(t - \tau) f(\tau)\,\mathrm d\tau$. -/
theorem inhomogeneous_mqs_voc {T : ℝ} (hT : 0 < T) {B₀ : MagneticEnergySpace b}
    {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    (t : Icc 0 T) :
    FiniteDissipationSpace.gelfandEmbedL b (EvolutionSpace.toContinuousMap hT u t) =
      FiniteDissipationSpace.gelfandEmbedL b
        ((mqsSemigroup b).toStronglyContinuousSemigroup.realOperator (t : ℝ) B₀) +
      ∫ τ in (0 : ℝ)..(t : ℝ),
        (mqsExtrapolatedSemigroup b).toStronglyContinuousSemigroup.realOperator
          ((t : ℝ) - τ) (f τ) := by
  rw [gelfandEmbedL_eq_gelfandDual]
  exact transferred_formEvolution_voc (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) (mqsDissipationOp_dense b) hT hf heq hu₀ t

/-- Energy identity for weak solutions of the inhomogeneous MQS equation:
$\|B(t)\|_{X_B}^2 + 2 \int_0^t \mathfrak a(B(\tau), B(\tau))\,\mathrm d\tau =
\|B_0\|_{X_B}^2 + 2 \int_0^t \langle f(\tau), B(\tau) \rangle_{V_B', V_B}\,\mathrm d\tau$. -/
theorem inhomogeneous_mqs_energy_identity {T : ℝ} (hT : 0 < T) {B₀ : MagneticEnergySpace b}
    {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    (t : Icc 0 T) :
    ‖EvolutionSpace.toContinuousMap hT u t‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), mqsForm b (EvolutionSpace.value u τ) (EvolutionSpace.value u τ) =
    ‖B₀‖ ^ 2 +
      2 * ∫ τ in (0 : ℝ)..(t : ℝ), f τ (EvolutionSpace.value u τ) :=
  transferred_formEvolution_energy_identity (FiniteDissipationSpace.fieldL b)
    (FiniteDissipationSpace.outputL b) (FiniteDissipationSpace.fieldL_injective b)
    (finiteDissipation_norm_sq_split b) hT hf heq hu₀ t

/-- A priori estimate for weak solutions of the inhomogeneous MQS equation with an explicit
constant $C_T > 0$ depending only on $T$. -/
theorem inhomogeneous_mqs_apriori_estimate {T : ℝ} (hT : 0 < T) :
    ∃ C_T > 0, ∀ (B₀ : MagneticEnergySpace b)
      (f : ℝ → StrongDual ℝ (FiniteDissipationSpace b))
      (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
      (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T),
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ) →
      EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀ →
      ‖EvolutionSpace.toContinuousMap hT u‖ + ‖EvolutionSpace.value u‖ +
          ‖EvolutionSpace.timeDeriv u‖ ≤ C_T * (‖B₀‖ + ‖hf.toLp f‖) :=
  abstract_apriori_estimate (norm_mqsFormOpL_le b) (mqsFormOpL_add_field_sq b) hT

private lemma ev_toCont_sub_aux {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {T : ℝ} (hT : 0 < T) (u₁ u₂ : EvolutionSpace ι 0 T)
    (g₁ g₂ : C(Icc 0 T, H))
    (h1 : (fun τ ↦ ι (EvolutionSpace.value u₁ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₁ (Set.projIcc 0 T hT.le τ))
    (h2 : (fun τ ↦ ι (EvolutionSpace.value u₂ τ)) =ᵐ[volume.restrict (Ioo 0 T)]
      fun τ ↦ g₂ (Set.projIcc 0 T hT.le τ)) :
    EvolutionSpace.toContinuousMap hT (u₁ - u₂) = g₁ - g₂ := by
  refine (EvolutionSpace.toContinuousMap_eq_iff hT (u₁ - u₂) (g₁ - g₂)).mpr ?_
  rw [EvolutionSpace.value_sub]
  filter_upwards [h1, h2, Lp.coeFn_sub (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)]
    with τ ht1 ht2 hv
  rw [hv, Pi.sub_apply, map_sub, ht1, ht2, ContinuousMap.sub_apply]

private lemma abstract_continuous_dependence {V H : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V}
    (hA : ‖A‖ ≤ 1) (hG : ∀ v : V, A v v + ‖ι v‖ ^ 2 = ‖v‖ ^ 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ C_T > 0, ∀ (B₀₁ B₀₂ : H) (f₁ f₂ : ℝ → StrongDual ℝ V)
      (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T)))
      (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T)))
      (u₁ u₂ : EvolutionSpace ι 0 T),
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u₁ τ + A (EvolutionSpace.value u₁ τ) = f₁ τ) →
      EvolutionSpace.toContinuousMap hT u₁ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀₁ →
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u₂ τ + A (EvolutionSpace.value u₂ τ) = f₂ τ) →
      EvolutionSpace.toContinuousMap hT u₂ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀₂ →
      ‖EvolutionSpace.toContinuousMap hT (u₁ - u₂)‖ + ‖EvolutionSpace.value (u₁ - u₂)‖ +
          ‖EvolutionSpace.timeDeriv (u₁ - u₂)‖ ≤
        C_T * (‖B₀₁ - B₀₂‖ + ‖hf₁.toLp f₁ - hf₂.toLp f₂‖) := by
  have h0 := @abstract_apriori_estimate V H _ _ _ _ _ _ ι A hA hG T hT
  rcases h0 with ⟨C_T, hCT, hbd⟩
  refine ⟨C_T, hCT, fun B₀₁ B₀₂ f₁ f₂ hf₁ hf₂ u₁ u₂ heq₁ hu₁ heq₂ hu₂ ↦ ?_⟩
  have heq_diff : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv (u₁ - u₂) τ + A (EvolutionSpace.value (u₁ - u₂) τ) =
        (f₁ - f₂) τ := by
    rw [EvolutionSpace.timeDeriv_sub, EvolutionSpace.value_sub]
    filter_upwards [heq₁, heq₂,
      Lp.coeFn_sub (EvolutionSpace.timeDeriv u₁) (EvolutionSpace.timeDeriv u₂),
      Lp.coeFn_sub (EvolutionSpace.value u₁) (EvolutionSpace.value u₂)] with τ h1 h2 hd hv
    rw [hd, hv, Pi.sub_apply, Pi.sub_apply, map_sub, Pi.sub_apply, ← h1, ← h2]; abel
  have hsub := ev_toCont_sub_aux hT u₁ u₂
    (EvolutionSpace.toContinuousMap hT u₁) (EvolutionSpace.toContinuousMap hT u₂)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₁)
    (EvolutionSpace.value_ae_eq_toContinuousMap hT u₂)
  have hu₀_diff :=
    (congrArg (fun g : C(Icc 0 T, H) ↦ g ⟨0, left_mem_Icc.mpr hT.le⟩) hsub).trans
      (by rw [ContinuousMap.sub_apply, hu₁, hu₂])
  exact (hbd (B₀₁ - B₀₂) (f₁ - f₂) (hf₁.sub hf₂) (u₁ - u₂) heq_diff hu₀_diff).trans_eq
    (congrArg (fun x ↦ C_T * (‖B₀₁ - B₀₂‖ + ‖x‖)) (MemLp.toLp_sub hf₁ hf₂))

/-- Continuous dependence of weak solutions of the inhomogeneous MQS equation on initial data
and forcing terms. -/
theorem inhomogeneous_mqs_continuous_dependence {T : ℝ} (hT : 0 < T) :
    ∃ C_T > 0, ∀ (B₀₁ B₀₂ : MagneticEnergySpace b)
      (f₁ f₂ : ℝ → StrongDual ℝ (FiniteDissipationSpace b))
      (hf₁ : MemLp f₁ 2 (volume.restrict (Ioo 0 T)))
      (hf₂ : MemLp f₂ 2 (volume.restrict (Ioo 0 T)))
      (u₁ u₂ : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T),
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u₁ τ + mqsFormOpL b (EvolutionSpace.value u₁ τ) = f₁ τ) →
      EvolutionSpace.toContinuousMap hT u₁ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀₁ →
      (∀ᵐ τ ∂volume.restrict (Ioo 0 T),
        EvolutionSpace.timeDeriv u₂ τ + mqsFormOpL b (EvolutionSpace.value u₂ τ) = f₂ τ) →
      EvolutionSpace.toContinuousMap hT u₂ ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀₂ →
      ‖EvolutionSpace.toContinuousMap hT (u₁ - u₂)‖ + ‖EvolutionSpace.value (u₁ - u₂)‖ +
          ‖EvolutionSpace.timeDeriv (u₁ - u₂)‖ ≤
        C_T * (‖B₀₁ - B₀₂‖ + ‖hf₁.toLp f₁ - hf₂.toLp f₂‖) :=
  abstract_continuous_dependence (norm_mqsFormOpL_le b) (mqsFormOpL_add_field_sq b) hT

/-- Short-time $L^\infty$ estimate for zero initial data: for every $T_0 > 0$, there exists
$C_{T_0} > 0$ such that for all $0 < \delta \le T_0$ and $f \in L^\infty(0, \delta; V_B')$,
$\|B\|_{C([0, \delta]; X_B)} \le C_{T_0}\sqrt{\delta}\,\|f\|_{L^\infty(0, \delta; V_B')}$. -/
theorem inhomogeneous_mqs_linfty_estimate (T₀ : ℝ) :
    ∃ C_T₀ > 0, ∀ {δ : ℝ} (hδ : 0 < δ), δ ≤ T₀ →
      ∀ (f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)),
        MemLp f ∞ (volume.restrict (Ioo 0 δ)) →
        ∀ (u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 δ),
        (∀ᵐ τ ∂volume.restrict (Ioo 0 δ),
          EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ) →
        EvolutionSpace.toContinuousMap hδ u ⟨0, left_mem_Icc.mpr hδ.le⟩ = 0 →
        ‖EvolutionSpace.toContinuousMap hδ u‖ ≤
          C_T₀ * Real.sqrt δ * (eLpNorm f ∞ (volume.restrict (Ioo 0 δ))).toReal :=
  abstract_linfty_estimate (mqsFormOpL_add_field_sq b)

end InhomogeneousMQS

/-! ### 4. Weak Test Identities and Impressed-Current Input Operator `ℬ_em` -/

section TestIdentitiesAndInput

variable {m : ℕ} (b : EddyCurrentBrake m)

/-- Weak test identity for the inhomogeneous MQS equation tested against
$\Phi \in C^1([0, T]; V_B)$ with $\Phi(T) = 0$. -/
theorem mqs_test_function_identity {T : ℝ} (hT : 0 < T) {B₀ : MagneticEnergySpace b}
    {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    {Φ Φ' : ℝ → FiniteDissipationSpace b}
    (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hΦ'_cont : ContinuousOn Φ' (Icc 0 T))
    (hΦ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Φ (Φ' t) t) (hΦ_T : Φ T = 0) :
    (∫ t in (0 : ℝ)..T,
        ⟪EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t),
          FiniteDissipationSpace.fieldL b (Φ' t)⟫_ℝ) +
      ⟪B₀, FiniteDissipationSpace.fieldL b (Φ 0)⟫_ℝ =
    (∫ t in (0 : ℝ)..T, mqsForm b (EvolutionSpace.value u t) (Φ t)) -
      ∫ t in (0 : ℝ)..T, f t (Φ t) := by
  simpa only [mqsFormOpL_apply] using
    abstract_test_function_identity hT hf heq hu₀ hΦ_cont hΦ'_cont hΦ_deriv hΦ_T

private lemma inner_magneticEnergySpace_faradayTest (B : MagneticEnergySpace b)
    (ψ : FaradayTestSpace b) :
    ⟪B, FiniteDissipationSpace.fieldL b (faradayTestToFiniteDissipationL b ψ)⟫_ℝ =
      ∫ ξ in b.geom.domain, ⟪B.val ξ, (b.geom.h1ValueDomL ψ.1) ξ⟫_ℝ := by
  rw [MagneticEnergySpace.inner_eq, faradayTestToFiniteDissipationL_field_val,
    lpMulMatrixL_symm_inner b.reluctivity_posDef.memLp b.reluctivity_posDef.isSymm_ae]
  have hcancel : lpMulMatrixL b.reluctivity_posDef.memLp
      (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp
        (b.geom.h1ValueDomL ψ.1)) = b.geom.h1ValueDomL ψ.1 := by
    rw [← lpMulMatrixEquiv_symm_apply b.reluctivity_posDef, ← lpMulMatrixEquiv_apply]
    exact (lpMulMatrixEquiv b.reluctivity_posDef).apply_symm_apply _
  rw [hcancel, L2.inner_def]

private lemma abstract_test_function_identity_comp {W V H : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : V →L[ℝ] H} {A : V →L[ℝ] StrongDual ℝ V} (L : W →L[ℝ] V)
    (P : H → W → ℝ) (hP : ∀ x w, ⟪x, ι (L w)⟫_ℝ = P x w)
    {T : ℝ} (hT : 0 < T) {B₀ : H} {f : ℝ → StrongDual ℝ V}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {u : EvolutionSpace ι 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + A (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    {φ φ' : ℝ → W} (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt φ (φ' t) t) (hφ_0 : φ 0 = 0) (hφ_T : φ T = 0) :
    ∫ t in (0 : ℝ)..T, A (EvolutionSpace.value u t) (L (φ t)) =
      (∫ t in (0 : ℝ)..T,
          P (EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t)) (φ' t)) +
      ∫ t in (0 : ℝ)..T, f t (L (φ t)) := by
  have hid := abstract_test_function_identity (ι := ι) (A := A) hT hf heq hu₀
    (L.continuous.continuousOn.comp hφ_cont (mapsTo_univ _ _))
    (L.continuous.continuousOn.comp hφ'_cont (mapsTo_univ _ _))
    (fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t ht))
    (by simp [hφ_T])
  simp only [Function.comp_apply, hφ_0, map_zero, inner_zero_right, add_zero] at hid
  have hcongr : ∫ t in (0 : ℝ)..T,
      ⟪EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t), ι (L (φ' t))⟫_ℝ =
      ∫ t in (0 : ℝ)..T,
        P (EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t)) (φ' t) :=
    intervalIntegral.integral_congr fun t _ ↦ hP _ _
  rw [hcongr] at hid
  linarith only [hid]

/-- Weak test identity specialized to Faraday test functions $\varphi \in C_0^1((0, T); \mathcal W)$
with $\varphi(0) = \varphi(T) = 0$. -/
theorem mqs_test_function_identity_faraday {T : ℝ} (hT : 0 < T) {B₀ : MagneticEnergySpace b}
    {f : ℝ → StrongDual ℝ (FiniteDissipationSpace b)}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T)))
    {u : EvolutionSpace (FiniteDissipationSpace.fieldL b) 0 T}
    (heq : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      EvolutionSpace.timeDeriv u τ + mqsFormOpL b (EvolutionSpace.value u τ) = f τ)
    (hu₀ : EvolutionSpace.toContinuousMap hT u ⟨0, left_mem_Icc.mpr hT.le⟩ = B₀)
    {φ φ' : ℝ → FaradayTestSpace b}
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ'_cont : ContinuousOn φ' (Icc 0 T))
    (hφ_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt φ (φ' t) t) (hφ_0 : φ 0 = 0) (hφ_T : φ T = 0) :
    ∫ t in (0 : ℝ)..T,
        mqsForm b (EvolutionSpace.value u t) (faradayTestToFiniteDissipationL b (φ t)) =
      (∫ t in (0 : ℝ)..T, ∫ ξ in b.geom.domain,
        ⟪(EvolutionSpace.toContinuousMap hT u (Set.projIcc 0 T hT.le t)).val ξ,
          (b.geom.h1ValueDomL (φ' t).1) ξ⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, f t (faradayTestToFiniteDissipationL b (φ t)) := by
  simpa only [mqsFormOpL_apply] using
    abstract_test_function_identity_comp (faradayTestToFiniteDissipationL b)
      (fun B ψ ↦ ∫ ξ in b.geom.domain, ⟪B.val ξ, (b.geom.h1ValueDomL ψ.1) ξ⟫_ℝ)
      (inner_magneticEnergySpace_faradayTest b) hT hf heq hu₀ hφ_cont hφ'_cont hφ_deriv hφ_0 hφ_T

private lemma memLp_emCurrent (ι : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun ξ ↦ matAct (b.conductivityInvSqrt ξ) (matActRect (b.winding ξ) ι)) 2
      (volume.restrict b.geom.electromagnet) := by
  have : IsFiniteMeasure (volume.restrict b.geom.electromagnet) :=
    isFiniteMeasure_restrict.mpr b.geom.isBounded_electromagnet.measure_lt_top.ne
  have hσ : MemLp b.conductivityInvSqrt ∞ (volume.restrict b.geom.electromagnet) :=
    b.conductivityInvSqrt_posDef.memLp.mono_measure
      (Measure.restrict_mono b.geom.electromagnet_subset_conducting le_rfl)
  have hχ : MemLp b.winding ∞ (volume.restrict b.geom.electromagnet) :=
    b.winding_memLp.mono_measure
      (Measure.restrict_mono b.geom.electromagnet_subset_domain le_rfl)
  have hcont_rect : Continuous (fun M : Matrix (Fin 3) (Fin m) ℝ ↦ matActRect M ι) := by
    rw [show (fun M : Matrix (Fin 3) (Fin m) ℝ ↦ matActRect M ι) =
        fun M ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin m, M i j * ι j) from
      funext fun M ↦ by ext i; simp]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  have hcont_act : Continuous (fun p : Matrix (Fin 3) (Fin 3) ℝ × Euclid3 ↦ matAct p.1 p.2) := by
    rw [show (fun p : Matrix (Fin 3) (Fin 3) ℝ × Euclid3 ↦ matAct p.1 p.2) =
        fun p ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin 3, p.1 i j * p.2 j) from
      funext fun p ↦ by ext i; simp]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fun_prop)
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ matAct (b.conductivityInvSqrt ξ) (matActRect (b.winding ξ) ι))
      (volume.restrict b.geom.electromagnet) :=
    hcont_act.comp_aestronglyMeasurable
      (hσ.aestronglyMeasurable.prodMk
        (hcont_rect.comp_aestronglyMeasurable hχ.aestronglyMeasurable))
  let Cσ := (eLpNorm b.conductivityInvSqrt ∞ (volume.restrict b.geom.electromagnet)).toReal
  let Cχ := (eLpNorm b.winding ∞ (volume.restrict b.geom.electromagnet)).toReal
  refine MemLp.of_bound hmeas (Cσ * Cχ * ‖ι‖) ?_
  filter_upwards [ae_le_eLpNormEssSup (f := b.conductivityInvSqrt)
      (μ := volume.restrict b.geom.electromagnet),
    ae_le_eLpNormEssSup (f := b.winding)
      (μ := volume.restrict b.geom.electromagnet)] with ξ h1 h2
  have hσ_le : ‖b.conductivityInvSqrt ξ‖ ≤ Cσ := by
    have h1' : ‖b.conductivityInvSqrt ξ‖ₑ ≤
        eLpNorm b.conductivityInvSqrt ∞ (volume.restrict b.geom.electromagnet) := by
      rw [eLpNorm_exponent_top hσ.aestronglyMeasurable]; exact h1
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hσ.eLpNorm_lt_top.ne h1'
  have hχ_le : ‖b.winding ξ‖ ≤ Cχ := by
    have h2' : ‖b.winding ξ‖ₑ ≤
        eLpNorm b.winding ∞ (volume.restrict b.geom.electromagnet) := by
      rw [eLpNorm_exponent_top hχ.aestronglyMeasurable]; exact h2
    simpa only [toReal_eNorm] using ENNReal.toReal_mono hχ.eLpNorm_lt_top.ne h2'
  calc ‖matAct (b.conductivityInvSqrt ξ) (matActRect (b.winding ξ) ι)‖
      ≤ ‖b.conductivityInvSqrt ξ‖ * ‖matActRect (b.winding ξ) ι‖ := norm_matAct_le _ _
    _ ≤ ‖b.conductivityInvSqrt ξ‖ * (‖b.winding ξ‖ * ‖ι‖) :=
        mul_le_mul_of_nonneg_left (norm_matActRect_le _ _) (norm_nonneg _)
    _ ≤ Cσ * (Cχ * ‖ι‖) :=
        mul_le_mul hσ_le (mul_le_mul_of_nonneg_right hχ_le (norm_nonneg _))
          (by positivity) ENNReal.toReal_nonneg
    _ = Cσ * Cχ * ‖ι‖ := by ring

private def emCurrentL : EuclideanSpace ℝ (Fin m) →L[ℝ] L2On b.geom.electromagnet :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ι ↦ (memLp_emCurrent b ι).toLp _
      map_add' := fun ι₁ ι₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_emCurrent b (ι₁ + ι₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_emCurrent b ι₁).toLp _) ((memLp_emCurrent b ι₂).toLp _),
          (memLp_emCurrent b ι₁).coeFn_toLp, (memLp_emCurrent b ι₂).coeFn_toLp]
          with ξ h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, ← matAct_add]
        congr 1; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r ι ↦ by
        apply Lp.ext
        filter_upwards [(memLp_emCurrent b (r • ι)).coeFn_toLp,
          Lp.coeFn_smul r ((memLp_emCurrent b ι).toLp _),
          (memLp_emCurrent b ι).coeFn_toLp] with ξ hr hsm h1
        rw [RingHom.id_apply, hr, hsm, Pi.smul_apply, h1, ← matAct_smul]
        congr 1; ext i; simp [Finset.mul_sum, mul_left_comm] }

private lemma emCurrentL_apply_ae (ι : EuclideanSpace ℝ (Fin m)) :
    (emCurrentL b ι : Euclid3 → Euclid3) =ᵐ[volume.restrict b.geom.electromagnet]
      fun ξ ↦ matAct (b.conductivityInvSqrt ξ) (matActRect (b.winding ξ) ι) :=
  (memLp_emCurrent b ι).coeFn_toLp

/-- Impressed-current input operator $\mathcal B_{\mathrm{em}} : \mathbb{R}^m \toL V_B'$
defined by $\langle \mathcal B_{\mathrm{em}} \iota, C \rangle_{V_B', V_B} =
\int_{\Omega_{\mathrm{em}}} (\sigma^{-1/2} \chi \iota)^\top (K C)_1\,\mathrm d\xi$. -/
def emInputL : EuclideanSpace ℝ (Fin m) →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b) :=
  let restrictCurr : FiniteDissipationSpace b →L[ℝ] L2On b.geom.electromagnet :=
    (lpRestrictL b.geom.electromagnet_subset_conducting).comp (FiniteDissipationSpace.currentL b)
  ((ContinuousLinearMap.compL ℝ (FiniteDissipationSpace b) (L2On b.geom.electromagnet) ℝ).flip
    restrictCurr).comp
      ((InnerProductSpace.toDual ℝ
          (L2On b.geom.electromagnet)).toLinearIsometry.toContinuousLinearMap.comp
        (emCurrentL b))

private lemma emInputL_apply_inner (ι : EuclideanSpace ℝ (Fin m)) (C : FiniteDissipationSpace b) :
    emInputL b ι C =
      ⟪emCurrentL b ι, lpRestrictL b.geom.electromagnet_subset_conducting
        (FiniteDissipationSpace.currentL b C)⟫_ℝ := by
  simp [emInputL]

/-- Integral formula for the impressed-current input operator $\mathcal B_{\mathrm{em}}$. -/
theorem emInputL_apply_eq_integral (ι : EuclideanSpace ℝ (Fin m)) (C : FiniteDissipationSpace b) :
    emInputL b ι C =
      ∫ ξ in b.geom.electromagnet,
        ⟪matAct (b.conductivityInvSqrt ξ) (matActRect (b.winding ξ) ι),
          (FiniteDissipationSpace.currentL b C) ξ⟫_ℝ := by
  rw [emInputL_apply_inner, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [emCurrentL_apply_ae b ι,
    lpRestrictL_apply_ae b.geom.electromagnet_subset_conducting
      (FiniteDissipationSpace.currentL b C)] with ξ h1 h2
  rw [h1, h2]

/-- Evaluation of $\mathcal B_{\mathrm{em}} \iota$ on Faraday test functions
$\varphi \in \mathcal W$:
$\langle \mathcal B_{\mathrm{em}} \iota, \nu^{-1}\varphi \rangle_{V_B', V_B} =
\int_{\Omega_{\mathrm{em}}} (\sigma^{-1} \chi \iota)^\top \mathrm{curl}\,\varphi\,\mathrm d\xi$.
-/
theorem emInputL_apply_faradayTest (ι : EuclideanSpace ℝ (Fin m)) (φ : FaradayTestSpace b) :
    emInputL b ι (faradayTestToFiniteDissipationL b φ) =
      ∫ ξ in b.geom.electromagnet,
        ⟪matAct ((b.emConductivity ξ)⁻¹) (matActRect (b.winding ξ) ι),
          (b.geom.h1CurlDomL φ.1) ξ⟫_ℝ := by
  rw [emInputL_apply_eq_integral, faradayTestToFiniteDissipationL_current]
  refine integral_congr_ae ?_
  have hμ : volume.restrict b.geom.electromagnet ≤ volume.restrict b.geom.conducting :=
    Measure.restrict_mono b.geom.electromagnet_subset_conducting le_rfl
  filter_upwards [ae_mono hμ
      (lpMulMatrixL_apply_ae b.conductivityInvSqrt_posDef.memLp
        (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1))),
    ae_mono hμ (lpRestrictL_apply_ae b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1)),
    ae_mono hμ b.conductivityInvSqrt_posDef.isSymm_ae,
    ae_mono hμ b.conductivityInvSqrt_mul_self_ae,
    b.conductivity_ae_eq_electromagnet] with ξ h1 h2 hsymm hmul hcond
  rw [h1, h2, ← matAct_symm_inner hsymm, ← matAct_mul, hmul, hcond]

/-- Form-level estimate $|\langle \mathcal B_{\mathrm{em}} \iota, C \rangle_{V_B', V_B}| \le
c \|\iota\| \|(K C)_1\|_{L^2(\Omega_{\mathrm c})}$. -/
theorem exists_emInputL_form_bound :
    ∃ c > 0, ∀ (ι : EuclideanSpace ℝ (Fin m)) (C : FiniteDissipationSpace b),
      |emInputL b ι C| ≤ c * ‖ι‖ * ‖FiniteDissipationSpace.currentL b C‖ := by
  refine ⟨‖emCurrentL b‖ + 1, by linarith [norm_nonneg (emCurrentL b)], fun ι C ↦ ?_⟩
  rw [emInputL_apply_inner]
  calc |⟪emCurrentL b ι, lpRestrictL b.geom.electromagnet_subset_conducting
            (FiniteDissipationSpace.currentL b C)⟫_ℝ|
      ≤ ‖emCurrentL b ι‖ * ‖lpRestrictL b.geom.electromagnet_subset_conducting
            (FiniteDissipationSpace.currentL b C)‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖emCurrentL b‖ * ‖ι‖) * ‖FiniteDissipationSpace.currentL b C‖ :=
        mul_le_mul ((emCurrentL b).le_opNorm ι)
          (norm_lpRestrictL_le b.geom.electromagnet_subset_conducting _) (norm_nonneg _)
          (by positivity)
    _ ≤ (‖emCurrentL b‖ + 1) * ‖ι‖ * ‖FiniteDissipationSpace.currentL b C‖ := by
        have h1 : 0 ≤ ‖ι‖ * ‖FiniteDissipationSpace.currentL b C‖ := by positivity
        nlinarith

end TestIdentitiesAndInput

end Papers.arxiv_2608_05606
