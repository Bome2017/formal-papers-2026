module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhe Liu, "An Algebraic Proof of
   Gauge-Fixing Independence", arXiv:2609.05872 (v1), https://arxiv.org/abs/2609.05872. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05872.AlgebraicMainTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6 $U(1)$ Polar Coordinates Example and Feynman-Diagram Identities

Formalizes Section 6 ("Example and Feynman-Diagram Interpretation", lines 1181--1770) of Jiuhe Liu,
"An Algebraic Proof of Gauge-Fixing Independence" (`arXiv:2609.05872v1`), where $M = \mathbb{R}^2
\setminus \{0\}$ carries polar coordinates $(\tilde{r}, \theta)$ with $n = 2$ base coordinates,
$m = 1$ Lagrange multiplier $\lambda$, and $U(1)$-generator $D = \partial_\theta$:

* Polar coordinates $(X^0, X^1, X^2) = (\tilde{r}, \theta, \lambda)$ and ghosts $(c, \bar{c})$,
  abelian unimodular structure `polarLieStruct`, and rotation generator `polarVectorField`;
* Explicit $3 \times 3$ Hessian--constraint matrix `polarB`, its determinant $-a_2 b_\theta^2$,
  explicit inverse `polarBInv`, $1 \times 1$ Faddeev--Popov matrix `polarP`, and all **7 Feynman
  edge propagators** (`polar_propagator_rr` through `polar_propagator_ghost`, lines 1234--1240);
* Truncated Taylor jets `polarActionJet`, `polarDensityJet`, `polarGaugeJet`, the Faddeev--Popov
  operator expansion `faddeevPopovOp_polarGaugeJet` (lines 1218--1220), and the **14-vertex
  interaction action decomposition** `polarIntAction_eq` (lines 1245--1251, Figure 1);
* Explicit 2-vertex Wick expectation `polar_two_vertex_expectation` (line 1517), the connected
  diagram evaluation `polarConnectedDiagram_eval` (line 1558, Figure 2), and its $t$-derivative
  two-diagram split `seriesDeriv_polarConnectedDiagram_const_BP` (lines 1565--1567, Figure 3);
* Diagrammatic $Q_D$ loop-deletion identity (`polar_diagram_QD_identity`, `polar_diagram_QD_split`,
  lines 1647 and 1673--1675), diagrammatic $Q_C$ contraction identity (`polar_diagram_QC_identity`,
  `polar_diagram_QC_split`, lines 1682 and 1752--1753, Figure 4), and constant-$(B, P)$ derivative
  vanishing (`polar_deriv_exp_when_BP_const`, `polar_const_BP_deriv_eq_zero`, lines 1637--1639 and
  1760--1762).

## Source correspondence

* `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`:
  Section 6, lines 1181--1770 of `arXiv:2609.05872v1`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the harmless expository shorthand at line
1220 ($\frac{i}{h} S = \frac{i}{h} f + c L \bar{c}$, restored with $+ \frac{i}{h} \lambda \phi$ on
lines 1221--1222).
-/

public section

namespace Papers.arxiv_2609_05872

open scoped BigOperators Matrix
open FormalBRSTSeries

section PolarSetupAndPropagators

variable {A : Type*} [CommRing A]

/-- Radial fluctuation coordinate $\tilde{r} = X^1$ (`varX 0`) in $R^{3, 1}$. -/
noncomputable def polarVarR : FormalBRSTSeries A 2 1 := varX 0

theorem polarVarR_def : (polarVarR : FormalBRSTSeries A 2 1) = varX 0 := by rfl

/-- Angular coordinate $\theta = X^2$ (`varX 1`) in $R^{3, 1}$. -/
noncomputable def polarVarTheta : FormalBRSTSeries A 2 1 := varX 1

theorem polarVarTheta_def : (polarVarTheta : FormalBRSTSeries A 2 1) = varX 1 := by rfl

/-- Lagrange-multiplier coordinate $\lambda = X^3$ (`varX 2`) in $R^{3, 1}$. -/
noncomputable def polarVarLambda : FormalBRSTSeries A 2 1 := varX 2

theorem polarVarLambda_def : (polarVarLambda : FormalBRSTSeries A 2 1) = varX 2 := by rfl

theorem polarVarLambda_eq_varLambda :
    (polarVarLambda : FormalBRSTSeries A 2 1) = varLambda 0 := by
  rw [polarVarLambda_def, varLambda_def]
  rfl

/-- Ghost generator $c = c^1$ (`varC 0`) in $R^{3, 1}$. -/
noncomputable def polarVarC : FormalBRSTSeries A 2 1 := varC 0

theorem polarVarC_def : (polarVarC : FormalBRSTSeries A 2 1) = varC 0 := by rfl

/-- Antighost generator $\bar{c} = \bar{c}_1$ (`varCBar 0`) in $R^{3, 1}$. -/
noncomputable def polarVarCBar : FormalBRSTSeries A 2 1 := varCBar 0

theorem polarVarCBar_def : (polarVarCBar : FormalBRSTSeries A 2 1) = varCBar 0 := by rfl

/-- Abelian structure constants $f_{11}^1 = 0$ of $\mathfrak{u}(1)$. -/
def polarLieStruct : Fin 1 → Fin 1 → Fin 1 → A := fun _ _ _ ↦ 0

theorem isUnimodularLieStructure_polarLieStruct :
    IsUnimodularLieStructure (polarLieStruct : Fin 1 → Fin 1 → Fin 1 → A) := by
  rw [isUnimodularLieStructure_iff]
  refine ⟨fun _ _ _ ↦ by simp [polarLieStruct], fun _ _ _ _ ↦ by simp [polarLieStruct],
    fun _ ↦ by simp [polarLieStruct]⟩

/-- Polar $U(1)$ generator $D = \partial_\theta$: $(D^r, D^\theta, D^\lambda) = (0, 1, 0)$
(line 1193). -/
noncomputable def polarVectorField : Fin 1 → Fin 3 → FormalBRSTSeries A 2 1 :=
  fun _ i ↦ if i = 1 then 1 else 0

theorem isPureBosonic_polarVectorField (a : Fin 1) (i : Fin 3) :
    IsPureBosonic (polarVectorField a i : FormalBRSTSeries A 2 1) := by
  unfold polarVectorField
  by_cases hi : i = 1
  · simp only [hi, ↓reduceIte]
    have h1 : (1 : FormalBRSTSeries A 2 1) = ofCoeff 1 := by
      rw [← algebraMap_eq_ofCoeff, map_one]
    rw [h1]; exact isPureBosonic_ofCoeff 1
  · simp only [hi, ↓reduceIte]
    have hz : (0 : FormalBRSTSeries A 2 1) = ofCoeff 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    rw [hz]; exact isPureBosonic_ofCoeff 0

theorem polarVectorField_lambda (a b : Fin 1) :
    (polarVectorField a (Fin.natAdd 2 b) : FormalBRSTSeries A 2 1) = 0 := by
  fin_cases a; fin_cases b; rfl

theorem isFormalLieAction_polarVectorField :
    IsFormalLieAction (polarLieStruct : Fin 1 → Fin 1 → Fin 1 → A) polarVectorField := by
  rw [isFormalLieAction_iff]
  intro a b l
  fin_cases a; fin_cases b
  simp [polarLieStruct]

/-- For $D = \partial_\theta$, the Faddeev--Popov entry is $L = \partial_\theta \phi$
(line 1218). -/
theorem faddeevPopovOp_polarVectorField (φ : Fin 1 → FormalBRSTSeries A 2 1) :
    faddeevPopovOp polarVectorField φ 0 0 = partialX 1 (φ 0) := by
  rw [faddeevPopovOp_def, Fin.sum_univ_three]
  simp [polarVectorField]

/-- Any $f \in A[[X^1, X^2, X^3]]$ with $\partial_\theta f = 0$ is invariant under
`polarVectorField` (lines 1195--1196). -/
theorem isInvariantSeries_polarVectorField {f : FormalBRSTSeries A 2 1}
    (hf_inX : IsFormalPowerSeriesInX f) (hf_theta : partialX 1 f = 0) :
    IsInvariantSeries polarVectorField f := by
  rw [isInvariantSeries_iff]
  refine ⟨hf_inX, fun a ↦ ?_⟩
  fin_cases a
  rw [Fin.sum_univ_three]
  simp [polarVectorField, hf_theta]

/-- Any $g \in A[[X^1, X^2, X^3]]$ with $\partial_\theta g = 0$ is an invariant density under
`polarVectorField` (lines 1195--1196). -/
theorem isInvariantDensity_polarVectorField {g : FormalBRSTSeries A 2 1}
    (hg_inX : IsFormalPowerSeriesInX g) (hg_theta : partialX 1 g = 0) :
    IsInvariantDensity polarVectorField g := by
  rw [isInvariantDensity_iff]
  refine ⟨hg_inX, fun a ↦ ?_⟩
  fin_cases a
  rw [Fin.sum_univ_three]
  have hp1 : partialX 1 (1 : FormalBRSTSeries A 2 1) = 0 := by
    have h1 : (1 : FormalBRSTSeries A 2 1) = ofCoeff 1 := by
      rw [← algebraMap_eq_ofCoeff, map_one]
    rw [h1, partialX_ofCoeff]
  simp [polarVectorField, hg_theta, hp1]

/-- Symmetric $3 \times 3$ Hessian--constraint matrix
$B = \begin{pmatrix} a_2 & 0 & b_r \\ 0 & 0 & b_\theta \\ b_r & b_\theta & 0 \end{pmatrix}$
from Section 6 (lines 1222--1226). -/
def polarB (a₂ b_r b_θ : A) : Matrix (Fin 3) (Fin 3) A
  | 0, 0 => a₂
  | 0, 1 => 0
  | 0, 2 => b_r
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => b_θ
  | 2, 0 => b_r
  | 2, 1 => b_θ
  | 2, 2 => 0

/-- $1 \times 1$ Faddeev--Popov matrix $P = (b_\theta)$ from Section 6 (line 1227). -/
def polarP (b_θ : A) : Matrix (Fin 1) (Fin 1) A :=
  fun _ _ ↦ b_θ

theorem isSymm_polarB (a₂ b_r b_θ : A) : (polarB a₂ b_r b_θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det_polarB (a₂ b_r b_θ : A) :
    (polarB a₂ b_r b_θ).det = -(a₂ * b_θ ^ 2) := by
  rw [Matrix.det_fin_three]
  dsimp only [polarB]
  ring

theorem det_polarP (b_θ : A) : (polarP b_θ).det = b_θ := by
  simp [polarP]

theorem isUnit_det_polarB (ua₂ ub_θ : Aˣ) (b_r : A) :
    IsUnit (polarB (ua₂ : A) b_r (ub_θ : A)).det := by
  rw [det_polarB]
  exact (ua₂.isUnit.mul (ub_θ.isUnit.pow 2)).neg

theorem isUnit_det_polarP (ub_θ : Aˣ) : IsUnit (polarP (ub_θ : A)).det := by
  rw [det_polarP]
  exact ub_θ.isUnit

/-- Explicit inverse matrix $B^{-1}$ of `polarB`:
$$B^{-1} = \begin{pmatrix}
  a_2^{-1} & -b_r a_2^{-1} b_\theta^{-1} & 0 \\
  -b_r a_2^{-1} b_\theta^{-1} & b_r^2 a_2^{-1} b_\theta^{-2} & b_\theta^{-1} \\
  0 & b_\theta^{-1} & 0
\end{pmatrix}.$$ -/
def polarBInv (ua₂ ub_θ : Aˣ) (b_r : A) : Matrix (Fin 3) (Fin 3) A
  | 0, 0 => ↑ua₂⁻¹
  | 0, 1 => -(b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹)
  | 0, 2 => 0
  | 1, 0 => -(b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹)
  | 1, 1 => b_r ^ 2 * ↑ua₂⁻¹ * (↑ub_θ⁻¹) ^ 2
  | 1, 2 => ↑ub_θ⁻¹
  | 2, 0 => 0
  | 2, 1 => ↑ub_θ⁻¹
  | 2, 2 => 0

theorem polarB_mul_polarBInv (ua₂ ub_θ : Aˣ) (b_r : A) :
    polarB (ua₂ : A) b_r (ub_θ : A) * polarBInv ua₂ ub_θ b_r = 1 := by
  have ha : (ua₂ : A) * ↑ua₂⁻¹ = 1 := ua₂.mul_inv
  have hb : (ub_θ : A) * ↑ub_θ⁻¹ = 1 := ub_θ.mul_inv
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> dsimp [polarB, polarBInv, Matrix.one_apply]
  · linear_combination ha
  · linear_combination -(b_r * ↑ub_θ⁻¹) * ha
  · ring
  · ring
  · linear_combination hb
  · ring
  · linear_combination -(b_r * ↑ua₂⁻¹) * hb
  · linear_combination b_r ^ 2 * ↑ua₂⁻¹ * ↑ub_θ⁻¹ * hb
  · linear_combination hb

theorem inv_polarB (ua₂ ub_θ : Aˣ) (b_r : A) :
    (polarB (ua₂ : A) b_r (ub_θ : A))⁻¹ = polarBInv ua₂ ub_θ b_r :=
  Matrix.inv_eq_right_inv (polarB_mul_polarBInv ua₂ ub_θ b_r)

theorem inv_polarP (ub_θ : Aˣ) :
    (polarP (ub_θ : A))⁻¹ = polarP (↑ub_θ⁻¹ : A) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i; fin_cases j
  simp [polarP, Matrix.mul_apply]

variable [Algebra ℂ A]

/-- **Section 6 propagator 1** (line 1234):
$\langle \tilde{r}^2 \rangle_{B, P} = ih \, a_2^{-1}$. -/
theorem polar_propagator_rr (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarR * polarVarR) =
      (ihSeries : LaurentPowerSeries A) * ofCoeff (↑ua₂⁻¹ : A) := by
  rw [polarVarR_def, wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)),
    inv_polarB]
  rfl

/-- **Section 6 propagator 2** (line 1235):
$\langle \tilde{r} \theta \rangle_{B, P} = -ih \, \frac{b_r}{a_2 b_\theta}$. -/
theorem polar_propagator_r_theta (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarR * polarVarTheta) =
      -(ihSeries : LaurentPowerSeries A) * ofCoeff (b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹) := by
  rw [polarVarR_def, polarVarTheta_def,
    wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)), inv_polarB]
  have hneg : (ofCoeff (-(b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹)) : LaurentPowerSeries A) =
      -ofCoeff (b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹) := by
    rw [← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, map_neg]
  change (ihSeries : LaurentPowerSeries A) * ofCoeff (-(b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹)) = _
  rw [hneg, mul_neg, neg_mul]

/-- **Section 6 propagator 3** (line 1236):
$\langle \tilde{r} \lambda \rangle_{B, P} = 0$. -/
theorem polar_propagator_r_lambda (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarR * polarVarLambda) = 0 := by
  rw [polarVarR_def, polarVarLambda_def,
    wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)), inv_polarB]
  change (ihSeries : LaurentPowerSeries A) * ofCoeff 0 = 0
  rw [← algebraMap_eq_ofCoeff, map_zero, mul_zero]

/-- **Section 6 propagator 4** (line 1237):
$\langle \theta^2 \rangle_{B, P} = ih \, \frac{b_r^2}{a_2 b_\theta^2}$. -/
theorem polar_propagator_theta_theta (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarTheta * polarVarTheta) =
      (ihSeries : LaurentPowerSeries A) * ofCoeff (b_r ^ 2 * ↑ua₂⁻¹ * (↑ub_θ⁻¹) ^ 2) := by
  rw [polarVarTheta_def,
    wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)), inv_polarB]
  rfl

/-- **Section 6 propagator 5** (line 1238):
$\langle \theta \lambda \rangle_{B, P} = ih \, b_\theta^{-1}$. -/
theorem polar_propagator_theta_lambda (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarTheta * polarVarLambda) =
      (ihSeries : LaurentPowerSeries A) * ofCoeff (↑ub_θ⁻¹ : A) := by
  rw [polarVarTheta_def, polarVarLambda_def,
    wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)), inv_polarB]
  rfl

/-- **Section 6 propagator 6** (line 1239):
$\langle \lambda^2 \rangle_{B, P} = 0$. -/
theorem polar_propagator_lambda_lambda (ua₂ ub_θ : Aˣ) (b_r : A) :
    wickExpectation (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A))
      (polarVarLambda * polarVarLambda) = 0 := by
  rw [polarVarLambda_def,
    wickExpectation_varX_mul_varX (isSymm_polarB (ua₂ : A) b_r (ub_θ : A)), inv_polarB]
  change (ihSeries : LaurentPowerSeries A) * ofCoeff 0 = 0
  rw [← algebraMap_eq_ofCoeff, map_zero, mul_zero]

/-- **Section 6 propagator 7** (line 1240):
$\langle c \bar{c} \rangle_{B, P} = b_\theta^{-1}$. -/
theorem polar_propagator_ghost (B : Matrix (Fin 3) (Fin 3) A) (ub_θ : Aˣ) :
    wickExpectation B (polarP (ub_θ : A)) (polarVarC * polarVarCBar) =
      ofCoeff (↑ub_θ⁻¹ : A) := by
  rw [polarVarC_def, polarVarCBar_def, varC_def, varCBar_def, ofGhost_mul, wickExpectation_ofGhost,
    ghostWick_ghostC_mul_ghostCBar, inv_polarP]
  rfl

end PolarSetupAndPropagators

section PolarVerticesAndDiagrams

variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℂ A]

omit [Algebra ℚ A] in
/-- Scalar reciprocal $\frac{1}{k} \in B$ in a commutative $\mathbb{C}$-algebra $B$. -/
noncomputable def invNatCoeff (B : Type*) [CommRing B] [Algebra ℂ B] (k : ℕ) : B :=
  algebraMap ℂ B ((k : ℂ)⁻¹)

omit [Algebra ℚ A] in
/-- Truncated action jet $f = \frac{1}{2} a_2 \tilde{r}^2 + \frac{1}{6} a_3 \tilde{r}^3 +
\frac{1}{24} a_4 \tilde{r}^4$ (line 1208). -/
noncomputable def polarActionJet (a₂ a₃ a₄ : A) : FormalBRSTSeries A 2 1 :=
  ofCoeff (invNatCoeff A 2 * a₂) * polarVarR ^ 2 +
    ofCoeff (invNatCoeff A 6 * a₃) * polarVarR ^ 3 +
    ofCoeff (invNatCoeff A 24 * a₄) * polarVarR ^ 4

omit [Algebra ℚ A] in
/-- Truncated density jet $g = s_0 + s_1 \tilde{r} + s_2 \tilde{r}^2$ (line 1209). -/
noncomputable def polarDensityJet (s₀ s₁ s₂ : A) : FormalBRSTSeries A 2 1 :=
  ofCoeff s₀ + ofCoeff s₁ * polarVarR + ofCoeff s₂ * polarVarR ^ 2

omit [Algebra ℚ A] in
/-- Truncated gauge-fixing jet $\phi$ through cubic order in $(\tilde{r}, \theta)$
(lines 1210--1213). -/
noncomputable def polarGaugeJet (b_r b_θ b_rr b_rθ b_θθ b_rrr b_rrθ b_rθθ b_θθθ : A) :
    FormalBRSTSeries A 2 1 :=
  ofCoeff b_r * polarVarR + ofCoeff b_θ * polarVarTheta +
    ofCoeff (invNatCoeff A 2 * b_rr) * polarVarR ^ 2 +
    ofCoeff b_rθ * polarVarR * polarVarTheta +
    ofCoeff (invNatCoeff A 2 * b_θθ) * polarVarTheta ^ 2 +
    ofCoeff (invNatCoeff A 6 * b_rrr) * polarVarR ^ 3 +
    ofCoeff (invNatCoeff A 2 * b_rrθ) * polarVarR ^ 2 * polarVarTheta +
    ofCoeff (invNatCoeff A 2 * b_rθθ) * polarVarR * polarVarTheta ^ 2 +
    ofCoeff (invNatCoeff A 6 * b_θθθ) * polarVarTheta ^ 3

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem partialX_one_polarVarR :
    partialX 1 (polarVarR : FormalBRSTSeries A 2 1) = 0 := by
  rw [polarVarR_def, partialX_varX]
  simp

omit [Algebra ℚ A] [Algebra ℂ A] in
private theorem partialX_one_polarVarTheta :
    partialX 1 (polarVarTheta : FormalBRSTSeries A 2 1) = 1 := by
  rw [polarVarTheta_def, partialX_varX]
  simp

omit [Algebra ℚ A] in
/-- Expansion of $L = D^r \partial_r \phi + D^\theta \partial_\theta \phi$ on `polarGaugeJet`
(lines 1218--1220). -/
theorem faddeevPopovOp_polarGaugeJet (b_r b_θ b_rr b_rθ b_θθ b_rrr b_rrθ b_rθθ b_θθθ : A) :
    faddeevPopovOp polarVectorField
      (fun _ ↦ polarGaugeJet b_r b_θ b_rr b_rθ b_θθ b_rrr b_rrθ b_rθθ b_θθθ) 0 0 =
      ofCoeff b_θ + ofCoeff b_θθ * polarVarTheta + ofCoeff b_rθ * polarVarR +
        ofCoeff (invNatCoeff A 2 * b_rrθ) * polarVarR ^ 2 +
        ofCoeff b_rθθ * polarVarR * polarVarTheta +
        ofCoeff (invNatCoeff A 2 * b_θθθ) * polarVarTheta ^ 2 := by
  rw [faddeevPopovOp_polarVectorField]
  unfold polarGaugeJet
  have hr_even : (polarVarR : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
    rw [polarVarR_def]; exact varX_mem_paritySubmodule_zero 0
  have hr2 : partialX 1 ((polarVarR : FormalBRSTSeries A 2 1) ^ 2) = 0 := by
    rw [sq, partialX_mul, partialX_one_polarVarR, zero_mul, mul_zero, add_zero]
  have hr3 : partialX 1 ((polarVarR : FormalBRSTSeries A 2 1) ^ 3) = 0 := by
    rw [pow_succ, partialX_mul, hr2, partialX_one_polarVarR, zero_mul, mul_zero, add_zero]
  have hθ2 : partialX 1 ((polarVarTheta : FormalBRSTSeries A 2 1) ^ 2) =
      ofCoeff 2 * polarVarTheta := by
    rw [sq, partialX_mul, partialX_one_polarVarTheta, one_mul, mul_one,
      ← two_smul ℕ (polarVarTheta : FormalBRSTSeries A 2 1), ← Nat.cast_smul_eq_nsmul A 2,
      Algebra.smul_def, algebraMap_eq_ofCoeff, Nat.cast_two]
  have hθ3 : partialX 1 ((polarVarTheta : FormalBRSTSeries A 2 1) ^ 3) =
      ofCoeff 3 * polarVarTheta ^ 2 := by
    rw [pow_succ, partialX_mul, hθ2, partialX_one_polarVarTheta, mul_one, mul_assoc, ← sq]
    have h1 : (1 : FormalBRSTSeries A 2 1) = ofCoeff 1 := by
      rw [← algebraMap_eq_ofCoeff, map_one]
    conv_lhs => rhs; rw [← one_mul (polarVarTheta ^ 2), h1]
    rw [← add_mul, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_add,
      show (2 + 1 : A) = 3 by norm_num, algebraMap_eq_ofCoeff]
  have hinv2 : invNatCoeff A 2 * 2 = 1 := by
    unfold invNatCoeff; rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul]; norm_num
  have hinv6 : invNatCoeff A 6 * 3 = invNatCoeff A 2 := by
    unfold invNatCoeff; rw [← map_ofNat (algebraMap ℂ A) 3, ← map_mul]; congr 1; norm_num
  simp only [map_add, partialX_mul, partialX_ofCoeff, zero_mul, zero_add,
    partialX_one_polarVarR, partialX_one_polarVarTheta, hr2, hr3, hθ2, hθ3,
    mul_zero, add_zero, mul_one]
  have hc1 :
      ofCoeff (invNatCoeff A 2 * b_θθ) *
        (ofCoeff 2 * (polarVarTheta : FormalBRSTSeries A 2 1)) =
      ofCoeff b_θθ * polarVarTheta := by
    rw [← mul_assoc, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul,
      show invNatCoeff A 2 * b_θθ * 2 = (invNatCoeff A 2 * 2) * b_θθ by ring, hinv2, one_mul,
      algebraMap_eq_ofCoeff]
  have hc2 : ofCoeff (invNatCoeff A 2 * b_rθθ) * (polarVarR : FormalBRSTSeries A 2 1) *
      (ofCoeff 2 * polarVarTheta) =
      ofCoeff b_rθθ * polarVarR * polarVarTheta := by
    have hcomm2 : Commute (polarVarR : FormalBRSTSeries A 2 1) (ofCoeff 2) :=
      commute_of_mem_paritySubmodule_zero hr_even _
    rw [← mul_assoc (ofCoeff _ * polarVarR), mul_assoc (ofCoeff _), hcomm2.eq, ← mul_assoc,
      ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul,
      show invNatCoeff A 2 * b_rθθ * 2 = (invNatCoeff A 2 * 2) * b_rθθ by ring, hinv2, one_mul,
      algebraMap_eq_ofCoeff]
  have hc3 : ofCoeff (invNatCoeff A 6 * b_θθθ) *
      (ofCoeff 3 * (polarVarTheta : FormalBRSTSeries A 2 1) ^ 2) =
      ofCoeff (invNatCoeff A 2 * b_θθθ) * polarVarTheta ^ 2 := by
    rw [← mul_assoc, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul,
      show invNatCoeff A 6 * b_θθθ * 3 = (invNatCoeff A 6 * 3) * b_θθθ by ring, hinv6,
      algebraMap_eq_ofCoeff]
  rw [hc1, hc2, hc3]
  abel

omit [Algebra ℚ A] in
/-- **Section 6 fourteen-vertex interaction action expansion** (lines 1245--1251, Figure 1):
$\frac{i}{h} S_{\mathrm{int}}$ decomposes into the 9 bosonic cubic/quartic vertices and 5
ghost--antighost vertices. -/
theorem polarIntAction_eq (a₂ a₃ a₄ b_r b_θ b_rr b_rθ b_θθ b_rrr b_rrθ b_rθθ b_θθθ : A) :
    let φ : Fin 1 → FormalBRSTSeries A 2 1 :=
      fun _ ↦ polarGaugeJet b_r b_θ b_rr b_rθ b_θθ b_rrr b_rrθ b_rθθ b_θθθ
    iOverHFaddeevPopovIntAction (polarActionJet a₂ a₃ a₄) φ
        (faddeevPopovOp polarVectorField φ) 0 (polarB a₂ b_r b_θ) (polarP b_θ) =
      iOverH *
        (ofCoeff (invNatCoeff A 6 * a₃) * polarVarR ^ 3 +
          ofCoeff (invNatCoeff A 24 * a₄) * polarVarR ^ 4 +
          ofCoeff (invNatCoeff A 2 * b_rr) * polarVarLambda * polarVarR ^ 2 +
          ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta +
          ofCoeff (invNatCoeff A 2 * b_θθ) * polarVarLambda * polarVarTheta ^ 2 +
          ofCoeff (invNatCoeff A 6 * b_rrr) * polarVarLambda * polarVarR ^ 3 +
          ofCoeff (invNatCoeff A 2 * b_rrθ) * polarVarLambda * polarVarR ^ 2 * polarVarTheta +
          ofCoeff (invNatCoeff A 2 * b_rθθ) * polarVarLambda * polarVarR * polarVarTheta ^ 2 +
          ofCoeff (invNatCoeff A 6 * b_θθθ) * polarVarLambda * polarVarTheta ^ 3) +
      (ofCoeff b_θθ * polarVarC * polarVarCBar * polarVarTheta +
        ofCoeff b_rθ * polarVarC * polarVarCBar * polarVarR +
        ofCoeff (invNatCoeff A 2 * b_rrθ) * polarVarC * polarVarCBar * polarVarR ^ 2 +
        ofCoeff b_rθθ * polarVarC * polarVarCBar * polarVarR * polarVarTheta +
        ofCoeff (invNatCoeff A 2 * b_θθθ) * polarVarC * polarVarCBar * polarVarTheta ^ 2) := by
  intro φ
  rw [iOverHFaddeevPopovIntAction_def]
  have hsum1 : (∑ a : Fin 1, varLambda a * φ a) = polarVarLambda * φ 0 := by
    simp [polarVarLambda_eq_varLambda]
  have hghost1 :
      (∑ a : Fin 1, ∑ b : Fin 1,
        varC a * varCBar b * (faddeevPopovOp polarVectorField φ a b - ofCoeff (polarP b_θ a b))) =
      polarVarC * polarVarCBar * (faddeevPopovOp polarVectorField φ 0 0 - ofCoeff b_θ) := by
    simp [polarVarC_def, polarVarCBar_def, polarP]
  rw [hsum1, hghost1, faddeevPopovOp_polarGaugeJet]
  have hquad :
      halfSeries *
        (∑ i : Fin 3, ∑ j : Fin 3,
          (ofCoeff (polarB a₂ b_r b_θ i j) : FormalBRSTSeries A 2 1) * varX i * varX j) =
      ofCoeff (invNatCoeff A 2 * a₂) * polarVarR ^ 2 +
        ofCoeff b_r * polarVarLambda * polarVarR +
        ofCoeff b_θ * polarVarLambda * polarVarTheta := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, polarB]
    change halfSeries *
        ((ofCoeff a₂ * polarVarR * polarVarR + ofCoeff 0 * polarVarR * polarVarTheta +
            ofCoeff b_r * polarVarR * polarVarLambda) +
          (ofCoeff 0 * polarVarTheta * polarVarR + ofCoeff 0 * polarVarTheta * polarVarTheta +
            ofCoeff b_θ * polarVarTheta * polarVarLambda) +
          (ofCoeff b_r * polarVarLambda * polarVarR +
            ofCoeff b_θ * polarVarLambda * polarVarTheta +
            ofCoeff 0 * polarVarLambda * polarVarLambda)) = _
    have hz : (ofCoeff 0 : FormalBRSTSeries A 2 1) = 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    have hrLam : (polarVarR : FormalBRSTSeries A 2 1) * polarVarLambda =
        polarVarLambda * polarVarR :=
      (commute_of_mem_paritySubmodule_zero
        (by rw [polarVarR_def]; exact varX_mem_paritySubmodule_zero 0) polarVarLambda).eq
    have hθLam : (polarVarTheta : FormalBRSTSeries A 2 1) * polarVarLambda =
        polarVarLambda * polarVarTheta :=
      (commute_of_mem_paritySubmodule_zero
        (by rw [polarVarTheta_def]; exact varX_mem_paritySubmodule_zero 1) polarVarLambda).eq
    have hhalf_eq : (halfSeries : FormalBRSTSeries A 2 1) = ofCoeff (invNatCoeff A 2) := by
      rw [halfSeries_def, halfCoeff_def]
      congr 1
    have h2_inv : ∀ c : A,
        ofCoeff (invNatCoeff A 2) *
          (ofCoeff c * (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarR +
            ofCoeff c * polarVarLambda * polarVarR) =
        ofCoeff c * polarVarLambda * polarVarR := fun c ↦ by
      rw [← two_smul ℕ (ofCoeff c * (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarR),
        ← Nat.cast_smul_eq_nsmul A 2, Algebra.smul_def, algebraMap_eq_ofCoeff, Nat.cast_two,
        ← mul_assoc (ofCoeff (invNatCoeff A 2)) (ofCoeff 2),
        ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul]
      have h1 : invNatCoeff A 2 * 2 = 1 := by
        unfold invNatCoeff; rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul]; norm_num
      rw [h1, map_one, one_mul]
    have h2_invθ : ∀ c : A,
        ofCoeff (invNatCoeff A 2) *
          (ofCoeff c * (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarTheta +
            ofCoeff c * polarVarLambda * polarVarTheta) =
        ofCoeff c * polarVarLambda * polarVarTheta := fun c ↦ by
      rw [← two_smul ℕ (ofCoeff c * (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarTheta),
        ← Nat.cast_smul_eq_nsmul A 2, Algebra.smul_def, algebraMap_eq_ofCoeff, Nat.cast_two,
        ← mul_assoc (ofCoeff (invNatCoeff A 2)) (ofCoeff 2),
        ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul]
      have h1 : invNatCoeff A 2 * 2 = 1 := by
        unfold invNatCoeff; rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul]; norm_num
      rw [h1, map_one, one_mul]
    simp only [hz, zero_mul, add_zero, zero_add]
    rw [mul_assoc (ofCoeff b_r) polarVarR polarVarLambda, hrLam, ← mul_assoc,
      mul_assoc (ofCoeff b_θ) polarVarTheta polarVarLambda, hθLam, ← mul_assoc,
      hhalf_eq, mul_assoc (ofCoeff a₂) polarVarR polarVarR, ← sq]
    have hgroup :
        (ofCoeff a₂ * (polarVarR : FormalBRSTSeries A 2 1) ^ 2 +
          ofCoeff b_r * polarVarLambda * polarVarR +
          ofCoeff b_θ * polarVarLambda * polarVarTheta +
          (ofCoeff b_r * polarVarLambda * polarVarR +
            ofCoeff b_θ * polarVarLambda * polarVarTheta)) =
        ofCoeff a₂ * polarVarR ^ 2 +
          (ofCoeff b_r * polarVarLambda * polarVarR + ofCoeff b_r * polarVarLambda * polarVarR) +
          (ofCoeff b_θ * polarVarLambda * polarVarTheta +
            ofCoeff b_θ * polarVarLambda * polarVarTheta) := by abel
    rw [hgroup, mul_add, mul_add, h2_inv, h2_invθ, ← mul_assoc (ofCoeff (invNatCoeff A 2)),
      ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_mul, algebraMap_eq_ofCoeff]
  rw [hquad]
  have hLam_c : ∀ c : A, (polarVarLambda : FormalBRSTSeries A 2 1) * ofCoeff c =
      ofCoeff c * polarVarLambda := fun c ↦
    (commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero c)
      polarVarLambda).symm.eq
  have hcc : ∀ c : A,
      (polarVarC : FormalBRSTSeries A 2 1) * polarVarCBar * ofCoeff c =
        ofCoeff c * polarVarC * polarVarCBar := fun c ↦ by
    rw [(commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero c)
      (polarVarC * polarVarCBar)).symm.eq, mul_assoc]
  unfold polarActionJet φ polarGaugeJet
  have hz0 : (ofCoeff 0 : FormalBRSTSeries A 2 1) = 0 := by
    rw [← algebraMap_eq_ofCoeff, map_zero]
  rw [hz0, sub_zero]
  simp only [mul_add, mul_sub, ← mul_assoc, hLam_c, hcc]
  abel

omit [Algebra ℚ A] in
/-- Amplitude of the connected Feynman diagram in Figure 2 (line 1558):
$\frac{i}{h} b_{r\theta} b_{\theta\theta}
  \langle \tilde{r} \theta \rangle_{B, P}
  \langle \lambda \theta \rangle_{B, P}
  \langle c \bar{c} \rangle_{B, P}$. -/
noncomputable def polarConnectedDiagram (B : Matrix (Fin 3) (Fin 3) A)
    (P : Matrix (Fin 1) (Fin 1) A) (b_rθ b_θθ : A) : LaurentPowerSeries A :=
  (iOverH : LaurentPowerSeries A) * ofCoeff (b_rθ * b_θθ) *
    wickExpectation B P (polarVarR * polarVarTheta) *
    wickExpectation B P (polarVarLambda * polarVarTheta) *
    wickExpectation B P (polarVarC * polarVarCBar)

omit [Algebra ℚ A] in
/-- Explicit evaluation of the Figure 2 connected diagram (line 1558):
$\frac{i}{h} b_{r\theta} b_{\theta\theta} \langle \tilde{r} \theta \rangle \langle \lambda \theta
\rangle \langle c \bar{c} \rangle =
  ih \, \frac{b_r b_{r\theta} b_{\theta\theta}}{a_2 b_\theta^3}$. -/
theorem polarConnectedDiagram_eval (ua₂ ub_θ : Aˣ) (b_r b_rθ b_θθ : A) :
    polarConnectedDiagram (polarB (ua₂ : A) b_r (ub_θ : A)) (polarP (ub_θ : A)) b_rθ b_θθ =
      (ihSeries : LaurentPowerSeries A) *
        ofCoeff (b_r * b_rθ * b_θθ * ↑ua₂⁻¹ * (↑ub_θ⁻¹) ^ 3) := by
  unfold polarConnectedDiagram
  have hLamθ : (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarTheta =
      polarVarTheta * polarVarLambda :=
    (commute_of_mem_paritySubmodule_zero
      (by rw [polarVarLambda_def]; exact varX_mem_paritySubmodule_zero 2) polarVarTheta).eq
  rw [hLamθ, polar_propagator_r_theta, polar_propagator_theta_lambda, polar_propagator_ghost]
  have hcancel : (iOverH : LaurentPowerSeries A) * (-(ihSeries : LaurentPowerSeries A)) = 1 := by
    rw [← neg_invIH, neg_mul, mul_neg, neg_neg, invIH_mul_ihSeries]
  calc (iOverH : LaurentPowerSeries A) * ofCoeff (b_rθ * b_θθ) *
        (-ihSeries * ofCoeff (b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹)) *
        (ihSeries * ofCoeff ↑ub_θ⁻¹) * ofCoeff ↑ub_θ⁻¹
      = ((iOverH : LaurentPowerSeries A) * (-ihSeries)) * ihSeries *
          (ofCoeff (b_rθ * b_θθ) * ofCoeff (b_r * ↑ua₂⁻¹ * ↑ub_θ⁻¹) *
            ofCoeff ↑ub_θ⁻¹ * ofCoeff ↑ub_θ⁻¹) := by ring
    _ = (ihSeries : LaurentPowerSeries A) *
          ofCoeff (b_r * b_rθ * b_θθ * ↑ua₂⁻¹ * (↑ub_θ⁻¹) ^ 3) := by
        rw [hcancel, one_mul]
        congr 1
        simp only [← algebraMap_eq_ofCoeff, ← map_mul]
        congr 1
        ring

omit [Algebra ℚ A] in
/-- **Section 6 explicit 2-vertex Wick expectation** (lines 1517--1520):
$\langle \frac{i}{h} b_{r\theta} \lambda \tilde{r} \theta \cdot b_{\theta\theta} c \bar{c} \theta
\cdot s_0 \rangle_{B, P}$ splits into three bosonic Wick pairings of $(\lambda, \tilde{r}, \theta,
\theta)$, one vanishing ($\langle \lambda \tilde{r} \rangle = 0$) and two equal to
`polarConnectedDiagram`. -/
theorem polar_two_vertex_expectation (ua₂ ub_θ : Aˣ) (b_r b_rθ b_θθ s₀ : A) :
    let B := polarB (ua₂ : A) b_r (ub_θ : A)
    let P := polarP (ub_θ : A)
    wickExpectation B P
      ((iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta) *
        (ofCoeff b_θθ * polarVarC * polarVarCBar * polarVarTheta) * ofCoeff s₀) =
      ofCoeff s₀ *
        (0 + polarConnectedDiagram B P b_rθ b_θθ + polarConnectedDiagram B P b_rθ b_θθ) := by
  intro B P
  have hB : B.IsSymm := isSymm_polarB (ua₂ : A) b_r (ub_θ : A)
  have hcomm_cc : Commute (polarVarC * polarVarCBar : FormalBRSTSeries A 2 1) polarVarTheta := by
    have hcc0 : (polarVarC * polarVarCBar : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
      rw [polarVarC_def, polarVarCBar_def]
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [← h11]
      exact mul_mem_paritySubmodule (varC_mem_paritySubmodule_one 0)
        (varCBar_mem_paritySubmodule_one 0)
    exact commute_of_mem_paritySubmodule_zero hcc0 polarVarTheta
  have hcomm_scalar : ∀ (c : A) (X : FormalBRSTSeries A 2 1), X * ofCoeff c = ofCoeff c * X :=
    fun c X ↦ (commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero c) X).symm.eq
  let bos4 : FormalBRSTSeries A 2 1 :=
    polarVarLambda * (polarVarR * (polarVarTheta * (polarVarTheta * 1)))
  have hr_bos : IsPureBosonic (polarVarR : FormalBRSTSeries A 2 1) := by
    rw [polarVarR_def]; exact isPureBosonic_varX 0
  have hθ_bos : IsPureBosonic (polarVarTheta : FormalBRSTSeries A 2 1) := by
    rw [polarVarTheta_def]; exact isPureBosonic_varX 1
  have hLam_bos : IsPureBosonic (polarVarLambda : FormalBRSTSeries A 2 1) := by
    rw [polarVarLambda_def]; exact isPureBosonic_varX 2
  have hbos4_bos : IsPureBosonic bos4 := by
    dsimp only [bos4]
    rw [mul_one]
    exact isPureBosonic_mul hLam_bos (isPureBosonic_mul hr_bos (isPureBosonic_mul hθ_bos hθ_bos))
  have hi_bos : IsPureBosonic (iOverH : FormalBRSTSeries A 2 1) := by
    rw [iOverH_def, iSeries_def]
    exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
  have hrearr :
      (iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta) *
        (ofCoeff b_θθ * polarVarC * polarVarCBar * polarVarTheta) * ofCoeff s₀ =
      (s₀ * b_rθ * b_θθ) • ((iOverH * bos4) * ofGhost (ghostC 0 * ghostCBar 0)) := by
    have hgh : (polarVarC : FormalBRSTSeries A 2 1) * polarVarCBar =
        ofGhost (ghostC 0 * ghostCBar 0) := by
      rw [polarVarC_def, polarVarCBar_def, varC_def, varCBar_def, ofGhost_mul]
    calc (iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta) *
          (ofCoeff b_θθ * polarVarC * polarVarCBar * polarVarTheta) * ofCoeff s₀
        = ofCoeff s₀ * ((iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta) *
            (ofCoeff b_θθ * ((polarVarC * polarVarCBar) * polarVarTheta))) := by
            rw [hcomm_scalar s₀]
            simp only [mul_assoc]
      _ = ofCoeff s₀ * ((iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR * polarVarTheta) *
            ofCoeff b_θθ * (polarVarTheta * (polarVarC * polarVarCBar))) := by
            rw [hcomm_cc.eq]
            simp only [mul_assoc]
      _ = ofCoeff s₀ * (ofCoeff b_θθ * (ofCoeff b_rθ * (iOverH *
            (polarVarLambda * (polarVarR * (polarVarTheta * polarVarTheta))) *
            (polarVarC * polarVarCBar)))) := by
            rw [hcomm_scalar b_θθ (iOverH * ofCoeff b_rθ * polarVarLambda * polarVarR *
              polarVarTheta), hcomm_scalar b_rθ iOverH]
            simp only [mul_assoc]
      _ = (s₀ * b_rθ * b_θθ) • ((iOverH * bos4) * ofGhost (ghostC 0 * ghostCBar 0)) := by
            have hsc_eq :
                (ofCoeff s₀ : FormalBRSTSeries A 2 1) * (ofCoeff b_θθ * ofCoeff b_rθ) =
                  ofCoeff (s₀ * b_rθ * b_θθ) := by
              simp only [← algebraMap_eq_ofCoeff, ← map_mul]
              congr 1; ring
            rw [Algebra.smul_def, algebraMap_eq_ofCoeff, ← hsc_eq, ← hgh]
            dsimp only [bos4]
            rw [mul_one]
            simp only [mul_assoc]
  rw [hrearr, LinearMap.map_smul,
    wickExpectation_mul_ofGhost B P (isPureBosonic_mul hi_bos hbos4_bos),
    ← ofGhost_mul, ← varC_def, ← varCBar_def, ← polarVarC_def, ← polarVarCBar_def,
    wickExpectation_iOverH_mul B P bos4]
  let s4 : Fin 4 → Fin 3
    | 0 => 2
    | 1 => 0
    | 2 => 1
    | 3 => 1
  have hbos4_eq :
      bos4 = (List.ofFn fun i : Fin 4 ↦ (varX (s4 i) : FormalBRSTSeries A 2 1)).prod := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    dsimp only [bos4, s4]
    rw [List.prod_cons, List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil,
      polarVarLambda_def, polarVarR_def, polarVarTheta_def]
    rfl
  have hEv4 : Even (2 + 2) := by decide
  rw [hbos4_eq, wickExpectation_prod_varX_even hB P hEv4 s4, Fin.sum_univ_three]
  have hp0 : (B⁻¹) (s4 0) (s4 (Fin.succ 0)) = 0 := by
    dsimp only [B, s4]; rw [inv_polarB]; rfl
  have hw1 : (List.ofFn fun x : Fin 2 ↦ (varX (s4 (omitZeroAndSucc 1 x)) :
      FormalBRSTSeries A 2 1)).prod = polarVarR * polarVarTheta := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, omitZeroAndSucc_apply,
      omitZeroAndSucc_apply]
    dsimp [s4, Fin.succAbove]
    rw [mul_one, polarVarR_def, polarVarTheta_def]
  have hw2 : (List.ofFn fun x : Fin 2 ↦ (varX (s4 (omitZeroAndSucc 2 x)) :
      FormalBRSTSeries A 2 1)).prod = polarVarR * polarVarTheta := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, omitZeroAndSucc_apply,
      omitZeroAndSucc_apply]
    dsimp [s4, Fin.succAbove]
    rw [mul_one, polarVarR_def, polarVarTheta_def]
  have hLamθ_exp : (ihSeries : LaurentPowerSeries A) * ofCoeff ((B⁻¹) 2 1) =
      wickExpectation B P (polarVarLambda * polarVarTheta) := by
    rw [polarVarLambda_def, polarVarTheta_def, wickExpectation_varX_mul_varX hB]
  rw [hp0, ← algebraMap_eq_ofCoeff (a := (0 : A)), map_zero, zero_mul, hw1, hw2]
  change (s₀ * b_rθ * b_θθ) •
      ((iOverH : LaurentPowerSeries A) *
        (ihSeries *
          (0 + ofCoeff ((B⁻¹) 2 1) * wickExpectation B P (polarVarR * polarVarTheta) +
            ofCoeff ((B⁻¹) 2 1) * wickExpectation B P (polarVarR * polarVarTheta))) *
        wickExpectation B P (polarVarC * polarVarCBar)) = _
  have hsc_split : (ofCoeff (s₀ * b_rθ * b_θθ) : LaurentPowerSeries A) =
      ofCoeff s₀ * ofCoeff (b_rθ * b_θθ) := by
    rw [mul_assoc, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff,
      map_mul]
  rw [Algebra.smul_def, algebraMap_eq_ofCoeff, hsc_split]
  unfold polarConnectedDiagram
  rw [← hLamθ_exp]
  ring

omit [Algebra ℚ A] in
/-- **Section 6 derivative of the example Feynman diagram** (lines 1564--1567, Figure 3):
When $\partial_t B = 0$ and $\partial_t P = 0$, $\partial_t$ of `polarConnectedDiagram` splits into
the $(\partial_t b_{r\theta}) b_{\theta\theta}$ diagram plus the
$b_{r\theta} (\partial_t b_{\theta\theta})$ diagram. -/
theorem seriesDeriv_polarConnectedDiagram_const_BP (dt : Derivation ℂ A A)
    {B : Matrix (Fin 3) (Fin 3) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    (hdB : ∀ i j, dt (B i j) = 0) (hdP : ∀ a b, dt (P a b) = 0)
    (b_rθ b_θθ : A) :
    seriesDeriv dt (polarConnectedDiagram B P b_rθ b_θθ) =
      (iOverH : LaurentPowerSeries A) * ofCoeff (dt b_rθ * b_θθ) *
          wickExpectation B P (polarVarR * polarVarTheta) *
          wickExpectation B P (polarVarLambda * polarVarTheta) *
          wickExpectation B P (polarVarC * polarVarCBar) +
        (iOverH : LaurentPowerSeries A) * ofCoeff (b_rθ * dt b_θθ) *
          wickExpectation B P (polarVarR * polarVarTheta) *
          wickExpectation B P (polarVarLambda * polarVarTheta) *
          wickExpectation B P (polarVarC * polarVarCBar) := by
  have hd_prop : ∀ θ : FormalBRSTSeries A 2 1,
      seriesDeriv dt θ = 0 → seriesDeriv dt (wickExpectation B P θ) = 0 := fun θ hθ ↦ by
    rw [seriesDeriv_wickExpectation dt hB hBdet hPdet θ, hθ]
    have hz : (ofCoeff 0 : FormalBRSTSeries A 2 1) = 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    have hz_laur : (ofCoeff 0 : LaurentPowerSeries A) = 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    simp only [hdB, hdP, hz, hz_laur, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero,
      add_zero, map_zero]
  have hdrθ : seriesDeriv dt (wickExpectation B P (polarVarR * polarVarTheta)) = 0 :=
    hd_prop _ (by simp [polarVarR_def, polarVarTheta_def, seriesDeriv_mul])
  have hdLamθ : seriesDeriv dt (wickExpectation B P (polarVarLambda * polarVarTheta)) = 0 :=
    hd_prop _ (by simp [polarVarLambda_def, polarVarTheta_def, seriesDeriv_mul])
  have hdcc : seriesDeriv dt (wickExpectation B P (polarVarC * polarVarCBar)) = 0 :=
    hd_prop _ (by simp [polarVarC_def, polarVarCBar_def, seriesDeriv_mul])
  have hdi : seriesDeriv dt (iOverH : LaurentPowerSeries A) = 0 := by
    rw [iOverH_def, iSeries_def, seriesDeriv_mul, seriesDeriv_ofCoeff, deriv_iCoeff_eq_zero,
      seriesDeriv_varHInv, mul_zero, add_zero, ← algebraMap_eq_ofCoeff, map_zero, zero_mul]
  unfold polarConnectedDiagram
  simp only [seriesDeriv_mul, hdi, hdrθ, hdLamθ, hdcc, seriesDeriv_ofCoeff,
    zero_mul, mul_zero, zero_add, add_zero]
  have hd_prod : (ofCoeff (dt (b_rθ * b_θθ)) : LaurentPowerSeries A) =
      ofCoeff (dt b_rθ * b_θθ) + ofCoeff (b_rθ * dt b_θθ) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← algebraMap_eq_ofCoeff,
      ← algebraMap_eq_ofCoeff, ← algebraMap_eq_ofCoeff, ← map_add]
    congr 1; ring
  rw [hd_prod]
  ring

/-- **Section 6 constant-$(B, P)$ variational formula** (lines 1637--1639):
When $\partial_t B = 0$, $\partial_t P = 0$, and $\partial_t g = 0$,
$\partial_t \langle \exp(\frac{i}{h} S_{\mathrm{int}}) g \rangle_{B, P} =
  \langle \exp(\frac{i}{h} S_{\mathrm{int}}) (\partial_t \frac{i}{h} S_{\mathrm{int}}) g
  \rangle_{B, P}$. -/
theorem polar_deriv_exp_when_BP_const (dt : Derivation ℂ A A)
    {B : Matrix (Fin 3) (Fin 3) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    (hdB : ∀ i j, dt (B i j) = 0) (hdP : ∀ a b, dt (P a b) = 0)
    {Sint g : FormalBRSTSeries A 2 1} (hSint : Sint ∈ filtrationSubmodule 1)
    (hSint_even : Sint ∈ paritySubmodule 0) (hdg : seriesDeriv dt g = 0) :
    seriesDeriv dt (wickExpectation B P (expSeries Sint * g)) =
      wickExpectation B P (expSeries Sint * seriesDeriv dt Sint * g) := by
  rw [seriesDeriv_wickExpectation dt hB hBdet hPdet (expSeries Sint * g)]
  have hz : (ofCoeff 0 : FormalBRSTSeries A 2 1) = 0 := by
    rw [← algebraMap_eq_ofCoeff, map_zero]
  have hz_laur : (ofCoeff 0 : LaurentPowerSeries A) = 0 := by
    rw [← algebraMap_eq_ofCoeff, map_zero]
  simp only [hdB, hdP, hz, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero, add_zero, hz_laur,
    seriesDeriv_mul,
    seriesDeriv_expSeries dt hSint (commute_of_mem_paritySubmodule_zero hSint_even _), hdg]

/-- **Section 6 diagrammatic $Q_D$ identity** (line 1647):
$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(-\frac{i}{h} c \bar{c} \lambda (\partial_\theta \phi) (\partial_t \phi)
    + \frac{i}{h} \lambda (\partial_t \phi)\right) g \right\rangle_{B, P} = 0$. -/
theorem polar_diagram_QD_identity (dt : Derivation ℂ A A)
    (B : Matrix (Fin 3) (Fin 3) A) {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    {f φ₀ g : FormalBRSTSeries A 2 1}
    (hf : IsPureBosonic f) (hφ₀ : IsPureBosonic φ₀) (hg : IsPureBosonic g) {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
        (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P ∈ filtrationSubmodule 1) :
    let Sint := iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
      (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P
    wickExpectation B P
      (expSeries Sint *
        (-(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀) +
          iOverH * polarVarLambda * seriesDeriv dt φ₀) * g) = 0 := by
  intro Sint
  have hf_ev := isPureBosonic_mem_paritySubmodule_zero hf
  have hφ_ev : ∀ a : Fin 1, (fun _ ↦ φ₀) a ∈ paritySubmodule 0 := fun _ ↦
    isPureBosonic_mem_paritySubmodule_zero hφ₀
  have hL_bos : IsPureBosonic (partialX 1 φ₀) := by
    rw [isPureBosonic_iff]; intro idx; rw [partialX_coeff]
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ (idx.1, idx.2 + Finsupp.single 1 1)
    exact ⟨((idx.2 1 + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
  have hL_ev : ∀ a b : Fin 1,
      faddeevPopovOp polarVectorField (fun _ ↦ φ₀) a b ∈ paritySubmodule 0 := fun a b ↦ by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, faddeevPopovOp_polarVectorField]
    exact isPureBosonic_mem_paritySubmodule_zero hL_bos
  have hdφ_bos : IsPureBosonic (seriesDeriv dt φ₀) := by
    rw [isPureBosonic_iff]; intro idx
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ idx
    exact ⟨dt c, by rw [seriesDeriv_coeff, ← hc, ghostDeriv_algebraMap]⟩
  have hlem := wickExpectation_exp_brstQD_lemma B hPdet isPureBosonic_brstQDMultiplier
    hf_ev hφ_ev hL_ev hSint hg (polarVarCBar * seriesDeriv dt φ₀)
  have hM_ev : ∀ b : Fin 1,
      (brstQDMultiplier b : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := fun b ↦
    isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_brstQDMultiplier b)
  have hQD_S :
      brstQD brstQDMultiplier
        (iOverHFaddeevPopovAction f (fun _ ↦ φ₀)
          (faddeevPopovOp polarVectorField (fun _ ↦ φ₀))) =
      -(iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) := by
    rw [iOverHFaddeevPopovAction_def, map_add]
    have hi_bos : IsPureBosonic (iOverH : FormalBRSTSeries A 2 1) := by
      rw [iOverH_def, iSeries_def]
      exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
    have hbos1 : IsPureBosonic (iOverH * (f + ∑ a : Fin 1, varLambda a * φ₀)) := by
      have hs : (∑ a : Fin 1, varLambda a * φ₀) = varX 2 * φ₀ := by simp [varLambda_def]
      rw [hs]
      exact isPureBosonic_mul hi_bos
        (isPureBosonic_add hf (isPureBosonic_mul (isPureBosonic_varX 2) hφ₀))
    rw [brstQD_of_isPureBosonic _ hbos1, zero_add]
    have h1 : (∑ a : Fin 1, ∑ b : Fin 1,
        varC a * varCBar b * faddeevPopovOp polarVectorField (fun _ ↦ φ₀) a b) =
        varC 0 * varCBar 0 * partialX 1 φ₀ := by
      simp [faddeevPopovOp_polarVectorField]
    rw [h1, brstQD_mul hM_ev, brstQD_of_isPureBosonic _ hL_bos, mul_zero, add_zero,
      brstQD_mul hM_ev, brstQD_varC, zero_mul, zero_add,
      seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one 0),
      brstQD_varCBar, brstQDMultiplier_def, ← polarVarLambda_eq_varLambda, ← polarVarC_def,
      neg_mul, neg_mul]
    congr 1
    have hm0 : (iOverH * polarVarLambda : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
      rw [polarVarLambda_eq_varLambda, ← brstQDMultiplier_def]
      exact hM_ev 0
    rw [(commute_of_mem_paritySubmodule_zero hm0 polarVarC).symm.eq]
  have hQD_θ :
      brstQD brstQDMultiplier (polarVarCBar * seriesDeriv dt φ₀) =
        iOverH * polarVarLambda * seriesDeriv dt φ₀ := by
    rw [polarVarCBar_def, brstQD_mul hM_ev, brstQD_of_isPureBosonic _ hdφ_bos, mul_zero, add_zero,
      brstQD_varCBar, brstQDMultiplier_def, ← polarVarLambda_eq_varLambda]
  rw [hQD_S, hQD_θ] at hlem
  have hord :
      -(iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) * (polarVarCBar * seriesDeriv dt φ₀) =
        -(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
          seriesDeriv dt φ₀) := by
    rw [neg_mul]
    congr 1
    have hLam0 : (polarVarLambda : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
      rw [polarVarLambda_def]; exact varX_mem_paritySubmodule_zero 2
    have hc1 := (commute_of_mem_paritySubmodule_zero hLam0 polarVarC).eq
    have hc2 := (commute_of_mem_paritySubmodule_zero hLam0 polarVarCBar).eq
    have hc3 := (commute_of_mem_paritySubmodule_zero
      (isPureBosonic_mem_paritySubmodule_zero hL_bos) polarVarCBar).eq
    calc (iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) * (polarVarCBar * seriesDeriv dt φ₀)
        = iOverH * (polarVarLambda * polarVarC) * (partialX 1 φ₀ * polarVarCBar) *
            seriesDeriv dt φ₀ := by simp only [mul_assoc]
      _ = iOverH * polarVarC * (polarVarLambda * polarVarCBar) * partialX 1 φ₀ *
            seriesDeriv dt φ₀ := by rw [hc1, hc3]; simp only [mul_assoc]
      _ = iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ := by rw [hc2]; simp only [mul_assoc]
  rw [hord] at hlem
  exact hlem

/-- **Section 6 $Q_D$ loop-deletion diagram split** (lines 1673--1675). -/
theorem polar_diagram_QD_split (dt : Derivation ℂ A A)
    (B : Matrix (Fin 3) (Fin 3) A) {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    {f φ₀ g : FormalBRSTSeries A 2 1}
    (hf : IsPureBosonic f) (hφ₀ : IsPureBosonic φ₀) (hg : IsPureBosonic g) {A₀ : A} (b_θ : A)
    (hSint : iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
        (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P ∈ filtrationSubmodule 1) :
    let Sint := iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
      (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P
    wickExpectation B P
      (expSeries Sint *
        (iOverH * polarVarC * polarVarCBar * polarVarLambda * ofCoeff b_θ *
          seriesDeriv dt φ₀) * g) =
    wickExpectation B P (expSeries Sint * (iOverH * polarVarLambda * seriesDeriv dt φ₀) * g) -
      wickExpectation B P
        (expSeries Sint *
          (iOverH * polarVarC * polarVarCBar * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
            seriesDeriv dt φ₀) * g) := by
  intro Sint
  have hid := polar_diagram_QD_identity dt B hPdet hf hφ₀ hg hSint
  change wickExpectation B P
      (expSeries Sint *
        (-(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀) +
          iOverH * polarVarLambda * seriesDeriv dt φ₀) * g) = 0 at hid
  have harg :
      expSeries Sint *
          (iOverH * polarVarC * polarVarCBar * polarVarLambda * ofCoeff b_θ *
            seriesDeriv dt φ₀) * g -
        (expSeries Sint * (iOverH * polarVarLambda * seriesDeriv dt φ₀) * g -
          expSeries Sint *
            (iOverH * polarVarC * polarVarCBar * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
              seriesDeriv dt φ₀) * g) =
      -(expSeries Sint *
        (-(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀) +
          iOverH * polarVarLambda * seriesDeriv dt φ₀) * g) := by
    have hdecomp : partialX 1 φ₀ = ofCoeff b_θ + (partialX 1 φ₀ - ofCoeff b_θ) := by abel
    conv_rhs => rw [hdecomp]
    simp only [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, neg_add_rev]
    abel
  rw [← sub_eq_zero, ← map_sub, ← map_sub, harg, map_neg, hid, neg_zero]

/-- **Section 6 diagrammatic $Q_C$ identity** (line 1682):
$\left\langle \exp\left(\frac{i}{h} S_{\mathrm{int}}\right)
  \left(\frac{i}{h} c \bar{c} \lambda (\partial_\theta \phi) (\partial_t \phi)
    + c \bar{c} \partial_t(\partial_\theta \phi)\right) g \right\rangle_{B, P} = 0$. -/
theorem polar_diagram_QC_identity (dt : Derivation ℂ A A)
    {B : Matrix (Fin 3) (Fin 3) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    {f φ₀ g : FormalBRSTSeries A 2 1}
    (hf : IsInvariantSeries polarVectorField f) (hφ₀ : IsPureBosonic φ₀)
    (hg : IsInvariantDensity polarVectorField g) {A₀ : A}
    (hSint : iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
        (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P ∈ filtrationSubmodule 1) :
    let Sint := iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
      (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P
    wickExpectation B P
      (expSeries Sint *
        (iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ +
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g) = 0 := by
  intro Sint
  have hf_bos : IsPureBosonic f :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantSeries_iff.mp hf).1).1
  have hf_ev := isPureBosonic_mem_paritySubmodule_zero hf_bos
  have hφ_ev : ∀ a : Fin 1, (fun _ ↦ φ₀) a ∈ paritySubmodule 0 := fun _ ↦
    isPureBosonic_mem_paritySubmodule_zero hφ₀
  have hL_bos : IsPureBosonic (partialX 1 φ₀) := by
    rw [isPureBosonic_iff]; intro idx; rw [partialX_coeff]
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ (idx.1, idx.2 + Finsupp.single 1 1)
    exact ⟨((idx.2 1 + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
  have hL_ev : ∀ a b : Fin 1,
      faddeevPopovOp polarVectorField (fun _ ↦ φ₀) a b ∈ paritySubmodule 0 := fun a b ↦ by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, faddeevPopovOp_polarVectorField]
    exact isPureBosonic_mem_paritySubmodule_zero hL_bos
  have hdφ_bos : IsPureBosonic (seriesDeriv dt φ₀) := by
    rw [isPureBosonic_iff]; intro idx
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ idx
    exact ⟨dt c, by rw [seriesDeriv_coeff, ← hc, ghostDeriv_algebraMap]⟩
  have hD_ev : ∀ a j, (polarVectorField a j : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 :=
    fun a j ↦ isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_polarVectorField a j)
  have hlem := wickExpectation_exp_brstQC_lemma hB hBdet hPdet
    isUnimodularLieStructure_polarLieStruct isPureBosonic_polarVectorField hf_ev hφ_ev hL_ev hSint
    hg (polarVarCBar * seriesDeriv dt φ₀)
  have hsum0 := brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero
    isUnimodularLieStructure_polarLieStruct isPureBosonic_polarVectorField polarVectorField_lambda
    isFormalLieAction_polarVectorField hf (fun _ ↦ hφ₀)
  have hQC_S :
      brstQC polarLieStruct polarVectorField
        (iOverHFaddeevPopovAction f (fun _ ↦ φ₀)
          (faddeevPopovOp polarVectorField (fun _ ↦ φ₀))) =
      iOverH * polarVarLambda * polarVarC * partialX 1 φ₀ := by
    have hM_ev : ∀ b : Fin 1,
        (brstQDMultiplier b : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := fun b ↦
      isPureBosonic_mem_paritySubmodule_zero (isPureBosonic_brstQDMultiplier b)
    have hQD_S :
        brstQD brstQDMultiplier
          (iOverHFaddeevPopovAction f (fun _ ↦ φ₀)
            (faddeevPopovOp polarVectorField (fun _ ↦ φ₀))) =
        -(iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) := by
      rw [iOverHFaddeevPopovAction_def, map_add]
      have hi_bos : IsPureBosonic (iOverH : FormalBRSTSeries A 2 1) := by
        rw [iOverH_def, iSeries_def]
        exact isPureBosonic_mul (isPureBosonic_ofCoeff _) isPureBosonic_varHInv
      have hbos1 : IsPureBosonic (iOverH * (f + ∑ a : Fin 1, varLambda a * φ₀)) := by
        have hs : (∑ a : Fin 1, varLambda a * φ₀) = varX 2 * φ₀ := by simp [varLambda_def]
        rw [hs]
        exact isPureBosonic_mul hi_bos
          (isPureBosonic_add hf_bos (isPureBosonic_mul (isPureBosonic_varX 2) hφ₀))
      rw [brstQD_of_isPureBosonic _ hbos1, zero_add]
      have h1 : (∑ a : Fin 1, ∑ b : Fin 1,
          varC a * varCBar b * faddeevPopovOp polarVectorField (fun _ ↦ φ₀) a b) =
          varC 0 * varCBar 0 * partialX 1 φ₀ := by
        simp [faddeevPopovOp_polarVectorField]
      rw [h1, brstQD_mul hM_ev, brstQD_of_isPureBosonic _ hL_bos, mul_zero, add_zero,
        brstQD_mul hM_ev, brstQD_varC, zero_mul, zero_add,
        seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varC_mem_paritySubmodule_one 0),
        brstQD_varCBar, brstQDMultiplier_def, ← polarVarLambda_eq_varLambda, ← polarVarC_def,
        neg_mul, neg_mul]
      congr 1
      have hm0 : (iOverH * polarVarLambda : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
        rw [polarVarLambda_eq_varLambda, ← brstQDMultiplier_def]
        exact hM_ev 0
      rw [(commute_of_mem_paritySubmodule_zero hm0 polarVarC).symm.eq]
    rw [hQD_S, add_neg_eq_zero] at hsum0
    exact hsum0
  have hQC_θ :
      brstQC polarLieStruct polarVectorField (polarVarCBar * seriesDeriv dt φ₀) =
        polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀) := by
    rw [polarVarCBar_def, brstQC_mul polarLieStruct hD_ev, brstQC_varCBar, zero_mul, zero_add,
      seriesInvolute_eq_neg_of_mem_paritySubmodule_one (varCBar_mem_paritySubmodule_one 0),
      brstQC_of_isPureBosonic _ _ hdφ_bos, Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [polarVectorField, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero,
      zero_mul, zero_add, add_zero, mul_one, ← polarVarC_def, ← polarVarCBar_def,
      ← seriesDeriv_partialX_comm dt 1 φ₀]
    have hanti :
        (polarVarCBar : FormalBRSTSeries A 2 1) * polarVarC = -(polarVarC * polarVarCBar) := by
      rw [polarVarC_def, polarVarCBar_def]
      exact anticommute_of_mem_paritySubmodule_one
        (varCBar_mem_paritySubmodule_one 0) (varC_mem_paritySubmodule_one 0)
    rw [neg_mul, ← mul_assoc polarVarCBar, hanti, neg_mul, neg_neg]
  rw [hQC_S, hQC_θ] at hlem
  have hord :
      (iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) * (polarVarCBar * seriesDeriv dt φ₀) =
        iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
          seriesDeriv dt φ₀ := by
    have hLam0 : (polarVarLambda : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
      rw [polarVarLambda_def]; exact varX_mem_paritySubmodule_zero 2
    have hc1 := (commute_of_mem_paritySubmodule_zero hLam0 polarVarC).eq
    have hc2 := (commute_of_mem_paritySubmodule_zero hLam0 polarVarCBar).eq
    have hc3 := (commute_of_mem_paritySubmodule_zero
      (isPureBosonic_mem_paritySubmodule_zero hL_bos) polarVarCBar).eq
    calc (iOverH * polarVarLambda * polarVarC * partialX 1 φ₀) * (polarVarCBar * seriesDeriv dt φ₀)
        = iOverH * (polarVarLambda * polarVarC) * (partialX 1 φ₀ * polarVarCBar) *
            seriesDeriv dt φ₀ := by simp only [mul_assoc]
      _ = iOverH * polarVarC * (polarVarLambda * polarVarCBar) * partialX 1 φ₀ *
            seriesDeriv dt φ₀ := by rw [hc1, hc3]; simp only [mul_assoc]
      _ = iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ := by rw [hc2]; simp only [mul_assoc]
  rw [hord] at hlem
  exact hlem

/-- **Section 6 $Q_C$ $\lambda$--$\theta$ contraction diagram split**
(lines 1752--1753, Figure 4). -/
theorem polar_diagram_QC_split (dt : Derivation ℂ A A)
    {B : Matrix (Fin 3) (Fin 3) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    {f φ₀ g : FormalBRSTSeries A 2 1}
    (hf : IsInvariantSeries polarVectorField f) (hφ₀ : IsPureBosonic φ₀)
    (hg : IsInvariantDensity polarVectorField g) {A₀ : A} (b_θ : A)
    (hSint : iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
        (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P ∈ filtrationSubmodule 1) :
    let Sint := iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
      (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P
    wickExpectation B P
      (expSeries Sint *
        (-(iOverH * polarVarC * polarVarLambda * ofCoeff b_θ *
          (polarVarCBar * seriesDeriv dt φ₀))) * g) =
    wickExpectation B P
      (expSeries Sint * (polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g) +
      wickExpectation B P
        (expSeries Sint *
          (iOverH * polarVarC * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
            (polarVarCBar * seriesDeriv dt φ₀)) * g) := by
  intro Sint
  have hid := polar_diagram_QC_identity dt hB hBdet hPdet hf hφ₀ hg hSint
  change wickExpectation B P
      (expSeries Sint *
        (iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ +
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g) = 0 at hid
  have hL_bos : IsPureBosonic (partialX 1 φ₀) := by
    rw [isPureBosonic_iff]; intro idx; rw [partialX_coeff]
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ (idx.1, idx.2 + Finsupp.single 1 1)
    exact ⟨((idx.2 1 + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
  have hLam0 : (polarVarLambda : FormalBRSTSeries A 2 1) ∈ paritySubmodule 0 := by
    rw [polarVarLambda_def]; exact varX_mem_paritySubmodule_zero 2
  have hc_Lam : (polarVarLambda : FormalBRSTSeries A 2 1) * polarVarCBar =
      polarVarCBar * polarVarLambda :=
    (commute_of_mem_paritySubmodule_zero hLam0 polarVarCBar).eq
  have hc_b : (ofCoeff b_θ : FormalBRSTSeries A 2 1) * polarVarCBar =
      polarVarCBar * ofCoeff b_θ :=
    (commute_of_mem_paritySubmodule_zero (ofCoeff_mem_paritySubmodule_zero b_θ) polarVarCBar).eq
  have hc_d : (partialX 1 φ₀ - ofCoeff b_θ) * polarVarCBar =
      polarVarCBar * (partialX 1 φ₀ - ofCoeff b_θ) :=
    (commute_of_mem_paritySubmodule_zero
      ((paritySubmodule 0).sub_mem (isPureBosonic_mem_paritySubmodule_zero hL_bos)
        (ofCoeff_mem_paritySubmodule_zero b_θ))
      polarVarCBar).eq
  have ht1 :
      iOverH * polarVarC * polarVarLambda * ofCoeff b_θ * (polarVarCBar * seriesDeriv dt φ₀) =
        iOverH * polarVarC * polarVarCBar * polarVarLambda * ofCoeff b_θ * seriesDeriv dt φ₀ := by
    calc iOverH * polarVarC * polarVarLambda * ofCoeff b_θ * (polarVarCBar * seriesDeriv dt φ₀)
        = iOverH * polarVarC * polarVarLambda * (ofCoeff b_θ * polarVarCBar) *
            seriesDeriv dt φ₀ := by simp only [mul_assoc]
      _ = iOverH * polarVarC * (polarVarLambda * polarVarCBar) * ofCoeff b_θ *
            seriesDeriv dt φ₀ := by rw [hc_b]; simp only [mul_assoc]
      _ = iOverH * polarVarC * polarVarCBar * polarVarLambda * ofCoeff b_θ *
            seriesDeriv dt φ₀ := by rw [hc_Lam]; simp only [mul_assoc]
  have ht2 :
      iOverH * polarVarC * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
          (polarVarCBar * seriesDeriv dt φ₀) =
        iOverH * polarVarC * polarVarCBar * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
          seriesDeriv dt φ₀ := by
    calc iOverH * polarVarC * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
            (polarVarCBar * seriesDeriv dt φ₀)
        = iOverH * polarVarC * polarVarLambda * ((partialX 1 φ₀ - ofCoeff b_θ) * polarVarCBar) *
            seriesDeriv dt φ₀ := by simp only [mul_assoc]
      _ = iOverH * polarVarC * (polarVarLambda * polarVarCBar) * (partialX 1 φ₀ - ofCoeff b_θ) *
            seriesDeriv dt φ₀ := by rw [hc_d]; simp only [mul_assoc]
      _ = iOverH * polarVarC * polarVarCBar * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
            seriesDeriv dt φ₀ := by rw [hc_Lam]; simp only [mul_assoc]
  have harg :
      expSeries Sint *
          (-(iOverH * polarVarC * polarVarLambda * ofCoeff b_θ *
            (polarVarCBar * seriesDeriv dt φ₀))) * g -
        (expSeries Sint * (polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g +
          expSeries Sint *
            (iOverH * polarVarC * polarVarLambda * (partialX 1 φ₀ - ofCoeff b_θ) *
              (polarVarCBar * seriesDeriv dt φ₀)) * g) =
      -(expSeries Sint *
        (iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ +
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g) := by
    rw [ht1, ht2]
    have hdecomp : partialX 1 φ₀ = ofCoeff b_θ + (partialX 1 φ₀ - ofCoeff b_θ) := by abel
    conv_rhs => rw [hdecomp]
    simp only [mul_add, add_mul, mul_neg, neg_mul, sub_eq_add_neg, neg_add_rev, neg_neg]
    abel_nf
  rw [← sub_eq_zero, ← map_add, ← map_sub, harg, map_neg, hid, neg_zero]

/-- **Section 6 diagrammatic cancellation theorem** (lines 1760--1762):
Summing the $Q_D$ and $Q_C$ identities when $\partial_t B = 0$, $\partial_t P = 0$,
$\partial_t A_0 = 0$, $\partial_t f = 0$, and $\partial_t g = 0$ yields
$\frac{\partial}{\partial t}\langle \exp(\frac{i}{h} S_{\mathrm{int}}) g \rangle_{B, P} = 0$. -/
theorem polar_const_BP_deriv_eq_zero (dt : Derivation ℂ A A)
    {B : Matrix (Fin 3) (Fin 3) A} (hB : B.IsSymm) (hBdet : IsUnit B.det)
    {P : Matrix (Fin 1) (Fin 1) A} (hPdet : IsUnit P.det)
    (hdB : ∀ i j, dt (B i j) = 0) (hdP : ∀ a b, dt (P a b) = 0)
    {f φ₀ g : FormalBRSTSeries A 2 1}
    (hf : IsInvariantSeries polarVectorField f) (hdf : seriesDeriv dt f = 0)
    (hφ₀ : IsPureBosonic φ₀)
    (hg : IsInvariantDensity polarVectorField g) (hdg : seriesDeriv dt g = 0)
    {A₀ : A} (hdA₀ : dt A₀ = 0)
    (hSint : iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
        (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P ∈ filtrationSubmodule 1) :
    let Sint := iOverHFaddeevPopovIntAction f (fun _ ↦ φ₀)
      (faddeevPopovOp polarVectorField (fun _ ↦ φ₀)) A₀ B P
    seriesDeriv dt (wickExpectation B P (expSeries Sint * g)) = 0 := by
  intro Sint
  have hf_bos : IsPureBosonic f :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantSeries_iff.mp hf).1).1
  have hg_bos : IsPureBosonic g :=
    (isFormalPowerSeriesInX_iff.mp (isInvariantDensity_iff.mp hg).1).1
  have hL_bos : IsPureBosonic (partialX 1 φ₀) := by
    rw [isPureBosonic_iff]; intro idx; rw [partialX_coeff]
    obtain ⟨c, hc⟩ := isPureBosonic_iff.mp hφ₀ (idx.1, idx.2 + Finsupp.single 1 1)
    exact ⟨((idx.2 1 + 1 : ℕ) : A) * c, by rw [← hc, map_mul, Algebra.smul_def]⟩
  have hSint_ev : Sint ∈ paritySubmodule 0 :=
    iOverHFaddeevPopovIntAction_mem_paritySubmodule_zero A₀ B P
      (isPureBosonic_mem_paritySubmodule_zero hf_bos)
      (fun _ ↦ isPureBosonic_mem_paritySubmodule_zero hφ₀)
      (fun a b ↦ by
        rw [Subsingleton.elim a 0, Subsingleton.elim b 0, faddeevPopovOp_polarVectorField]
        exact isPureBosonic_mem_paritySubmodule_zero hL_bos)
  rw [polar_deriv_exp_when_BP_const dt hB hBdet hPdet hdB hdP hSint hSint_ev hdg]
  have hdSint :
      seriesDeriv dt Sint =
        iOverH * polarVarLambda * seriesDeriv dt φ₀ +
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀) := by
    dsimp only [Sint]
    rw [iOverHFaddeevPopovIntAction_def, map_add]
    have hsum1 : (∑ a : Fin 1, varLambda a * φ₀) = polarVarLambda * φ₀ := by
      simp [polarVarLambda_eq_varLambda]
    have hgh1 :
        (∑ a : Fin 1, ∑ b : Fin 1,
          varC a * varCBar b *
            (faddeevPopovOp polarVectorField (fun _ ↦ φ₀) a b - ofCoeff (P a b))) =
        polarVarC * polarVarCBar * (partialX 1 φ₀ - ofCoeff (P 0 0)) := by
      simp [polarVarC_def, polarVarCBar_def, faddeevPopovOp_polarVectorField]
    have hdi : seriesDeriv dt (iOverH : FormalBRSTSeries A 2 1) = 0 := by
      rw [iOverH_def, iSeries_def, seriesDeriv_mul, seriesDeriv_ofCoeff, deriv_iCoeff_eq_zero,
        seriesDeriv_varHInv, mul_zero, add_zero, ← algebraMap_eq_ofCoeff, map_zero, zero_mul]
    have hz0 : (ofCoeff 0 : FormalBRSTSeries A 2 1) = 0 := by
      rw [← algebraMap_eq_ofCoeff, map_zero]
    have hd_quad :
        seriesDeriv dt
          (halfSeries * ∑ i : Fin 3, ∑ j : Fin 3,
            (ofCoeff (B i j) : FormalBRSTSeries A 2 1) * varX i * varX j) = 0 := by
      have hdh : seriesDeriv dt (halfSeries : FormalBRSTSeries A 2 1) = 0 := by
        rw [halfSeries_def, seriesDeriv_ofCoeff, halfCoeff_def, Derivation.map_algebraMap,
          ← algebraMap_eq_ofCoeff, map_zero]
      rw [seriesDeriv_mul, hdh, zero_mul, zero_add, map_sum]
      have hs0 : (∑ i : Fin 3, seriesDeriv dt
          (∑ j : Fin 3, (ofCoeff (B i j) : FormalBRSTSeries A 2 1) * varX i * varX j)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [map_sum]
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp [seriesDeriv_mul, hdB, hz0]
      rw [hs0, mul_zero]
    have hd_lam : seriesDeriv dt (polarVarLambda * φ₀) = polarVarLambda * seriesDeriv dt φ₀ := by
      rw [polarVarLambda_def, seriesDeriv_mul, seriesDeriv_varX, zero_mul, zero_add]
    have hd_gh :
        seriesDeriv dt (polarVarC * polarVarCBar * (partialX 1 φ₀ - ofCoeff (P 0 0))) =
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀) := by
      rw [seriesDeriv_mul, seriesDeriv_mul, polarVarC_def, polarVarCBar_def, seriesDeriv_varC,
        seriesDeriv_varCBar, zero_mul, mul_zero, add_zero, zero_mul, zero_add,
        map_sub, seriesDeriv_ofCoeff, hdP 0 0, hz0, sub_zero]
    rw [hsum1, hgh1, seriesDeriv_mul, hdi, zero_mul, zero_add, map_sub, map_sub, map_add, hdf,
      seriesDeriv_ofCoeff, hdA₀, hz0, hd_quad, sub_zero, sub_zero, zero_add, hd_lam, ← mul_assoc,
      hd_gh]
  have hQD := polar_diagram_QD_identity dt B hPdet hf_bos hφ₀ hg_bos hSint
  have hQC := polar_diagram_QC_identity dt hB hBdet hPdet hf hφ₀ hg hSint
  change wickExpectation B P
      (expSeries Sint *
        (-(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀) +
          iOverH * polarVarLambda * seriesDeriv dt φ₀) * g) = 0 at hQD
  change wickExpectation B P
      (expSeries Sint *
        (iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
            seriesDeriv dt φ₀ +
          polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g) = 0 at hQC
  have hsum := congrArg₂ (· + ·) hQD hQC
  rw [add_zero, ← map_add] at hsum
  have hcomb :
      expSeries Sint *
          (iOverH * polarVarLambda * seriesDeriv dt φ₀ +
            polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g =
        expSeries Sint *
            (-(iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
                seriesDeriv dt φ₀) +
              iOverH * polarVarLambda * seriesDeriv dt φ₀) * g +
          expSeries Sint *
            (iOverH * polarVarC * polarVarCBar * polarVarLambda * partialX 1 φ₀ *
                seriesDeriv dt φ₀ +
              polarVarC * polarVarCBar * seriesDeriv dt (partialX 1 φ₀)) * g := by
    simp only [mul_add, add_mul, mul_neg, neg_mul]
    abel
  rw [hdSint, hcomb, hsum]

end PolarVerticesAndDiagrams

end Papers.arxiv_2609_05872
