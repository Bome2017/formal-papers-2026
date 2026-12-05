module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan Sheng, "A density-functional
   perspective on force fields", arXiv:2604.25215 (v3), https://arxiv.org/abs/2604.25215.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2604_25215.Configuration
public import Papers.arxiv_2604_25215.DerivativeHierarchy
public import Papers.arxiv_2604_25215.Duality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Concrete Analytical Realization and Intended-Domain Verification

Provides non-degenerate, infinite-dimensional and multi-nucleus physical realizations verifying
that all hypotheses of the Born–Oppenheimer pullback, Lieb Legendre–Fenchel duality, and
first- and second-order nuclear derivative hierarchy theorems are jointly satisfied:

1. **Heteronuclear diatomic nuclear configuration** ($\mathrm{HeH}^+$, $M = 2$, nuclear charges
   $Z_0 = 1$, $Z_1 = 2$, bond vector $(a, 0, 0)$ with $a > 0$): collision-free regularity,
   exact nuclear repulsion $V_{\mathrm{nn}}(R) = 2 / a$, and exact nuclear repulsion force
   $-\partial V_{\mathrm{nn}}(R) / \partial R_{1,0} = 2 / a^2$.
2. **Slater $1s$ electron density and regularized Coulomb potential in Lieb's spaces**:
   $\rho(\mathbf{r}) = \exp(-\alpha \|\mathbf{r}\|) \in L^1(\mathbb{R}^3) \cap L^3(\mathbb{R}^3)$
   ($\alpha > 0$) and bounded softened Coulomb external potentials in
   $L^\infty(\mathbb{R}^3) + L^{3/2}(\mathbb{R}^3)$, with integrable spatial pairing
   $\langle v, \rho \rangle$.
3. **Hilbert-space quadratic response DFT model coupled to a diatomic configuration**:
   exact Legendre–Fenchel duality $E[v] = \inf_\rho \{F[\rho] + \langle v, \rho \rangle\}$,
   superdifferential–subdifferential reciprocity
   $\rho_v \in \partial^+ E[v] \iff -v \in \partial F[\rho_v]$,
   exact first-order nuclear force, and exact second-order nuclear Hessian decomposition into
   electronic response, potential-map curvature, and nuclear–nuclear repulsion.

## Source correspondence

Supports Sections 2–6 (`main.tex:122-376`) of `arXiv:2604.25215v3` with concrete
non-degenerate domain instantiations.
-/

public section

namespace Papers.arxiv_2604_25215

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Heteronuclear Diatomic Configuration ($\mathrm{HeH}^+$) -/

/-- Heteronuclear diatomic nuclear charges $Z_0 = 1$, $Z_1 = 2$ ($\mathrm{HeH}^+$). -/
@[expose] def diatomicCharges : Fin 2 → ℝ :=
  ![1, 2]

/-- Heteronuclear diatomic nuclear configuration $R_0 = (0, 0, 0)$ and $R_1 = (a, 0, 0)$ in
$(\mathbb{R}^3)^2$. -/
@[expose] noncomputable def diatomicConfig (a : ℝ) : NuclearConfig 2 :=
  ![0, EuclideanSpace.single 0 a]

private lemma diatomicConfig_zero_apply (a : ℝ) (α : Fin 3) :
    diatomicConfig a 0 α = 0 := by
  simp [diatomicConfig]

private lemma diatomicConfig_one_apply_zero (a : ℝ) :
    diatomicConfig a 1 0 = a := by
  simp [diatomicConfig]

/-- For nonzero bond length $a \ne 0$, the diatomic configuration `diatomicConfig a` is
collision-free. -/
theorem diatomicConfig_isCollisionFree {a : ℝ} (ha : a ≠ 0) :
    IsCollisionFree (diatomicConfig a) := by
  rw [isCollisionFree_iff]
  intro I J hIJ
  fin_cases I <;> fin_cases J
  · exact False.elim (hIJ rfl)
  · intro hEq
    have h0 : diatomicConfig a 0 0 = diatomicConfig a 1 0 :=
      congrArg (fun v : Position3 ↦ v 0) hEq
    rw [diatomicConfig_zero_apply, diatomicConfig_one_apply_zero] at h0
    exact ha h0.symm
  · intro hEq
    have h0 : diatomicConfig a 1 0 = diatomicConfig a 0 0 :=
      congrArg (fun v : Position3 ↦ v 0) hEq
    rw [diatomicConfig_zero_apply, diatomicConfig_one_apply_zero] at h0
    exact ha h0
  · exact False.elim (hIJ rfl)

private lemma norm_diatomicConfig_sub {a : ℝ} (ha : 0 < a) :
    ‖diatomicConfig a 1 - diatomicConfig a 0‖ = a := by
  have hDiff : diatomicConfig a 1 - diatomicConfig a 0 = EuclideanSpace.single 0 a := by
    simp [diatomicConfig]
  rw [hDiff]
  have hSq : ‖(EuclideanSpace.single 0 a : Position3)‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp
  have hNonneg : 0 ≤ ‖(EuclideanSpace.single 0 a : Position3)‖ := norm_nonneg _
  nlinarith

/-- Exact nuclear–nuclear repulsion energy $V_{\mathrm{nn}}(R) = 2 / a$ for `diatomicConfig a`
with $a > 0$ and charges $(1, 2)$. -/
theorem nuclearRepulsion_diatomicConfig {a : ℝ} (ha : 0 < a) :
    nuclearRepulsion diatomicCharges (diatomicConfig a) = 2 / a := by
  rw [nuclearRepulsion_def, Fin.sum_univ_two]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by
    ext j
    fin_cases j <;> simp
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by
    ext j
    fin_cases j <;> simp
  rw [hIoi0, hIoi1, Finset.sum_singleton, Finset.sum_empty, add_zero]
  have hNorm : ‖diatomicConfig a 0 - diatomicConfig a 1‖ = a := by
    rw [norm_sub_rev]
    exact norm_diatomicConfig_sub ha
  rw [hNorm]
  simp only [diatomicCharges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact repulsive nuclear–nuclear force component
$-\partial V_{\mathrm{nn}}(R) / \partial R_{1,0} = 2 / a^2$ along the bond axis for $a > 0$. -/
theorem neg_partial_nuclearRepulsion_diatomicConfig {a : ℝ} (ha : 0 < a) :
    -(fderiv ℝ (nuclearRepulsion diatomicCharges) (diatomicConfig a) (nuclearBasisVec 1 0)) =
      2 / a ^ 2 := by
  rw [partial_nuclearRepulsion_eq diatomicCharges (diatomicConfig_isCollisionFree ha.ne') 1 0]
  have hErase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by
    ext j
    fin_cases j <;> simp
  rw [hErase, Finset.sum_singleton, norm_diatomicConfig_sub ha,
    diatomicConfig_one_apply_zero, diatomicConfig_zero_apply]
  simp only [diatomicCharges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_zero]
  have haNe : a ≠ 0 := ha.ne'
  field_simp

/-! ### 2. Slater Density and Softened Coulomb Potential in Lieb Spaces -/

/-- Radial Slater $1s$-type electron density
$\rho_\alpha(\mathbf{r}) = \exp(-\alpha \|\mathbf{r}\|)$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def slaterDensity (α : ℝ) (r : Position3) : ℝ :=
  Real.exp (-(α * ‖r‖))

/-- Softened point-nuclear Coulomb external potential
$v_{R,\varepsilon}(\mathbf{r}) =
-\sum_{I=1}^M Z_I (\|\mathbf{r} - R_I\|^2 + \varepsilon^2)^{-1/2}$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def softenedCoulombPotential {M : ℕ} (Z : Fin M → ℝ) (ε : ℝ)
    (R : NuclearConfig M) (r : Position3) : ℝ :=
  -∑ I : Fin M, Z I / Real.sqrt (‖r - R I‖ ^ 2 + ε ^ 2)

/-- For $\alpha > 0$, the Slater density $\rho_\alpha(\mathbf{r}) = \exp(-\alpha \|\mathbf{r}\|)$
lies in Lieb's density space $X_\rho = L^1(\mathbb{R}^3) \cap L^3(\mathbb{R}^3)$ (`eq:spaces`). -/
theorem memLiebDensitySpace_slaterDensity {α : ℝ} (hα : 0 < α) :
    MemLiebDensitySpace (volume : Measure Position3) (slaterDensity α) := by
  have h1 : Integrable (slaterDensity α) (volume : Measure Position3) :=
    TauCeti.integrable_exp_neg_mul_norm (volume : Measure Position3) hα
  have h3Int : Integrable (fun r : Position3 ↦ ‖slaterDensity α r‖ ^ (3 : ℝ))
      (volume : Measure Position3) := by
    have hEq : (fun r : Position3 ↦ ‖slaterDensity α r‖ ^ (3 : ℝ)) =
        fun r : Position3 ↦ Real.exp (-((3 * α) * ‖r‖)) := by
      ext r
      rw [slaterDensity, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      ring_nf
    rw [hEq]
    exact TauCeti.integrable_exp_neg_mul_norm (volume : Measure Position3) (by linarith)
  have h3Mem1 : MemLp (fun r : Position3 ↦ ‖slaterDensity α r‖ ^ (3 : ℝ)) 1
      (volume : Measure Position3) :=
    memLp_one_iff_integrable.mpr h3Int
  have hRpow := eLpNorm_norm_rpow (slaterDensity α) h1.aestronglyMeasurable
    (p := 1) (q := 3) (by norm_num)
  have hExp3 : (1 : ℝ≥0∞) * ENNReal.ofReal 3 = 3 := by simp
  rw [hExp3] at hRpow
  have hLt : eLpNorm (slaterDensity α) 3 (volume : Measure Position3) < ⊤ := by
    by_contra hTop
    rw [not_lt, top_le_iff] at hTop
    rw [hTop] at hRpow
    have hTopPow : (⊤ : ℝ≥0∞) ^ (3 : ℝ) = ⊤ := ENNReal.top_rpow_of_pos (by norm_num)
    rw [hTopPow] at hRpow
    exact h3Mem1.eLpNorm_lt_top.ne hRpow
  rw [memLiebDensitySpace_iff]
  exact And.intro (memLp_one_iff_integrable.mpr h1) (memLp_iff.mpr hLt)

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For $\varepsilon \ne 0$, the softened Coulomb potential $v_{R,\varepsilon}$ is bounded and
continuous on $\mathbb{R}^3$, hence belongs to Lieb's potential space
$X_v = L^\infty(\mathbb{R}^3) + L^{3/2}(\mathbb{R}^3)$ (`eq:spaces`). -/
theorem memLiebPotentialSpace_softenedCoulombPotential {M : ℕ} (Z : Fin M → ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (R : NuclearConfig M) :
    MemLiebPotentialSpace (volume : Measure Position3) (softenedCoulombPotential Z ε R) := by
  have hCont : Continuous (softenedCoulombPotential Z ε R) := by
    unfold softenedCoulombPotential
    refine continuous_neg.comp (continuous_sum_finset _ _ fun I _ ↦ ?_)
    refine continuous_const.div ?_ fun r ↦ ?_
    · refine Real.continuous_sqrt.comp ?_
      exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).add
        continuous_const
    · have hPos : 0 < ‖r - R I‖ ^ 2 + ε ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
      exact (Real.sqrt_pos.mpr hPos).ne'
  have hBound : ∀ r : Position3,
      ‖softenedCoulombPotential Z ε R r‖ ≤ ∑ I : Fin M, |Z I| / |ε| := by
    intro r
    rw [softenedCoulombPotential, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_div]
    have hSqrt : |ε| ≤ |Real.sqrt (‖r - R I‖ ^ 2 + ε ^ 2)| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |ε| = Real.sqrt (ε ^ 2) := (Real.sqrt_sq_eq_abs ε).symm
        _ ≤ Real.sqrt (‖r - R I‖ ^ 2 + ε ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hε) hSqrt
  exact MemLiebPotentialSpace.of_memLp_top (volume : Measure Position3)
    (memLp_top_of_bound hCont.aestronglyMeasurable _ (Filter.Eventually.of_forall hBound))

/-- Joint integrability of the spatial pairing $\langle v_{R,\varepsilon}, \rho_\alpha \rangle$ on
$\mathbb{R}^3$ (`eq:pairing`, `eq:spaces`). -/
theorem integrable_softenedCoulomb_mul_slaterDensity {M : ℕ} (Z : Fin M → ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (R : NuclearConfig M) {α : ℝ} (hα : 0 < α) :
    Integrable (fun r : Position3 ↦ softenedCoulombPotential Z ε R r * slaterDensity α r)
      (volume : Measure Position3) :=
  integrable_mul_of_memLiebSpaces (volume : Measure Position3)
    (memLiebPotentialSpace_softenedCoulombPotential Z hε R)
    (memLiebDensitySpace_slaterDensity hα)

/-! ### 3. Hilbert-Space Quadratic DFT Model and Joint Pullback Verification -/

/-- Quadratic concave external-potential energy functional on a real Hilbert space $V$:
$E[v] = \langle \rho_0, v \rangle - \frac{\kappa}{2} \|v\|^2$. -/
@[expose] noncomputable def quadraticEnergy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) (κ : ℝ) (v : V) : ℝ :=
  ⟪ρ₀, v⟫ - (κ / 2) * ‖v‖ ^ 2

/-- Dual quadratic universal functional on $V$:
$F[\rho] = \frac{1}{2\kappa} \|\rho - \rho_0\|^2$. -/
@[expose] noncomputable def quadraticUniversal {V : Type*} [NormedAddCommGroup V]
    (ρ₀ : V) (κ : ℝ) (ρ : V) : ℝ :=
  (1 / (2 * κ)) * ‖ρ - ρ₀‖ ^ 2

/-- Fréchet derivative of `quadraticEnergy ρ₀ κ` at $v$:
$\mathrm{D}E[v](w) = \langle w, \rho_0 - \kappa v \rangle$. -/
theorem hasFDerivAt_quadraticEnergy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) (κ : ℝ) (v : V) :
    HasFDerivAt (quadraticEnergy ρ₀ κ) (innerSL ℝ (ρ₀ - κ • v)) v := by
  have h1 : HasFDerivAt (fun u : V ↦ ⟪ρ₀, u⟫) (innerSL ℝ ρ₀) v :=
    (innerSL ℝ ρ₀).hasFDerivAt
  have h2 : HasFDerivAt (fun u : V ↦ (κ / 2) * ‖u‖ ^ 2)
      ((κ / 2) • (2 • (innerSL ℝ v).comp (ContinuousLinearMap.id ℝ V))) v :=
    (hasFDerivAt_id v).norm_sq.const_mul (κ / 2)
  have hSub := h1.fun_sub h2
  convert hSub using 1
  · rfl
  · ext w
    simp only [innerSL_apply_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring

/-- Second-order response operator of `quadraticEnergy ρ₀ κ`:
$\chi_v(w_1, w_2) = -\kappa \langle w_1, w_2 \rangle$. -/
theorem responseOperator_quadraticEnergy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) (κ : ℝ) (v w₁ w₂ : V) :
    responseOperator (quadraticEnergy ρ₀ κ) v w₁ w₂ = -κ * ⟪w₁, w₂⟫ := by
  have hGrad : fderiv ℝ (quadraticEnergy ρ₀ κ) = fun u : V ↦ innerSL ℝ (ρ₀ - κ • u) := by
    ext u w
    rw [(hasFDerivAt_quadraticEnergy ρ₀ κ u).fderiv]
  have hDeriv2 : HasFDerivAt (fun u : V ↦ innerSL ℝ (ρ₀ - κ • u))
      ((-κ) • (innerSL ℝ (E := V))) v := by
    have hAff : HasFDerivAt (fun u : V ↦ ρ₀ - κ • u)
        ((-κ) • ContinuousLinearMap.id ℝ V) v := by
      have h0 : HasFDerivAt (fun u : V ↦ ρ₀ - κ • u)
          (0 - κ • ContinuousLinearMap.id ℝ V) v :=
        (hasFDerivAt_const ρ₀ v).fun_sub ((hasFDerivAt_id v).const_smul κ)
      rwa [zero_sub, ← neg_smul] at h0
    have hComp := (innerSL ℝ (E := V)).hasFDerivAt.comp v hAff
    convert hComp using 1
    · rfl
    · ext u z
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul]
      rw [innerSL_apply_apply ℝ (-κ • u) z, innerSL_apply_apply, real_inner_smul_left]
  rw [responseOperator_def, hGrad, hDeriv2.fderiv, smul_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- Exact superdifferential membership $\rho_0 - \kappa v \in \partial^+ E[v]$ for the quadratic
functional `quadraticEnergy ρ₀ κ` with $\kappa > 0$. -/
theorem mem_superdifferential_quadraticEnergy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) {κ : ℝ} (hκ : 0 < κ) (v : V) :
    (ρ₀ - κ • v) ∈ superdifferential (innerₗ V)
      (fun u : V ↦ (quadraticEnergy ρ₀ κ u : EReal)) v := by
  rw [mem_superdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun v' ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hId : quadraticEnergy ρ₀ κ v' =
      quadraticEnergy ρ₀ κ v + innerₗ V (v' - v) (ρ₀ - κ • v) - (κ / 2) * ‖v' - v‖ ^ 2 := by
    simp only [quadraticEnergy, innerₗ_apply_apply]
    have hExpand : ‖v'‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v' - v, v⟫ + ‖v' - v‖ ^ 2 := by
      have hDecomp : v' = (v' - v) + v := by abel
      calc ‖v'‖ ^ 2 = ‖(v' - v) + v‖ ^ 2 := by rw [← hDecomp]
        _ = ‖v' - v‖ ^ 2 + 2 * ⟪v' - v, v⟫ + ‖v‖ ^ 2 := norm_add_sq_real (v' - v) v
        _ = ‖v‖ ^ 2 + 2 * ⟪v' - v, v⟫ + ‖v' - v‖ ^ 2 := by ring
    have hSymm : ⟪ρ₀, v'⟫ = ⟪v', ρ₀⟫ := real_inner_comm v' ρ₀
    have hSymm2 : ⟪ρ₀, v⟫ = ⟪v, ρ₀⟫ := real_inner_comm v ρ₀
    rw [hExpand, hSymm, hSymm2]
    simp only [inner_sub_left, inner_sub_right, inner_smul_right]
    ring
  have hNonneg : 0 ≤ (κ / 2) * ‖v' - v‖ ^ 2 := by positivity
  linarith

/-- Joint Legendre–Fenchel duality verification (`eq:duality_pair` and `eq:subgradient_pair`):
for $\kappa > 0$, `sourceEnergy (innerₗ V) (fun ρ ↦ (quadraticUniversal ρ₀ κ ρ : EReal)) v`
attains the exact value `(quadraticEnergy ρ₀ κ v : EReal)` at $\rho_v = \rho_0 - \kappa v$,
and `-v ∈ TauCeti.subdifferential (innerₗ V).flip (fun ρ ↦ (quadraticUniversal ρ₀ κ ρ : EReal))
(ρ₀ - κ • v)`. -/
theorem sourceEnergy_quadraticUniversal_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) {κ : ℝ} (hκ : 0 < κ) (v : V) :
    sourceEnergy (innerₗ V) (fun ρ : V ↦ (quadraticUniversal ρ₀ κ ρ : EReal)) v =
      (quadraticEnergy ρ₀ κ v : EReal) ∧
    -v ∈ TauCeti.subdifferential (innerₗ V).flip
      (fun ρ : V ↦ (quadraticUniversal ρ₀ κ ρ : EReal)) (ρ₀ - κ • v) := by
  have hκNe : κ ≠ 0 := hκ.ne'
  have hPoint : quadraticUniversal ρ₀ κ (ρ₀ - κ • v) + innerₗ V v (ρ₀ - κ • v) =
      quadraticEnergy ρ₀ κ v := by
    simp only [quadraticUniversal, quadraticEnergy, innerₗ_apply_apply]
    have hDiff : (ρ₀ - κ • v) - ρ₀ = (-κ) • v := by
      rw [neg_smul]
      abel
    rw [hDiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hκ, inner_sub_right,
      inner_smul_right]
    have hSymm : ⟪v, ρ₀⟫ = ⟪ρ₀, v⟫ := real_inner_comm ρ₀ v
    rw [hSymm, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hLower : ∀ ρ : V,
      (quadraticEnergy ρ₀ κ v : EReal) ≤
        (quadraticUniversal ρ₀ κ ρ : EReal) + (innerₗ V v ρ : EReal) := by
    intro ρ
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simp only [quadraticUniversal, quadraticEnergy, innerₗ_apply_apply]
    have hDecomp : ρ = (ρ - (ρ₀ - κ • v)) + (ρ₀ - κ • v) := by abel
    have hDiff : ρ - ρ₀ = (ρ - (ρ₀ - κ • v)) - κ • v := by abel
    have hSq : ‖ρ - ρ₀‖ ^ 2 =
        ‖ρ - (ρ₀ - κ • v)‖ ^ 2 - 2 * κ * ⟪ρ - (ρ₀ - κ • v), v⟫ + κ ^ 2 * ‖v‖ ^ 2 := by
      rw [hDiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      ring
    rw [hSq]
    have hInner : ⟪v, ρ⟫ = ⟪ρ - (ρ₀ - κ • v), v⟫ + ⟪ρ₀, v⟫ - κ * ‖v‖ ^ 2 := by
      calc ⟪v, ρ⟫ = ⟪ρ, v⟫ := real_inner_comm ρ v
        _ = ⟪(ρ - (ρ₀ - κ • v)) + (ρ₀ - κ • v), v⟫ := by rw [← hDecomp]
        _ = ⟪ρ - (ρ₀ - κ • v), v⟫ + ⟪ρ₀ - κ • v, v⟫ := inner_add_left _ _ _
        _ = ⟪ρ - (ρ₀ - κ • v), v⟫ + (⟪ρ₀, v⟫ - κ * ⟪v, v⟫) := by
            rw [inner_sub_left ρ₀ (κ • v) v, real_inner_smul_left]
        _ = ⟪ρ - (ρ₀ - κ • v), v⟫ + ⟪ρ₀, v⟫ - κ * ‖v‖ ^ 2 := by
            rw [real_inner_self_eq_norm_sq]
            ring
    rw [hInner]
    have hNonneg : 0 ≤ (1 / (2 * κ)) * ‖ρ - (ρ₀ - κ • v)‖ ^ 2 := by positivity
    have hAlg : ⟪ρ₀, v⟫ - κ / 2 * ‖v‖ ^ 2 + (1 / (2 * κ)) * ‖ρ - (ρ₀ - κ • v)‖ ^ 2 =
        1 / (2 * κ) * (‖ρ - (ρ₀ - κ • v)‖ ^ 2 - 2 * κ * ⟪ρ - (ρ₀ - κ • v), v⟫ +
          κ ^ 2 * ‖v‖ ^ 2) + (⟪ρ - (ρ₀ - κ • v), v⟫ + ⟪ρ₀, v⟫ - κ * ‖v‖ ^ 2) := by
      field_simp
      ring
    linarith
  have hEnergyEq : sourceEnergy (innerₗ V)
      (fun ρ : V ↦ (quadraticUniversal ρ₀ κ ρ : EReal)) v =
      (quadraticEnergy ρ₀ κ v : EReal) := by
    rw [sourceEnergy_apply]
    refine le_antisymm ?_ (le_iInf hLower)
    calc ⨅ ρ : V, ((quadraticUniversal ρ₀ κ ρ : EReal) + (innerₗ V v ρ : EReal))
        ≤ (quadraticUniversal ρ₀ κ (ρ₀ - κ • v) : EReal) +
            (innerₗ V v (ρ₀ - κ • v) : EReal) :=
          iInf_le _ (ρ₀ - κ • v)
      _ = (quadraticEnergy ρ₀ κ v : EReal) := by
          rw [← EReal.coe_add, hPoint]
  refine ⟨hEnergyEq, ?_⟩
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro ρ'
  have hBound := EReal.coe_le_coe_iff.mp (hLower ρ')
  simp only [LinearMap.flip_apply, map_neg, innerₗ_apply_apply] at hBound hPoint ⊢
  rw [inner_sub_right]
  linarith

/-- End-to-end joint instantiation of the Born–Oppenheimer pullback force and Hessian formulas
(`eq:force_final`, `eq:hessian_final`) for the diatomic configuration `diatomicConfig a` ($a > 0$)
coupled to `quadraticEnergy ρ₀ κ` along any smooth potential map $\Phi : (\mathbb{R}^3)^2 \to V$:
1. $F_{1,0}(R) = -\langle \rho_R, \partial_{1,0}\Phi(R) \rangle + 2 / a^2$,
2. $H_{(1,0),(1,0)}(R) =
   -\kappa \|\partial_{1,0}\Phi(R)\|^2 + \langle \rho_R, \partial_{1,0}^2\Phi(R) \rangle
   + \partial_{1,0}^2 V_{\mathrm{nn}}(R)$,
where $\rho_R = \rho_0 - \kappa \Phi(R)$ is the pulled-back ground-state density. -/
theorem diatomic_quadraticDFT_force_and_hessian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ρ₀ : V) (κ : ℝ) {Φ : NuclearConfig 2 → V} {a : ℝ} (ha : 0 < a)
    (hΦ : ContDiffAt ℝ 2 Φ (diatomicConfig a)) :
    let R := diatomicConfig a
    let EBO := bornOppenheimerEnergy (quadraticEnergy ρ₀ κ) Φ (nuclearRepulsion diatomicCharges)
    let ρR := ρ₀ - κ • Φ R
    nuclearForce EBO R 1 0 =
      -⟪ρR, fderiv ℝ Φ R (nuclearBasisVec 1 0)⟫ + 2 / a ^ 2 ∧
    nuclearHessian EBO R 1 1 0 0 =
      -κ * ‖fderiv ℝ Φ R (nuclearBasisVec 1 0)‖ ^ 2 +
        ⟪ρR, iteratedFDeriv ℝ 2 Φ R ![nuclearBasisVec 1 0, nuclearBasisVec 1 0]⟫ +
        nuclearHessian (nuclearRepulsion diatomicCharges) R 1 1 0 0 := by
  intro R EBO ρR
  have hE : ContDiffAt ℝ 2 (quadraticEnergy ρ₀ κ) (Φ R) := by
    have h1 : ContDiffAt ℝ 2 (fun u : V ↦ ⟪ρ₀, u⟫) (Φ R) := (innerSL ℝ ρ₀).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun u : V ↦ (κ / 2) * ‖u‖ ^ 2) (Φ R) :=
      contDiffAt_const.mul (contDiff_norm_sq ℝ).contDiffAt
    exact h1.sub h2
  have hVnn : ContDiffAt ℝ 2 (nuclearRepulsion diatomicCharges) R := by
    have hVnnEq : nuclearRepulsion diatomicCharges =
        fun Q : NuclearConfig 2 ↦
          ∑ I : Fin 2, ∑ J ∈ Finset.Ioi I,
            diatomicCharges I * diatomicCharges J / ‖Q I - Q J‖ :=
      funext (nuclearRepulsion_def diatomicCharges)
    rw [hVnnEq]
    refine ContDiffAt.sum fun I _ ↦ ContDiffAt.sum fun J hJ ↦ ?_
    have hIJ : I ≠ J := ne_of_lt (Finset.mem_Ioi.mp hJ)
    have hNe : R I - R J ≠ 0 :=
      sub_ne_zero.mpr ((diatomicConfig_isCollisionFree ha.ne').ne hIJ)
    let pI : NuclearConfig 2 →L[ℝ] Position3 := ContinuousLinearMap.proj I
    let pJ : NuclearConfig 2 →L[ℝ] Position3 := ContinuousLinearMap.proj J
    have hSub : ContDiffAt ℝ 2 (fun Q : NuclearConfig 2 ↦ Q I - Q J) R :=
      pI.contDiff.contDiffAt.sub pJ.contDiff.contDiffAt
    exact contDiffAt_const.div (hSub.norm ℝ hNe) (norm_ne_zero_iff.mpr hNe)
  have hGradE : fderiv ℝ (quadraticEnergy ρ₀ κ) (Φ R) = innerSL ℝ ρR :=
    (hasFDerivAt_quadraticEnergy ρ₀ κ (Φ R)).fderiv
  refine ⟨?_, ?_⟩
  · have hForce := fderiv_bornOppenheimerEnergy
      (hE.differentiableAt (by norm_num)) (hΦ.differentiableAt (by norm_num))
      (hVnn.differentiableAt (by norm_num))
    rw [nuclearForce_def]
    change -(fderiv ℝ EBO R (nuclearBasisVec 1 0)) = _
    rw [hForce]
    simp only [add_apply, ContinuousLinearMap.comp_apply, hGradE, innerSL_apply_apply]
    have hRep := neg_partial_nuclearRepulsion_diatomicConfig ha
    change -(fderiv ℝ (nuclearRepulsion diatomicCharges) R (nuclearBasisVec 1 0)) = 2 / a ^ 2
      at hRep
    linarith
  · rw [nuclearHessian_bornOppenheimerEnergy_eq_operator hE hΦ hVnn,
      responseOperator_quadraticEnergy, hGradE, innerSL_apply_apply, real_inner_self_eq_norm_sq]

end Papers.arxiv_2604_25215
