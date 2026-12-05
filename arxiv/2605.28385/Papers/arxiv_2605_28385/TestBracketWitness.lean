module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, Nejib Brahmia, Tarek
   Fajraoui, Fehmi Mabrouk, "Operator-Norm Transfer and Cohomological Rigidity for Quaternionic
   Quasi-Lie Structures with Application to Sliding Mode $\beta$-Exponential Stability",
   arXiv:2605.28385, https://arxiv.org/abs/2605.28385. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28385.OperatorTransfer
public import Papers.arxiv_2605_28385.QuasiLieCohomology
public import Papers.arxiv_2605_28385.RealRepAndGOSL

/-!
# Analytical Illustrations and Verification of the Quaternionic Test Bracket

This module formalizes Section 7 and Appendix B of Athmouni, Brahmia, Fajraoui, and Mabrouk
(`arXiv:2605.28385`) under standard Lean axioms, providing an explicit non-vacuity and
sharpness witness on $\mathbb{H}^1$:

- Standard orthonormal quaternionic basis vectors `testE1`, `testEI`, `testEJ`, `testEK` in
  `QuatVec (Fin 1)` with unit norms and mutual orthogonality under `quatInner`.
- Exact multiplication table of `testBracket` on `(testEI, testEJ, testEK)`, exact bilinear
  operator-norm constant `testBracket_bilinear_sup_eq` ($A = 2\varepsilon_b = 1/5$), vanishing of
  `jacobiator testBracket` on pure-imaginary inputs (`testBracket_jacobiator_imaginary_eq_zero`),
  non-vanishing on $(1 + \mathbf{i}, \mathbf{j}, \mathbf{k})$ (`testBracket_jacobiator_one_add_i`),
  and exact sharp Jacobiator supremum `testBracket_jacobiator_sup_eq` ($6 C_2 = 1/25$,
  $C_2 = 1/150$).
- Admissible rigidity radii `testEpsStar_eq` ($\varepsilon^* = 5/16$) and `testEpsStarAnti_eq`
  ($\varepsilon^*_{\mathrm{anti}} = 1/2$), trivial cohomological matching and identity projector
  `testBracket_cmc_and_projector` for $B = 1$, and exact rational GOSL and residual constants
  for $M_0 = 1/10$.
- Spectral verification of $P = I$ (`testP_isHermitian`, `testP_quatPosDef`, `testP_lambdaMax`,
  `testP_lambdaMin`) and strict LMI and forward-invariance threshold feasibility
  `testSystem_lmi_strict_feasibility` ($\beta^* \lambda_{\min}(P^*) > \kappa_\infty$).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2605_28385

/-! ### Standard Unit Basis in `QuatVec (Fin 1)` -/

section TestBasis

/-- Canonical real unit basis vector $(1, 0, 0, 0) \in \mathbb{H}^1$. -/
def testE1 : QuatVec (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℍ)

/-- Canonical imaginary unit basis vector $\mathbf{i} = (0, 1, 0, 0) \in \mathbb{H}^1$. -/
def testEI : QuatVec (Fin 1) := WithLp.toLp 2 fun _ ↦ ⟨0, 1, 0, 0⟩

/-- Canonical imaginary unit basis vector $\mathbf{j} = (0, 0, 1, 0) \in \mathbb{H}^1$. -/
def testEJ : QuatVec (Fin 1) := WithLp.toLp 2 fun _ ↦ ⟨0, 0, 1, 0⟩

/-- Canonical imaginary unit basis vector $\mathbf{k} = (0, 0, 0, 1) \in \mathbb{H}^1$. -/
def testEK : QuatVec (Fin 1) := WithLp.toLp 2 fun _ ↦ ⟨0, 0, 0, 1⟩

@[simp]
theorem testE1_apply (i : Fin 1) : testE1 i = (1 : ℍ) := rfl

@[simp]
theorem testEI_apply (i : Fin 1) : testEI i = ⟨0, 1, 0, 0⟩ := rfl

@[simp]
theorem testEJ_apply (i : Fin 1) : testEJ i = ⟨0, 0, 1, 0⟩ := rfl

@[simp]
theorem testEK_apply (i : Fin 1) : testEK i = ⟨0, 0, 0, 1⟩ := rfl

private lemma norm_const_quatVec_one (q : ℍ) (hq : q.normSq = 1) :
    ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ q)‖ = 1 := by
  have hq_norm : ‖q‖ = 1 := by
    have hsq : ‖q‖ ^ 2 = 1 := by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, hq]
    nlinarith [norm_nonneg q]
  rw [PiLp.norm_eq_of_L2]
  simp [hq_norm]

private lemma ne_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {x : E} (hx : ‖x‖ = 1) :
    x ≠ 0 := fun h0 ↦ by
  rw [h0, norm_zero] at hx
  norm_num at hx

private lemma quatInner_const_eq_zero {p q : ℍ} (h : (star p * q).re = 0) :
    quatInner (WithLp.toLp 2 fun _ : Fin 1 ↦ p) (WithLp.toLp 2 fun _ : Fin 1 ↦ q) = 0 := by
  rw [quatInner_eq_sum_re_star_mul]
  simpa using h

theorem norm_testE1 : ‖testE1‖ = 1 :=
  norm_const_quatVec_one 1 (by simp [Quaternion.normSq_def'])

theorem norm_testEI : ‖testEI‖ = 1 :=
  norm_const_quatVec_one ⟨0, 1, 0, 0⟩ (by simp [Quaternion.normSq_def'])

theorem norm_testEJ : ‖testEJ‖ = 1 :=
  norm_const_quatVec_one ⟨0, 0, 1, 0⟩ (by simp [Quaternion.normSq_def'])

theorem norm_testEK : ‖testEK‖ = 1 :=
  norm_const_quatVec_one ⟨0, 0, 0, 1⟩ (by simp [Quaternion.normSq_def'])

theorem testE1_ne_zero : testE1 ≠ 0 := ne_zero_of_norm_eq_one norm_testE1

theorem testEI_ne_zero : testEI ≠ 0 := ne_zero_of_norm_eq_one norm_testEI

theorem testEJ_ne_zero : testEJ ≠ 0 := ne_zero_of_norm_eq_one norm_testEJ

theorem testEK_ne_zero : testEK ≠ 0 := ne_zero_of_norm_eq_one norm_testEK

theorem quatInner_testE1_testEI : quatInner testE1 testEI = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testE1_testEJ : quatInner testE1 testEJ = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testE1_testEK : quatInner testE1 testEK = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testEI_testEJ : quatInner testEI testEJ = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testEI_testEK : quatInner testEI testEK = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testEJ_testEK : quatInner testEJ testEK = 0 :=
  quatInner_const_eq_zero (by simp)

theorem quatInner_testEI_testE1 : quatInner testEI testE1 = 0 :=
  (quatInner_symm testEI testE1).trans quatInner_testE1_testEI

theorem quatInner_testEJ_testE1 : quatInner testEJ testE1 = 0 :=
  (quatInner_symm testEJ testE1).trans quatInner_testE1_testEJ

theorem quatInner_testEK_testE1 : quatInner testEK testE1 = 0 :=
  (quatInner_symm testEK testE1).trans quatInner_testE1_testEK

theorem quatInner_testEJ_testEI : quatInner testEJ testEI = 0 :=
  (quatInner_symm testEJ testEI).trans quatInner_testEI_testEJ

theorem quatInner_testEK_testEI : quatInner testEK testEI = 0 :=
  (quatInner_symm testEK testEI).trans quatInner_testEI_testEK

theorem quatInner_testEK_testEJ : quatInner testEK testEJ = 0 :=
  (quatInner_symm testEK testEJ).trans quatInner_testEJ_testEK

end TestBasis

/-! ### Exact Action, Bilinear Supremum, and Jacobiator of the Test Bracket -/

section TestBracketComputations

/-- Exact action $L_{\mathrm{test}}(\mathbf{i}, \mathbf{j}) = -\tfrac{1}{5}\mathbf{k}$. -/
theorem testBracket_testEI_testEJ :
    testBracket testEI testEJ = (-1 / 5 : ℝ) • testEK := by
  ext idx : 1
  fin_cases idx
  ext <;> simp
  norm_num

/-- Exact action $L_{\mathrm{test}}(\mathbf{j}, \mathbf{k}) = -\tfrac{1}{5}\mathbf{i}$. -/
theorem testBracket_testEJ_testEK :
    testBracket testEJ testEK = (-1 / 5 : ℝ) • testEI := by
  ext idx : 1
  fin_cases idx
  ext <;> simp
  norm_num

/-- Exact action $L_{\mathrm{test}}(\mathbf{k}, \mathbf{i}) = -\tfrac{1}{5}\mathbf{j}$. -/
theorem testBracket_testEK_testEI :
    testBracket testEK testEI = (-1 / 5 : ℝ) • testEJ := by
  ext idx : 1
  fin_cases idx
  ext <;> simp
  norm_num

/-- Attainment of the bilinear norm bound at $(\mathbf{i}, \mathbf{j})$:
$\|L_{\mathrm{test}}(\mathbf{i}, \mathbf{j})\| = \tfrac{1}{5}$. -/
theorem norm_testBracket_testEI_testEJ :
    ‖testBracket testEI testEJ‖ = 1 / 5 := by
  rw [testBracket_testEI_testEJ, norm_smul, Real.norm_of_nonpos (by norm_num), norm_testEK]
  norm_num

/-- Exact bilinear operator-norm constant for `testBracket`:
$\sup_{x, y \neq 0} \frac{\|L_{\mathrm{test}}(x, y)\|}{\|x\|\,\|y\|} = \tfrac{1}{5}$. -/
theorem testBracket_bilinear_sup_eq :
    sSup {r : ℝ | ∃ x y : QuatVec (Fin 1),
      x ≠ 0 ∧ y ≠ 0 ∧ r = ‖testBracket x y‖ / (‖x‖ * ‖y‖)} = 1 / 5 := by
  let S : Set ℝ := {r : ℝ | ∃ x y : QuatVec (Fin 1),
    x ≠ 0 ∧ y ≠ 0 ∧ r = ‖testBracket x y‖ / (‖x‖ * ‖y‖)}
  have hmem : (1 / 5 : ℝ) ∈ S :=
    ⟨testEI, testEJ, testEI_ne_zero, testEJ_ne_zero, by
      rw [norm_testBracket_testEI_testEJ, norm_testEI, norm_testEJ]
      norm_num⟩
  have hupper : ∀ r ∈ S, r ≤ 1 / 5 := by
    rintro r ⟨x, y, hx, hy, rfl⟩
    have hpos : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    rw [div_le_iff₀ hpos]
    exact (testBracket_bilinear_bound x y).trans_eq (by ring)
  exact le_antisymm (csSup_le ⟨1 / 5, hmem⟩ hupper) (le_csSup ⟨1 / 5, hupper⟩ hmem)

/-- Vanishing of the Jacobiator on purely imaginary quaternions ($\mathfrak{so}(3)$ subalgebra):
if $\mathrm{Re}(x_0) = \mathrm{Re}(y_0) = \mathrm{Re}(z_0) = 0$, then
$\mathcal{J}(x, y, z) = 0$. -/
theorem testBracket_jacobiator_imaginary_eq_zero {x y z : QuatVec (Fin 1)}
    (hx : (x 0).re = 0) (hy : (y 0).re = 0) (hz : (z 0).re = 0) :
    jacobiator testBracket x y z = 0 := by
  ext idx : 1
  fin_cases idx
  rw [jacobiator_apply]
  ext <;> simp [hx, hy, hz] <;> ring

/-- Vanishing of the Jacobiator on the imaginary basis triple
$(\mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
theorem testBracket_jacobiator_basis_imag :
    jacobiator testBracket testEI testEJ testEK = 0 :=
  testBracket_jacobiator_imaginary_eq_zero rfl rfl rfl

/-- Exact bracket evaluation $L_{\mathrm{test}}(\mathbf{k}, 1 + \mathbf{i}) =
-\tfrac{1}{5}(\mathbf{j} + \mathbf{k})$. -/
theorem testBracket_testEK_one_add_i :
    testBracket testEK (testE1 + testEI) = (-1 / 5 : ℝ) • (testEJ + testEK) := by
  ext idx : 1
  fin_cases idx
  ext <;> simp <;> norm_num

/-- Exact bracket evaluation $L_{\mathrm{test}}(1 + \mathbf{i}, \mathbf{j}) =
\tfrac{1}{5}(\mathbf{j} - \mathbf{k})$. -/
theorem testBracket_one_add_i_testEJ :
    testBracket (testE1 + testEI) testEJ = (1 / 5 : ℝ) • (testEJ - testEK) := by
  ext idx : 1
  fin_cases idx
  ext <;> simp <;> norm_num

/-- Non-zero Jacobiator witness on $(1 + \mathbf{i}, \mathbf{j}, \mathbf{k})$:
$\mathcal{J}(1 + \mathbf{i}, \mathbf{j}, \mathbf{k}) = \tfrac{1}{25}\mathbf{i}$. -/
theorem testBracket_jacobiator_one_add_i :
    jacobiator testBracket (testE1 + testEI) testEJ testEK = (1 / 25 : ℝ) • testEI := by
  ext idx : 1
  fin_cases idx
  rw [jacobiator_apply]
  ext <;> simp
  norm_num

/-- Norm of the Jacobiator at $(1 + \mathbf{i}, \mathbf{j}, \mathbf{k})$:
$\|\mathcal{J}(1 + \mathbf{i}, \mathbf{j}, \mathbf{k})\| = \tfrac{1}{25}$. -/
theorem norm_testBracket_jacobiator_one_add_i :
    ‖jacobiator testBracket (testE1 + testEI) testEJ testEK‖ = 1 / 25 := by
  rw [testBracket_jacobiator_one_add_i, norm_smul, Real.norm_of_nonneg (by norm_num),
    norm_testEI, mul_one]

/-- Attainment of the sharp Jacobiator bound on the unit triple $(1, \mathbf{i}, \mathbf{j})$:
$\mathcal{J}(1, \mathbf{i}, \mathbf{j}) = \tfrac{1}{25}\mathbf{k}$. -/
theorem testBracket_jacobiator_testE1_testEI_testEJ :
    jacobiator testBracket testE1 testEI testEJ = (1 / 25 : ℝ) • testEK := by
  ext idx : 1
  fin_cases idx
  rw [jacobiator_apply]
  ext <;> simp
  norm_num

/-- Norm of the Jacobiator on $(1, \mathbf{i}, \mathbf{j})$:
$\|\mathcal{J}(1, \mathbf{i}, \mathbf{j})\| = \tfrac{1}{25}$. -/
theorem norm_testBracket_jacobiator_testE1_testEI_testEJ :
    ‖jacobiator testBracket testE1 testEI testEJ‖ = 1 / 25 := by
  rw [testBracket_jacobiator_testE1_testEI_testEJ, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_testEK, mul_one]

/-- Exact sharp Jacobiator supremum for `testBracket`:
$6 C_2 = \sup_{x, y, z \neq 0} \frac{\|\mathcal{J}(x, y, z)\|}{\|x\|\,\|y\|\,\|z\|} =
\tfrac{1}{25}$, corresponding to $C_2 = \tfrac{1}{150}$. -/
theorem testBracket_jacobiator_sup_eq :
    sSup {r : ℝ | ∃ x y z : QuatVec (Fin 1),
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ r = ‖jacobiator testBracket x y z‖ / (‖x‖ * ‖y‖ * ‖z‖)} =
      1 / 25 := by
  let S : Set ℝ := {r : ℝ | ∃ x y z : QuatVec (Fin 1),
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ r = ‖jacobiator testBracket x y z‖ / (‖x‖ * ‖y‖ * ‖z‖)}
  have hmem : (1 / 25 : ℝ) ∈ S :=
    ⟨testE1, testEI, testEJ, testE1_ne_zero, testEI_ne_zero, testEJ_ne_zero, by
      rw [norm_testBracket_jacobiator_testE1_testEI_testEJ, norm_testE1, norm_testEI, norm_testEJ]
      norm_num⟩
  have hupper : ∀ r ∈ S, r ≤ 1 / 25 := by
    rintro r ⟨x, y, z, hx, hy, hz, rfl⟩
    have hpos : 0 < ‖x‖ * ‖y‖ * ‖z‖ :=
      mul_pos (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)) (norm_pos_iff.mpr hz)
    rw [div_le_iff₀ hpos]
    exact (testBracket_jacobiator_bound x y z).trans_eq (by ring)
  exact le_antisymm (csSup_le ⟨1 / 25, hmem⟩ hupper) (le_csSup ⟨1 / 25, hupper⟩ hmem)

end TestBracketComputations

/-! ### Admissible Radii, CMC-2 Verification, and Worked Quantitative Constants -/

section AdmissibleConstantsAndCMC

/-- Conservative generic admissible rigidity radius for $(A, C_1, C_2, \varepsilon_0) =
(1/5, 0, 1/150, 1/2)$: $\varepsilon^* = \tfrac{5}{16} = 0.3125$. -/
theorem testEpsStar_eq : epsStar (1 / 5) 0 (1 / 150) (1 / 2) = 5 / 16 := by
  rw [epsStar_zero_C₁ (by norm_num) (by norm_num)]
  norm_num

/-- Antisymmetric admissible rigidity radius for $(A, C_2, \varepsilon_0) =
(1/5, 1/150, 1/2)$: $\varepsilon^*_{\mathrm{anti}} = \tfrac{1}{2} = 0.5$. -/
theorem testEpsStarAnti_eq : epsStarAnti (1 / 5) (1 / 150) (1 / 2) = 1 / 2 := by
  rw [epsStarAnti_def]
  norm_num

/-- Actuator matrix $B = 1 \in \mathbb{H}^{1 \times 1}$ for the one-dimensional test system. -/
def testB : Matrix (Fin 1) (Fin 1) ℍ := 1

@[simp]
theorem testB_def : testB = 1 := rfl

theorem testB_injective_mulVec : Function.Injective testB.mulVec := by
  intro u v huv
  simpa [testB] using huv

theorem phiMat_testB : phiMat testB = 1 := by
  rw [testB_def, phiMat_one]

theorem realPseudoInv_testB : realPseudoInv testB = 1 := by
  rw [realPseudoInv_def, phiMat_testB]
  simp

theorem realProj_testB : realProj testB = 1 := by
  rw [realProj_def, phiMat_testB, realPseudoInv_testB, Matrix.mul_one]

theorem quatProj_testB :
    quatProj testB = ContinuousLinearMap.id ℝ (QuatVec (Fin 1)) := by
  ext x i : 2
  rw [quatProj_apply, realProj_testB, Matrix.one_mulVec, WithLp.toLp_ofLp,
    (phiVec (Fin 1)).symm_apply_apply]
  rfl

theorem testB_surjective_quatVec :
    ∀ v : QuatVec (Fin 1), ∃ u : Fin 1 → ℍ, v = WithLp.toLp 2 (testB *ᵥ u) := by
  intro v
  refine ⟨v.ofLp, ?_⟩
  simp [testB]

/-- Verification of CMC-2 and orthogonal projector identity for $B = 1 \in \mathbb{H}^{1 \times 1}$:
$B$ is full column rank, $\Phi(B) = I$, $\Pi_{\mathrm{Im}(B)} = \mathrm{id}$, $B$ maps onto all of
$\mathbb{H}^1$, and every cochain coboundary $d\omega$ and bilinear correction $\Omega$ lies in
$\mathrm{Im}(B)$. -/
theorem testBracket_cmc_and_projector :
    Function.Injective testB.mulVec ∧
    phiMat testB = 1 ∧
    quatProj testB = ContinuousLinearMap.id ℝ (QuatVec (Fin 1)) ∧
    (∀ v : QuatVec (Fin 1), ∃ u : Fin 1 → ℍ, v = WithLp.toLp 2 (testB *ᵥ u)) ∧
    (∀ (Ω : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)) (x y : QuatVec (Fin 1)),
      ∃ u : Fin 1 → ℍ, Ω x y = WithLp.toLp 2 (testB *ᵥ u)) ∧
    (∀ (ω : QuatVec (Fin 1) → QuatVec (Fin 1) → QuatVec (Fin 1)) (x y z : QuatVec (Fin 1)),
      ∃ u : Fin 1 → ℍ, ceDiff₂ testBracket ω x y z = WithLp.toLp 2 (testB *ᵥ u)) :=
  ⟨testB_injective_mulVec, phiMat_testB, quatProj_testB, testB_surjective_quatVec,
   fun Ω x y ↦ testB_surjective_quatVec (Ω x y),
   fun ω x y z ↦ testB_surjective_quatVec (ceDiff₂ testBracket ω x y z)⟩

/-- Admissibility of the design domain radius $M_0 = \tfrac{1}{10} < \varepsilon^* / \sqrt{2}$. -/
theorem testM0_lt_epsStar_div_sqrt_two :
    (1 / 10 : ℝ) < (5 / 16) / Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hdiv : (5 / 16 : ℝ) / 2 < (5 / 16) / Real.sqrt 2 :=
    div_lt_div_of_pos_left (by norm_num) hsqrt_pos hsqrt_lt
  linarith

/-- Structural non-commutative residual constant $C_{\mathrm{nc}} = 12 C_2 = \tfrac{2}{25}$. -/
theorem testNoncommResidualConst_eq :
    noncommResidualConst (1 / 150) = 2 / 25 := by
  rw [noncommResidualConst_def]
  norm_num

/-- Uniform projected Jacobi defect bound $\bar{\delta}_{\max}(1/10) = \tfrac{1089}{1600000}$. -/
theorem testDeltaBarMax_eq :
    deltaBarMax (1 / 150) (1 / 10) (5 / 16) = 1089 / 1600000 := by
  rw [deltaBarMax_def]
  norm_num

/-- Base trilinear GOSL coefficient $\rho_\delta(1/10) = \tfrac{1617}{160000}$. -/
theorem testRhoDelta_eq :
    rhoDelta (1 / 150) (1 / 10) (5 / 16) = 1617 / 160000 := by
  have h : rhoDelta (1 / 150) (1 / 10) (5 / 16) =
      6 * (1 / 150 : ℝ) * (1 / 10 + 5 / 16) * (3 * (1 / 10) + 5 / 16) := rfl
  rw [h]
  norm_num

/-- Tight quadratic GOSL constant $\rho_\delta^{\mathrm{tight}}(1/10) = \tfrac{1617}{80000}$. -/
theorem testRhoDeltaTight_eq :
    rhoDeltaTight (1 / 150) (1 / 10) (5 / 16) = 1617 / 80000 := by
  have h : rhoDeltaTight (1 / 150) (1 / 10) (5 / 16) =
      2 * rhoDelta (1 / 150) (1 / 10) (5 / 16) := rfl
  rw [h, testRhoDelta_eq]
  norm_num

/-- Tight affine GOSL constant $\ell_\delta^{\mathrm{tight}}(1/10) = \tfrac{1089}{400000}$. -/
theorem testEllDeltaTight_eq :
    ellDeltaTight (1 / 150) (1 / 10) (5 / 16) = 1089 / 400000 := by
  have h : ellDeltaTight (1 / 150) (1 / 10) (5 / 16) =
      4 * deltaBarMax (1 / 150) (1 / 10) (5 / 16) := rfl
  rw [h, testDeltaBarMax_eq]
  norm_num

/-- Time-independent `IsQuasiLieFamily` witness for `testBracket` with $C_2 = \tfrac{1}{150}$. -/
theorem testBracket_isQuasiLieFamily :
    IsQuasiLieFamily (fun x y _ ↦ testBracket x y) (1 / 150) :=
  ⟨by norm_num,
   fun _ ↦ testBracket_bilinear.add_left,
   fun _ ↦ testBracket_bilinear.smul_left,
   fun _ ↦ testBracket_bilinear.add_right,
   fun _ ↦ testBracket_bilinear.smul_right,
   fun _ x y ↦ testBracket_skew y x,
   fun _ _ ↦ testBracket_jacobiator_bound⟩

/-- Concrete GOSL bound for the projected Jacobi defect $\delta(\cdot, t)$ of `testBracket` on
$\overline{B}_{1/10}(0)$ with exact rational constants
$(\rho_\delta^{\mathrm{tight}}, \ell_\delta^{\mathrm{tight}}) =
(\tfrac{1617}{80000}, \tfrac{1089}{400000})$. -/
theorem testBracket_isGOSL_deltaProj {t : ℝ} (ht : 0 ≤ t)
    (ξStar : QuatVec (Fin 1) × ℝ → QuatVec (Fin 1) × QuatVec (Fin 1))
    (hξ_mem : ∀ y, ξStar (y, t) ∈
      Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16) ×ˢ
        Metric.closedBall (0 : QuatVec (Fin 1)) (5 / 16)) :
    IsGOSL (fun x ↦ deltaProj testB (fun a b _ ↦ testBracket a b) ξStar x t)
      (Metric.closedBall (0 : QuatVec (Fin 1)) (1 / 10)) (1617 / 80000) (1089 / 400000) := by
  rw [← testRhoDeltaTight_eq, ← testEllDeltaTight_eq]
  exact isGOSL_deltaProj testB testB_injective_mulVec (fun a b _ ↦ testBracket a b)
    testBracket_isQuasiLieFamily (by norm_num) (by norm_num) le_rfl ht ξStar hξ_mem

end AdmissibleConstantsAndCMC

/-! ### Standalone Verification of Worked System Matrix Properties -/

section WorkedSystemVerification

/-- Feedback gain matrix $K = \tfrac{1}{10} I \in \mathbb{H}^{1 \times 1}$ for the worked
test system. -/
noncomputable def testK : Matrix (Fin 1) (Fin 1) ℍ := (1 / 10 : ℝ) • 1

/-- Closed-loop Hurwitz matrix $A_s = -I \in \mathbb{H}^{1 \times 1}$ for the worked
test system. -/
def testAs : Matrix (Fin 1) (Fin 1) ℍ := (-1 : ℝ) • 1

/-- Lyapunov matrix $P = I \in \mathbb{H}^{1 \times 1}$ for the worked test system. -/
def testP : Matrix (Fin 1) (Fin 1) ℍ := 1

@[simp]
theorem testK_def : testK = (1 / 10 : ℝ) • 1 := rfl

@[simp]
theorem testAs_def : testAs = (-1 : ℝ) • 1 := rfl

@[simp]
theorem testP_def : testP = 1 := rfl

theorem testP_isHermitian : testP.IsHermitian := by
  rw [testP_def]
  exact Matrix.isHermitian_one

theorem testP_quatPosDef : QuatPosDef testP := by
  rw [quatPosDef_def]
  refine ⟨testP_isHermitian, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hdot : (star x ⬝ᵥ (testP *ᵥ x)).re = (x 0).normSq := by
    simp [testP, dotProduct, Quaternion.normSq_def']
    ring
  rw [hdot, Quaternion.normSq_eq_norm_mul_self]
  exact mul_pos (norm_pos_iff.mpr hx0) (norm_pos_iff.mpr hx0)

private lemma testP_eigenvalue_eq_one (i : Fin 4 × Fin 1) :
    (phiMat_isHermitian testP_isHermitian).eigenvalues i = 1 := by
  have hphi : phiMat testP = 1 := by rw [testP_def, phiMat_one]
  have hmul : phiMat testP *ᵥ ((phiMat_isHermitian testP_isHermitian).eigenvectorBasis i).ofLp =
      ((phiMat_isHermitian testP_isHermitian).eigenvectorBasis i).ofLp := by
    simp only [hphi, Matrix.one_mulVec]
  have hdot : ((phiMat_isHermitian testP_isHermitian).eigenvectorBasis i).ofLp ⬝ᵥ
      ((phiMat_isHermitian testP_isHermitian).eigenvectorBasis i).ofLp = 1 := by
    have hn := real_inner_self_eq_norm_sq
      ((phiMat_isHermitian testP_isHermitian).eigenvectorBasis i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      (phiMat_isHermitian testP_isHermitian).eigenvectorBasis.orthonormal.1 i, one_pow] at hn
    exact hn
  rw [(phiMat_isHermitian testP_isHermitian).eigenvalues_eq i, hmul]
  simpa using hdot

theorem testP_lambdaMax : quatLambdaMax testP_isHermitian = 1 := by
  rw [quatLambdaMax_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (testP_eigenvalue_eq_one i).le)
    ((testP_eigenvalue_eq_one (0, 0)).symm.le.trans
      (Finset.le_sup' _ (Finset.mem_univ (0, 0))))

theorem testP_lambdaMin : quatLambdaMin testP_isHermitian = 1 := by
  rw [quatLambdaMin_def]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ (0, 0))).trans (testP_eigenvalue_eq_one (0, 0)).le)
    (Finset.le_inf' _ _ fun i _ ↦ (testP_eigenvalue_eq_one i).ge)

theorem testAs_lyapunov_eq : testP * testAs + testAsᴴ * testP = (-2 : ℝ) • 1 := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  ext <;> simp [testP, testAs]
  norm_num

private lemma quatMulVecCLM_testK_apply (x : QuatVec (Fin 1)) :
    quatMulVecCLM testK x = (1 / 10 : ℝ) • x := by
  ext i : 1
  fin_cases i
  rw [quatMulVecCLM_apply]
  ext <;> simp [testK, Matrix.mulVec, dotProduct]

theorem opNorm_testK : ‖(quatMulVecCLM testK).restrictScalars ℝ‖ = 1 / 10 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖quatMulVecCLM testK x‖ ≤ (1 / 10 : ℝ) * ‖x‖
    rw [quatMulVecCLM_testK_apply x, norm_smul, Real.norm_of_nonneg (by norm_num)]
  · have hle := ((quatMulVecCLM testK).restrictScalars ℝ).le_opNorm testE1
    change ‖quatMulVecCLM testK testE1‖ ≤
      ‖(quatMulVecCLM testK).restrictScalars ℝ‖ * ‖testE1‖ at hle
    rw [quatMulVecCLM_testK_apply testE1, norm_smul, Real.norm_of_nonneg (by norm_num),
      norm_testE1] at hle
    simpa using hle

/-- Strict LMI feasibility and forward-invariance threshold verification for the worked test
system with $\mu_{\mathrm{LMI}} = 1$, $\rho_{\mathrm{eff}} = \rho_\delta^{\mathrm{tight}}(1/10) =
\tfrac{1617}{80000}$, $\mu_Y = \rho_{\mathrm{eff}} / 2$, and $\beta^* = \tfrac{19}{10}$:
$-2 + (\mu_{\mathrm{LMI}}(2\rho_{\mathrm{eff}} + \mu_Y) + (\rho_{\mathrm{eff}} - \mu_Y)) \le
-\beta^*$ and $\kappa_\infty < \beta^* \lambda_{\min}(P^*)$. -/
theorem testSystem_lmi_strict_feasibility :
    let μ_LMI : ℝ := 1
    let ρ_eff : ℝ := rhoDeltaTight (1 / 150) (1 / 10) (5 / 16)
    let μ_Y : ℝ := ρ_eff / 2
    let β_star : ℝ := 19 / 10
    0 < β_star ∧
      -2 + (μ_LMI * (2 * ρ_eff + μ_Y) + (ρ_eff - μ_Y)) ≤ -β_star ∧
      (1 ^ 2 * (noncommResidualConst (1 / 150) *
        epsStar (1 / 5) 0 (1 / 150) (1 / 2) ^ 2) ^ 2) / (ρ_eff - μ_Y) +
        (1 * (24 * (1 / 150) * epsStar (1 / 5) 0 (1 / 150) (1 / 2) ^ 2) ^ 2) / μ_Y <
        β_star * quatLambdaMin testP_isHermitian := by
  dsimp only
  rw [testRhoDeltaTight_eq, testNoncommResidualConst_eq, testEpsStar_eq, testP_lambdaMin]
  norm_num

/-- Exact rational form of the LMI and forward-invariance threshold inequalities for the worked
test system. -/
theorem testSystem_lmi_strict_feasibility_rat :
    let μ_LMI : ℝ := 1
    let ρ_eff : ℝ := 1617 / 80000
    let μ_Y : ℝ := ρ_eff / 2
    let β_star : ℝ := 19 / 10
    0 < β_star ∧
      -2 + (μ_LMI * (2 * ρ_eff + μ_Y) + (ρ_eff - μ_Y)) ≤ -β_star ∧
      (1 ^ 2 * ((2 / 25 : ℝ) * (5 / 16) ^ 2) ^ 2) / (ρ_eff - μ_Y) +
        (1 * (24 * (1 / 150 : ℝ) * (5 / 16) ^ 2) ^ 2) / μ_Y < β_star * 1 := by
  norm_num

end WorkedSystemVerification

end Papers.arxiv_2605_28385
