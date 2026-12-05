module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jarek Liesen, Jörg Liesen,
   Petr Tichý, "On the cyclic limiting behavior of the restarted Arnoldi algorithm for real
   symmetric matrices with restart length $s=2$", arXiv:2610.16492,
   https://arxiv.org/abs/2610.16492. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16492.ExteriorDecay

/-!
# Rayleigh Quotient, Lanczos-Type Cubic Polynomial, and Cubic Coefficient Bound

Develops the first half of the Rayleigh-quotient convergence analysis in Section 5
(`\label{sec:S4}`) up through Lemma 5.2 (`\label{lem1}`) of *On the cyclic limiting behavior of
the restarted Arnoldi algorithm for real symmetric matrices with restart length $s = 2$*
(`arnoldi_s2_new.tex`):

1. **Rayleigh quotient, cubic residual coefficient, and Gram determinant** (`rayleighQuotient`,
   `cubicResidualCoeff`, `krylovGramDet4`): definitions, bounds, continuity, and nonnegativity.
2. **Lanczos-type cubic auxiliary polynomial** (`lanczosSystemPoly`, `lanczosCubicPoly`,
   `krylovPolyInner_lanczosCubicPoly_eq_zero`, `lanczosRemainder_eq_lanczosSystemPoly`):
   constructs $f_k(z) = z^3 + c_k z^2 + b_k z + a_k$ orthogonal to $1, p_k, z p_k$ under
   $\langle \cdot, \cdot \rangle_k$ and identifies the quadratic remainder
   $g_k = r_k - \Pi_S - \alpha_k f_k$ of norm $O(\varepsilon_k)$.
3. **Lemma 5.2** (`abs_cubicResidualCoeff_sub_le`): proves
   $|\alpha_{k+1} - \alpha_k| \le C(\alpha_k^2 + \vartheta^k)$ for all sufficiently large $k$.

## Main declarations

- `Papers.«arxiv-2610.16492».rayleighQuotient`, `Papers.«arxiv-2610.16492».rayleighQuotient_def`,
  `Papers.«arxiv-2610.16492».rayleighQuotient_eq_krylovPolyInner`,
  `Papers.«arxiv-2610.16492».abs_rayleighQuotient_le_opNorm`,
  `Papers.«arxiv-2610.16492».continuous_rayleighQuotient`.
- `Papers.«arxiv-2610.16492».cubicResidualCoeff`,
  `Papers.«arxiv-2610.16492».cubicResidualCoeff_def`,
  `Papers.«arxiv-2610.16492».tendsto_cubicResidualCoeff_zero`.
- `Papers.«arxiv-2610.16492».krylovGramDet4`, `Papers.«arxiv-2610.16492».krylovGramDet4_def`,
  `Papers.«arxiv-2610.16492».krylovGramDet4_nonneg`,
  `Papers.«arxiv-2610.16492».exists_krylovGramDet4_bound`.
- `Papers.«arxiv-2610.16492».lanczosSystemPoly`,
  `Papers.«arxiv-2610.16492».lanczosSystemPoly_mem_degreeLE_two`,
  `Papers.«arxiv-2610.16492».lanczosCubicPoly`, `Papers.«arxiv-2610.16492».lanczosCubicPoly_monic`,
  `Papers.«arxiv-2610.16492».lanczosCubicPoly_natDegree`,
  `Papers.«arxiv-2610.16492».krylovPolyInner_lanczosCubicPoly_eq_zero`,
  `Papers.«arxiv-2610.16492».lanczosRemainder_eq_lanczosSystemPoly`,
  `Papers.«arxiv-2610.16492».exists_polyNorm3_lanczosRemainder_le`.
- `Papers.«arxiv-2610.16492».abs_cubicResidualCoeff_sub_le`.

## Source correspondence

- `arnoldi_s2_new.tex`, Section `\label{sec:S4}`:
  - `\eqref{eqn:RQ}`: `rayleighQuotient`, `rayleighQuotient_def`,
    `rayleighQuotient_eq_krylovPolyInner`, `abs_rayleighQuotient_le_opNorm`,
    `continuous_rayleighQuotient`.
  - Cubic residual coefficient $\alpha_k := [z^3](q_k - Q_*)$: `cubicResidualCoeff`,
    `cubicResidualCoeff_def`, `tendsto_cubicResidualCoeff_zero`.
  - `\eqref{eqn:gram-det}`: `krylovGramDet4`, `krylovGramDet4_def`, `krylovGramDet4_nonneg`,
    `exists_krylovGramDet4_bound`.
  - `\label{lem1}` (`\eqref{eq:lanczos-alpha}`, `\eqref{eq:lanczos-cubic}`,
    `\eqref{eq:lanczos-energy-bound}`): `lanczosSystemPoly`, `lanczosCubicPoly`,
    `krylovPolyInner_lanczosCubicPoly_eq_zero`, `lanczosRemainder_eq_lanczosSystemPoly`,
    `exists_polyNorm3_lanczosRemainder_le`, `abs_cubicResidualCoeff_sub_le`.
-/

public section

namespace Papers.arxiv_2610_16492

open Filter Matrix Polynomial Topology
open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Rayleigh Quotient, Cubic Residual Coefficient, and Gram Determinant -/

section BasicQuantities
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Rayleigh quotient $\rho(v) = \langle A v, v \rangle$ (`\eqref{eqn:RQ}`). -/
noncomputable def rayleighQuotient (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) : ℝ :=
  ⟪A.toEuclideanLin v, v⟫_ℝ

/-- Definitional expansion of `Papers.«arxiv-2610.16492».rayleighQuotient`. -/
theorem rayleighQuotient_def (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    rayleighQuotient A v = ⟪A.toEuclideanLin v, v⟫_ℝ := by rfl

/-- The Rayleigh quotient coincides with $\langle z, 1 \rangle_{A,v}$. -/
theorem rayleighQuotient_eq_krylovPolyInner (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    rayleighQuotient A v = A.krylovPolyInner v Polynomial.X 1 := by
  simp [rayleighQuotient_def, Matrix.krylovPolyInner_def]

private lemma krylovPolyInner_self_real (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) (f : ℝ[X]) :
    A.krylovPolyInner v f f = ‖aeval A.toEuclideanLin f v‖ ^ 2 := by
  rw [Matrix.krylovPolyInner_def, real_inner_self_eq_norm_sq]

/-- For unit vectors `‖v‖ = 1`, `|rayleighQuotient A v| ≤ ‖A‖`. -/
theorem abs_rayleighQuotient_le_opNorm (A : Matrix I I ℝ) {v : EuclideanSpace ℝ I}
    (hv : ‖v‖ = 1) : |rayleighQuotient A v| ≤ ‖A‖ := by
  rw [rayleighQuotient_def]
  have hAv : ‖A.toEuclideanLin v‖ ≤ ‖A‖ := by
    simpa [toEuclideanLin, toLpLin_apply, hv] using A.l2_opNorm_mulVec v
  calc
    |⟪A.toEuclideanLin v, v⟫_ℝ| ≤ ‖A.toEuclideanLin v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * 1 := mul_le_mul hAv hv.le (norm_nonneg v) (norm_nonneg A)
    _ = ‖A‖ := mul_one _

/-- The Rayleigh quotient `v ↦ rayleighQuotient A v` is continuous. -/
@[fun_prop] theorem continuous_rayleighQuotient (A : Matrix I I ℝ) :
    Continuous (rayleighQuotient A) :=
  (LinearMap.continuous_of_finiteDimensional A.toEuclideanLin).inner continuous_id

/-- The cubic residual coefficient $\alpha_k = [z^3](p_{k+1} p_k - Q_*)$. -/
noncomputable def cubicResidualCoeff (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (QStar : ℝ[X]) (k : ℕ) : ℝ :=
  (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).coeff 3

/-- Definitional expansion of `Papers.«arxiv-2610.16492».cubicResidualCoeff`. -/
theorem cubicResidualCoeff_def (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (QStar : ℝ[X]) (k : ℕ) :
    cubicResidualCoeff A v₀ QStar k =
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar).coeff 3 := by
  rfl

/-- Since $q_k \to Q_*$ in `polyNorm3`, the cubic coefficient $\alpha_k \to 0$. -/
theorem tendsto_cubicResidualCoeff_zero (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    {QStar : ℝ[X]}
    (hQ : Tendsto (fun k ↦ polyNorm3
      (A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k - QStar))
      atTop (𝓝 0)) :
    Tendsto (cubicResidualCoeff A v₀ QStar) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hQ)
  rw [Real.norm_eq_abs, cubicResidualCoeff_def]
  exact abs_coeff_le_polyNorm3 (by decide : (3 : ℕ) < 4)

/-- The $4 \times 4$ Krylov Gram determinant $\Delta(A, v) = \det G_4(A, v)$
(`\eqref{eqn:gram-det}`). -/
noncomputable def krylovGramDet4 (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) : ℝ :=
  (A.krylovGram 4 v).det

/-- Definitional expansion of `Papers.«arxiv-2610.16492».krylovGramDet4`. -/
theorem krylovGramDet4_def (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    krylovGramDet4 A v = (A.krylovGram 4 v).det := by rfl

/-- `krylovGramDet4 A v` is always nonnegative because `A.krylovGram 4 v` is positive
semidefinite. -/
theorem krylovGramDet4_nonneg (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    0 ≤ krylovGramDet4 A v :=
  (A.posSemidef_krylovGram 4 v).det_nonneg

/-- Uniform upper bound for `krylovGramDet4 A v` on the unit sphere when nonempty. -/
theorem exists_krylovGramDet4_bound (A : Matrix I I ℝ) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1) :
    ∃ C > 0, ∀ v : EuclideanSpace ℝ I, ‖v‖ = 1 → krylovGramDet4 A v ≤ C := by
  have hcont : Continuous (krylovGramDet4 A) :=
    (A.continuous_krylovGram 4).matrix_det
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ I) 1).Nonempty :=
    ⟨v₀, by rw [Metric.mem_sphere, dist_zero_right, hv₀_norm]⟩
  obtain ⟨v_max, -, hv_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).exists_isMaxOn hne hcont.continuousOn
  refine ⟨1 + |krylovGramDet4 A v_max|, by positivity, fun v hv ↦ ?_⟩
  have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hv]
  have hle : krylovGramDet4 A v ≤ krylovGramDet4 A v_max := hv_max hv_mem
  linarith [le_abs_self (krylovGramDet4 A v_max)]

end BasicQuantities

/-! ### 2. Lanczos-Type Cubic Auxiliary Polynomial and Lemma 5.2 -/

section LanczosCubicAndLemmas
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Orthogonality-induced identity $\langle z^2, p_k \rangle_k = H_k$. -/
theorem krylovPolyInner_X_sq_restartedArnoldiPoly_eq {A : Matrix I I ℝ} (hA : A.IsSymm)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 2)
      (A.restartedArnoldiPoly 2 v₀ k) = A.restartedArnoldiResidualSq 2 v₀ k := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  have hdiff : Polynomial.X ^ 2 - A.arnoldiPoly 2 vk ∈ Polynomial.degreeLT ℝ 2 := by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : Polynomial.X ^ 2 - A.arnoldiPoly 2 vk = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 2
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle : (Polynomial.X ^ 2 - A.arnoldiPoly 2 vk).natDegree ≤ 2 :=
        Polynomial.natDegree_sub_le_of_le (Polynomial.natDegree_X_pow_le 2)
          (A.arnoldiPoly_natDegree 2 vk).le
      have hne2 : (Polynomial.X ^ 2 - A.arnoldiPoly 2 vk).natDegree ≠ 2 := fun h2 ↦ by
        have hc2 := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, h2, Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hc2
        have hpk2 : (A.arnoldiPoly 2 vk).coeff 2 = 1 := by
          have hlc := (A.arnoldiPoly_monic 2 vk).leadingCoeff
          rwa [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree 2 vk] at hlc
        simp [hpk2] at hc2
      exact Nat.cast_lt.mpr (lt_of_le_of_ne hle hne2)
  have horth : A.krylovPolyInner vk pk (Polynomial.X ^ 2 - pk) = 0 := by
    dsimp only [pk]; rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk hdiff
  have hpp : A.krylovPolyInner vk pk pk = A.restartedArnoldiResidualSq 2 v₀ k := by
    dsimp only [pk, vk]; rw [restartedArnoldiResidualSq_eq_krylovPolyInner]
  change A.krylovPolyInner vk (Polynomial.X ^ 2) pk = A.restartedArnoldiResidualSq 2 v₀ k
  rw [show Polynomial.X ^ 2 = pk + (Polynomial.X ^ 2 - pk) by ring,
    krylovPolyInner_add_left, hAh.krylovPolyInner_symm vk (Polynomial.X ^ 2 - pk) pk,
    horth, hpp, add_zero]

/-- Explicit back-substitution solution $h(z) = c z^2 + b z + a$ to the $3 \times 3$ Lanczos
orthogonality system $\langle h, 1 \rangle_k = y_1$, $\langle h, p_k \rangle_k = y_2$,
$\langle h, z p_k \rangle_k = y_3$. -/
noncomputable def lanczosSystemPoly (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) (y₁ y₂ y₃ : ℝ) : ℝ[X] :=
  let Hk := A.restartedArnoldiResidualSq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let c := y₂ / Hk
  let b := (y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3) pk * c) / Hk
  let a := y₁ - rayleighQuotient A vk * b - A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c
  Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a

/-- `lanczosSystemPoly` has degree at most $2$. -/
theorem lanczosSystemPoly_mem_degreeLE_two (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) (y₁ y₂ y₃ : ℝ) :
    lanczosSystemPoly A v₀ k y₁ y₂ y₃ ∈ Polynomial.degreeLE ℝ 2 := by
  dsimp only [lanczosSystemPoly]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Polynomial.mem_degreeLE.mpr
      ((Polynomial.degree_C_mul_X_pow_le 2 _).trans (by norm_num))
  · exact Polynomial.mem_degreeLE.mpr
      ((Polynomial.degree_C_mul_X_le _).trans (by norm_num))
  · exact Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by norm_num))

private lemma krylovPolyInner_lanczosSystemPoly {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) (y₁ y₂ y₃ : ℝ) :
    let vk := A.restartedArnoldiSeq 2 v₀ k
    let pk := A.restartedArnoldiPoly 2 v₀ k
    let h := lanczosSystemPoly A v₀ k y₁ y₂ y₃
    A.krylovPolyInner vk h 1 = y₁ ∧
      A.krylovPolyInner vk h pk = y₂ ∧
      A.krylovPolyInner vk h (Polynomial.X * pk) = y₃ := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let Hk := A.restartedArnoldiResidualSq 2 v₀ k
  let vk := A.restartedArnoldiSeq 2 v₀ k
  have hHk_pos : 0 < Hk := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
  have hHk_ne : Hk ≠ 0 := hHk_pos.ne'
  have hvk_norm : ‖vk‖ = 1 :=
    hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
  have h11 : A.krylovPolyInner vk 1 1 = 1 := by
    rw [krylovPolyInner_self_real]; simp [hvk_norm]
  have hp1 : A.krylovPolyInner vk (A.restartedArnoldiPoly 2 v₀ k) 1 = 0 := by
    rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk (Polynomial.mem_degreeLT.mpr (by simp))
  have hpX : A.krylovPolyInner vk (A.restartedArnoldiPoly 2 v₀ k) Polynomial.X = 0 := by
    rw [restartedArnoldiPoly_def]
    exact A.arnoldiPoly_orthog_degreeLT 2 vk
      (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
  have h1p : A.krylovPolyInner vk 1 (A.restartedArnoldiPoly 2 v₀ k) = 0 := by
    rw [hAh.krylovPolyInner_symm, hp1]
  have hXp : A.krylovPolyInner vk Polynomial.X (A.restartedArnoldiPoly 2 v₀ k) = 0 := by
    rw [hAh.krylovPolyInner_symm, hpX]
  have h1Xp : A.krylovPolyInner vk 1 (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k) = 0 := by
    rw [hAh.krylovPolyInner_mul_right, one_mul, hXp]
  have hX2p := krylovPolyInner_X_sq_restartedArnoldiPoly_eq hA v₀ k
  have hXXp : A.krylovPolyInner vk Polynomial.X
      (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k) = Hk := by
    rw [hAh.krylovPolyInner_mul_right, ← sq]; exact hX2p
  have hX2Xp : A.krylovPolyInner vk (Polynomial.X ^ 2)
      (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k) =
      A.krylovPolyInner vk (Polynomial.X ^ 3) (A.restartedArnoldiPoly 2 v₀ k) := by
    rw [hAh.krylovPolyInner_mul_right,
      show Polynomial.X ^ 2 * Polynomial.X = Polynomial.X ^ 3 by ring]
  let c := y₂ / Hk
  let b := (y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3) (A.restartedArnoldiPoly 2 v₀ k) * c) / Hk
  let a := y₁ - rayleighQuotient A vk * b - A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c
  change A.krylovPolyInner vk
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a) 1 = y₁ ∧
    A.krylovPolyInner vk
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a)
      (A.restartedArnoldiPoly 2 v₀ k) = y₂ ∧
    A.krylovPolyInner vk
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C a)
      (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k) = y₃
  refine ⟨?_, ?_, ?_⟩
  · simp only [krylovPolyInner_add_left, ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left,
      star_trivial]
    rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
      star_trivial, h11, ← rayleighQuotient_eq_krylovPolyInner]
    dsimp only [a]; ring
  · simp only [krylovPolyInner_add_left, ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left,
      star_trivial]
    rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
      star_trivial, h1p, hXp, hX2p]
    dsimp only [c]; rw [div_mul_cancel₀ y₂ hHk_ne]; ring
  · simp only [krylovPolyInner_add_left, ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left,
      star_trivial]
    rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
      star_trivial, h1Xp, hXXp, hX2Xp]
    dsimp only [b]; rw [div_mul_cancel₀ _ hHk_ne]; ring

private lemma polyNorm3_lanczosSystemPoly_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    ∃ C > 0, ∀ (k : ℕ) (y₁ y₂ y₃ : ℝ),
      polyNorm3 (lanczosSystemPoly A v₀ k y₁ y₂ y₃) ≤ C * (|y₁| + |y₂| + |y₃|) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let Hk0 := A.restartedArnoldiResidualSq 2 v₀ 0
  have hH0_pos : 0 < Hk0 := hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade 0
  have hH_ge : ∀ k, Hk0 ≤ A.restartedArnoldiResidualSq 2 v₀ k := fun k ↦
    hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade (Nat.zero_le k)
  obtain ⟨C_p, hC_p_pos, _, _, hC_p, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade
      (hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade).choose_spec.2.1
  let Op : ℝ := 1 + ‖A‖
  have hOp_ge_one : 1 ≤ Op := le_add_of_nonneg_right (norm_nonneg _)
  have hOp_pow_ge : ∀ m : ℕ, ‖A‖ ^ m ≤ Op ^ m := fun m ↦
    pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [Op]; linarith) m
  have hlin_pow : ∀ (m : ℕ) (w : EuclideanSpace ℝ I),
      ‖(A.toEuclideanLin ^ m) w‖ ≤ ‖A‖ ^ m * ‖w‖ := fun m ↦ by
    induction m with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, pow_succ']
      have h1 : ‖A.toEuclideanLin ((A.toEuclideanLin ^ m) w)‖ ≤
          ‖A‖ * ‖(A.toEuclideanLin ^ m) w‖ := by
        simpa [toEuclideanLin, toLpLin_apply] using
          A.l2_opNorm_mulVec ((A.toEuclideanLin ^ m) w)
      exact h1.trans ((mul_le_mul_of_nonneg_left (ih w) (norm_nonneg A)).trans_eq (by ring))
  have hinner_pow : ∀ (k m n : ℕ),
      |A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ m) (Polynomial.X ^ n)| ≤
        Op ^ (m + n) := fun k m n ↦ by
    have hvk := hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
    rw [krylovPolyInner_def, aeval_X_pow, aeval_X_pow]
    calc
      |⟪(A.toEuclideanLin ^ m) (A.restartedArnoldiSeq 2 v₀ k),
          (A.toEuclideanLin ^ n) (A.restartedArnoldiSeq 2 v₀ k)⟫_ℝ|
          ≤ ‖(A.toEuclideanLin ^ m) (A.restartedArnoldiSeq 2 v₀ k)‖ *
              ‖(A.toEuclideanLin ^ n) (A.restartedArnoldiSeq 2 v₀ k)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖A‖ ^ m * 1) * (‖A‖ ^ n * 1) :=
          mul_le_mul
            (by simpa [hvk] using hlin_pow m (A.restartedArnoldiSeq 2 v₀ k))
            (by simpa [hvk] using hlin_pow n (A.restartedArnoldiSeq 2 v₀ k))
            (norm_nonneg _) (by positivity)
      _ ≤ Op ^ m * Op ^ n := mul_le_mul (by simpa using hOp_pow_ge m)
          (by simpa using hOp_pow_ge n) (by positivity) (by positivity)
      _ = Op ^ (m + n) := (pow_add Op m n).symm
  have hX3p_bdd : ∀ k,
      |A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
        (A.restartedArnoldiPoly 2 v₀ k)| ≤ 4 * C_p * Op ^ 6 := fun k ↦ by
    let pk := A.restartedArnoldiPoly 2 v₀ k
    let vk := A.restartedArnoldiSeq 2 v₀ k
    have hpk_deg : pk.natDegree ≤ 3 := by
      dsimp only [pk]; rw [restartedArnoldiPoly_def, A.arnoldiPoly_natDegree]; omega
    have hpk_sum : pk = ∑ j : Fin 4, Polynomial.C (pk.coeff (j : ℕ)) * Polynomial.X ^ (j : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ Polynomial.C (pk.coeff j) * Polynomial.X ^ j)]
      simp only [Polynomial.C_mul_X_pow_eq_monomial]
      exact Polynomial.as_sum_range' pk 4 (by omega)
    have hlin : A.krylovPolyInner vk (Polynomial.X ^ 3) pk =
        ∑ j : Fin 4, pk.coeff (j : ℕ) *
          A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X ^ (j : ℕ)) := by
      conv_lhs => rw [hpk_sum]
      simp [Matrix.krylovPolyInner_def, map_sum, inner_sum, inner_smul_right]
    rw [hlin]
    calc
      |∑ j : Fin 4, pk.coeff (j : ℕ) *
          A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X ^ (j : ℕ))|
          ≤ ∑ j : Fin 4, |pk.coeff (j : ℕ)| *
              |A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X ^ (j : ℕ))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ j : Fin 4, C_p * Op ^ 6 := Finset.sum_le_sum fun j _ ↦ by
          refine mul_le_mul ((abs_coeff_le_polyNorm3 j.isLt).trans (hC_p k))
            ((hinner_pow k 3 j).trans (pow_le_pow_right₀ hOp_ge_one (by omega)))
            (abs_nonneg _) hC_p_pos.le
      _ = 4 * C_p * Op ^ 6 := by simp; ring
  let M_p := 4 * C_p * Op ^ 6
  let B_c := 1 / Hk0
  let B_b := (1 + M_p * B_c) / Hk0
  let B_a := 1 + Op * B_b + Op ^ 2 * B_c
  refine ⟨B_a + B_b + B_c, by positivity, fun k y₁ y₂ y₃ ↦ ?_⟩
  let Hk := A.restartedArnoldiResidualSq 2 v₀ k
  let vk := A.restartedArnoldiSeq 2 v₀ k
  have hHk_pos : 0 < Hk := hH0_pos.trans_le (hH_ge k)
  let c := y₂ / Hk
  let b := (y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3) (A.restartedArnoldiPoly 2 v₀ k) * c) / Hk
  let a := y₁ - rayleighQuotient A vk * b - A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c
  let S_y := |y₁| + |y₂| + |y₃|
  have hSy_nn : 0 ≤ S_y := by positivity
  have hc_le : |c| ≤ B_c * S_y := by
    rw [abs_div, abs_of_pos hHk_pos]
    calc
      |y₂| / Hk ≤ S_y / Hk0 :=
        div_le_div₀ hSy_nn (by dsimp only [S_y]; linarith [abs_nonneg y₁, abs_nonneg y₃])
          hH0_pos (hH_ge k)
      _ = B_c * S_y := by dsimp only [B_c]; ring
  have hrho_le : |rayleighQuotient A vk| ≤ Op := by
    have hvk := hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k
    exact (abs_rayleighQuotient_le_opNorm A hvk).trans (by dsimp only [Op]; linarith)
  have hX21_le : |A.krylovPolyInner vk (Polynomial.X ^ 2) 1| ≤ Op ^ 2 := by
    simpa using hinner_pow k 2 0
  have hb_le : |b| ≤ B_b * S_y := by
    rw [abs_div, abs_of_pos hHk_pos]
    have hnum : |y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3)
        (A.restartedArnoldiPoly 2 v₀ k) * c| ≤ (1 + M_p * B_c) * S_y := by
      calc
        |y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3) (A.restartedArnoldiPoly 2 v₀ k) * c|
            ≤ |y₃| + |A.krylovPolyInner vk (Polynomial.X ^ 3)
                (A.restartedArnoldiPoly 2 v₀ k)| * |c| := by
              rw [← abs_mul]; exact abs_sub _ _
        _ ≤ S_y + M_p * (B_c * S_y) := by
              refine add_le_add (by dsimp only [S_y]; linarith [abs_nonneg y₁, abs_nonneg y₂]) ?_
              exact mul_le_mul (hX3p_bdd k) hc_le (abs_nonneg _) (by positivity)
        _ = (1 + M_p * B_c) * S_y := by ring
    calc
      |y₃ - A.krylovPolyInner vk (Polynomial.X ^ 3) (A.restartedArnoldiPoly 2 v₀ k) * c| / Hk
          ≤ ((1 + M_p * B_c) * S_y) / Hk0 :=
        div_le_div₀ (by positivity) hnum hH0_pos (hH_ge k)
      _ = B_b * S_y := by dsimp only [B_b]; ring
  have ha_le : |a| ≤ B_a * S_y := by
    calc
      |a| ≤ |y₁| + |rayleighQuotient A vk| * |b| +
              |A.krylovPolyInner vk (Polynomial.X ^ 2) 1| * |c| := by
            dsimp only [a]
            calc
              |y₁ - rayleighQuotient A vk * b - A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c|
                  ≤ |y₁ - rayleighQuotient A vk * b| +
                      |A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c| := abs_sub _ _
              _ ≤ |y₁| + |rayleighQuotient A vk * b| +
                    |A.krylovPolyInner vk (Polynomial.X ^ 2) 1 * c| := by
                  linarith [abs_sub y₁ (rayleighQuotient A vk * b)]
              _ = |y₁| + |rayleighQuotient A vk| * |b| +
                    |A.krylovPolyInner vk (Polynomial.X ^ 2) 1| * |c| := by
                  rw [abs_mul, abs_mul]
      _ ≤ S_y + Op * (B_b * S_y) + Op ^ 2 * (B_c * S_y) := by
            refine add_le_add (add_le_add
              (by dsimp only [S_y]; linarith [abs_nonneg y₂, abs_nonneg y₃])
              (mul_le_mul hrho_le hb_le (abs_nonneg _) (by positivity)))
              (mul_le_mul hX21_le hc_le (abs_nonneg _) (by positivity))
      _ = B_a * S_y := by dsimp only [B_a]; ring
  have hnorm_le : polyNorm3 (lanczosSystemPoly A v₀ k y₁ y₂ y₃) ≤ |c| + |b| + |a| := by
    let h := lanczosSystemPoly A v₀ k y₁ y₂ y₃
    have hc_eq : h.coeff 2 = c := by simp [h, lanczosSystemPoly]; rfl
    have hb_eq : h.coeff 1 = b := by simp [h, lanczosSystemPoly]; rfl
    have ha_eq : h.coeff 0 = a := by simp [h, lanczosSystemPoly]; rfl
    have h3_eq : h.coeff 3 = 0 := by simp [h, lanczosSystemPoly]
    have hsq : polyNorm3 h ^ 2 ≤ (|c| + |b| + |a|) ^ 2 := by
      rw [polyNorm3_sq, Fin.sum_univ_four]
      change h.coeff 0 ^ 2 + h.coeff 1 ^ 2 + h.coeff 2 ^ 2 + h.coeff 3 ^ 2 ≤ _
      rw [ha_eq, hb_eq, hc_eq, h3_eq]
      nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, sq_abs a, sq_abs b, sq_abs c]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  linarith

/-- The monic cubic polynomial $f_k(z) = z^3 + c_k z^2 + b_k z + a_k$ (`\eqref{eq:lanczos-cubic}`)
satisfying
$\langle f_k, 1 \rangle_k = \langle f_k, p_k \rangle_k = \langle f_k, z p_k \rangle_k = 0$. -/
noncomputable def lanczosCubicPoly (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I)
    (k : ℕ) : ℝ[X] :=
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  Polynomial.X ^ 3 + lanczosSystemPoly A v₀ k
    (-A.krylovPolyInner vk (Polynomial.X ^ 3) 1)
    (-A.krylovPolyInner vk (Polynomial.X ^ 3) pk)
    (-A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X * pk))

/-- `lanczosCubicPoly A v₀ k` is monic. -/
theorem lanczosCubicPoly_monic (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosCubicPoly A v₀ k).Monic := by
  dsimp only [lanczosCubicPoly]
  have hdeg : (lanczosSystemPoly A v₀ k
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3) 1)
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
        (A.restartedArnoldiPoly 2 v₀ k))
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
        (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k))).degree <
      (Polynomial.X ^ 3 : ℝ[X]).degree :=
    (Polynomial.mem_degreeLE.mp (lanczosSystemPoly_mem_degreeLE_two A v₀ k _ _ _)).trans_lt
      (by rw [Polynomial.degree_X_pow]; norm_num)
  exact (Polynomial.monic_X_pow 3).add_of_left hdeg

/-- `lanczosCubicPoly A v₀ k` has `natDegree` equal to `3`. -/
theorem lanczosCubicPoly_natDegree (A : Matrix I I ℝ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (lanczosCubicPoly A v₀ k).natDegree = 3 := by
  dsimp only [lanczosCubicPoly]
  have hdeg : (lanczosSystemPoly A v₀ k
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3) 1)
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
        (A.restartedArnoldiPoly 2 v₀ k))
      (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
        (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k))).degree <
      (Polynomial.X ^ 3 : ℝ[X]).degree :=
    (Polynomial.mem_degreeLE.mp (lanczosSystemPoly_mem_degreeLE_two A v₀ k _ _ _)).trans_lt
      (by rw [Polynomial.degree_X_pow]; norm_num)
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

/-- Defining orthogonality conditions `\eqref{eq:lanczos-cubic}` for `lanczosCubicPoly`:
$\langle f_k, 1 \rangle_k = \langle f_k, p_k \rangle_k = \langle f_k, z p_k \rangle_k = 0$. -/
theorem krylovPolyInner_lanczosCubicPoly_eq_zero {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (k : ℕ) :
    let vk := A.restartedArnoldiSeq 2 v₀ k
    let pk := A.restartedArnoldiPoly 2 v₀ k
    let fk := lanczosCubicPoly A v₀ k
    A.krylovPolyInner vk fk 1 = 0 ∧
      A.krylovPolyInner vk fk pk = 0 ∧
      A.krylovPolyInner vk fk (Polynomial.X * pk) = 0 := by
  obtain ⟨h1, h2, h3⟩ := krylovPolyInner_lanczosSystemPoly hA hv₀_norm hv₀_grade k
    (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3) 1)
    (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
      (A.restartedArnoldiPoly 2 v₀ k))
    (-A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) (Polynomial.X ^ 3)
      (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k))
  dsimp only [lanczosCubicPoly]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [krylovPolyInner_add_left]
  · linarith
  · linarith
  · linarith

private lemma exists_polyNorm3_lanczosCubicPoly_bound {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀) :
    ∃ C > 0, ∀ k : ℕ, polyNorm3 (lanczosCubicPoly A v₀ k) ≤ C := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨C_sys, hC_sys_pos, hC_sys⟩ := polyNorm3_lanczosSystemPoly_le hA hv₀_norm hv₀_grade
  obtain ⟨C_up, hC_up_pos, hC_up⟩ := exists_krylovPolyInner_self_le_polyNorm3_sq hA
  obtain ⟨C_p, hC_p_pos, _, _, hC_p, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade
      (hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade).choose_spec.2.1
  have hX3_mem : (Polynomial.X ^ 3 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3 :=
    Polynomial.mem_degreeLE.mpr (by rw [Polynomial.degree_X_pow]; norm_num)
  have hX3_norm : polyNorm3 (Polynomial.X ^ 3) = 1 := by
    rw [← Real.sqrt_sq (polyNorm3_nonneg _), polyNorm3_sq, Fin.sum_univ_four]; simp
  have h1_mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3 :=
    Polynomial.mem_degreeLE.mpr (by simp)
  have h1_norm : polyNorm3 (1 : ℝ[X]) = 1 := by
    rw [← Real.sqrt_sq (polyNorm3_nonneg _), polyNorm3_sq, Fin.sum_univ_four]
    simp [Polynomial.coeff_one]
  have hXpk_bound : ∀ k, polyNorm3 (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k) ≤ C_p :=
    fun k ↦ by
    let pk := A.restartedArnoldiPoly 2 v₀ k
    have hpk2 : pk.coeff 3 = 0 := by
      dsimp only [pk]; rw [restartedArnoldiPoly_def]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.arnoldiPoly_natDegree]; omega)
    have hsq : polyNorm3 (Polynomial.X * pk) ^ 2 ≤ polyNorm3 pk ^ 2 := by
      rw [polyNorm3_sq, polyNorm3_sq, Fin.sum_univ_four, Fin.sum_univ_four]
      change (Polynomial.X * pk).coeff 0 ^ 2 + (Polynomial.X * pk).coeff 1 ^ 2 +
        (Polynomial.X * pk).coeff 2 ^ 2 + (Polynomial.X * pk).coeff 3 ^ 2 ≤
        pk.coeff 0 ^ 2 + pk.coeff 1 ^ 2 + pk.coeff 2 ^ 2 + pk.coeff 3 ^ 2
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, hpk2]
      nlinarith [sq_nonneg (pk.coeff 2)]
    exact ((abs_le_of_sq_le_sq' hsq (polyNorm3_nonneg pk)).2).trans (hC_p k)
  let M_y := C_up * (1 + C_p + C_p)
  refine ⟨1 + C_sys * M_y, by positivity, fun k ↦ ?_⟩
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  have hvk_le : ‖vk‖ ≤ 1 :=
    (hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k).le
  have hinner_cs : ∀ {g : ℝ[X]}, g ∈ Polynomial.degreeLE ℝ 3 →
      |A.krylovPolyInner vk (Polynomial.X ^ 3) g| ≤ C_up * polyNorm3 g := fun {g} hg ↦ by
    rw [krylovPolyInner_def]
    have h1 := abs_real_inner_le_norm (aeval A.toEuclideanLin (Polynomial.X ^ 3 : ℝ[X]) vk)
      (aeval A.toEuclideanLin g vk)
    have hX3_s : ‖aeval A.toEuclideanLin (Polynomial.X ^ 3 : ℝ[X]) vk‖ ^ 2 ≤ C_up := by
      rw [← krylovPolyInner_self_real]; simpa [hX3_norm] using hC_up vk hvk_le _ hX3_mem
    have hg_s : ‖aeval A.toEuclideanLin g vk‖ ^ 2 ≤ C_up * polyNorm3 g ^ 2 := by
      rw [← krylovPolyInner_self_real]; exact hC_up vk hvk_le g hg
    have hprod_sq : (‖aeval A.toEuclideanLin (Polynomial.X ^ 3 : ℝ[X]) vk‖ *
        ‖aeval A.toEuclideanLin g vk‖) ^ 2 ≤ (C_up * polyNorm3 g) ^ 2 := by
      rw [mul_pow, mul_pow, sq C_up, mul_assoc]
      exact mul_le_mul hX3_s hg_s (sq_nonneg _) hC_up_pos.le
    exact h1.trans (abs_le_of_sq_le_sq' hprod_sq (mul_nonneg hC_up_pos.le (polyNorm3_nonneg g))).2
  have hXpk_mem : Polynomial.X * pk ∈ Polynomial.degreeLE ℝ 3 := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    dsimp only [pk]
    rw [Polynomial.degree_X, restartedArnoldiPoly_def,
      Polynomial.degree_eq_natDegree (A.arnoldiPoly_monic 2 vk).ne_zero, A.arnoldiPoly_natDegree]
    norm_num
  have hpk_mem : pk ∈ Polynomial.degreeLE ℝ 3 := by
    dsimp only [pk]
    rw [Polynomial.mem_degreeLE, restartedArnoldiPoly_def,
      Polynomial.degree_eq_natDegree (A.arnoldiPoly_monic 2 vk).ne_zero, A.arnoldiPoly_natDegree]
    norm_num
  have hy_sum : |-A.krylovPolyInner vk (Polynomial.X ^ 3) 1| +
      |-A.krylovPolyInner vk (Polynomial.X ^ 3) pk| +
      |-A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X * pk)| ≤ M_y := by
    simp only [abs_neg]
    have hb1 := (hinner_cs h1_mem).trans_eq (by rw [h1_norm, mul_one])
    have hb2 := (hinner_cs hpk_mem).trans (mul_le_mul_of_nonneg_left (hC_p k) hC_up_pos.le)
    have hb3 := (hinner_cs hXpk_mem).trans (mul_le_mul_of_nonneg_left (hXpk_bound k) hC_up_pos.le)
    dsimp only [M_y]; linarith
  dsimp only [lanczosCubicPoly]
  calc
    polyNorm3 (Polynomial.X ^ 3 + lanczosSystemPoly A v₀ k _ _ _)
        ≤ polyNorm3 (Polynomial.X ^ 3) + polyNorm3 (lanczosSystemPoly A v₀ k _ _ _) :=
          polyNorm3_add_le _ _
    _ ≤ 1 + C_sys * (|-A.krylovPolyInner vk (Polynomial.X ^ 3) 1| +
          |-A.krylovPolyInner vk (Polynomial.X ^ 3) pk| +
          |-A.krylovPolyInner vk (Polynomial.X ^ 3) (Polynomial.X * pk)|) := by
          rw [hX3_norm]; gcongr; exact hC_sys k _ _ _
    _ ≤ 1 + C_sys * M_y := by gcongr

/-- Exact identification of the degree-$\le 2$ remainder
$g_k = r_k - \Pi_S - \alpha_k f_k$ as `lanczosSystemPoly` with right-hand side
$(-\langle \Pi_S, 1 \rangle_k, -\langle \Pi_S, p_k \rangle_k, -\langle \Pi_S, z p_k \rangle_k)$. -/
theorem lanczosRemainder_eq_lanczosSystemPoly {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {S : Finset ℝ} (hS_card : S.card = 4) (H_lim : ℝ) (k : ℕ) :
    let QStar := nodePoly S + Polynomial.C H_lim
    let alpha := cubicResidualCoeff A v₀ QStar k
    let rk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k -
      Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)
    let vk := A.restartedArnoldiSeq 2 v₀ k
    let pk := A.restartedArnoldiPoly 2 v₀ k
    rk - nodePoly S - Polynomial.C alpha * lanczosCubicPoly A v₀ k =
      lanczosSystemPoly A v₀ k
        (-A.krylovPolyInner vk (nodePoly S) 1)
        (-A.krylovPolyInner vk (nodePoly S) pk)
        (-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * pk)) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let QStar := nodePoly S + Polynomial.C H_lim
  let alpha := cubicResidualCoeff A v₀ QStar k
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  let qk := A.restartedArnoldiPoly 2 v₀ (k + 1) * pk
  let rk := qk - Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)
  let fk := lanczosCubicPoly A v₀ k
  let gk := rk - nodePoly S - Polynomial.C alpha * fk
  let g_sys := lanczosSystemPoly A v₀ k
    (-A.krylovPolyInner vk (nodePoly S) 1)
    (-A.krylovPolyInner vk (nodePoly S) pk)
    (-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * pk))
  have hqk_monic : qk.Monic := by
    dsimp only [qk, pk]; rw [restartedArnoldiPoly_def, restartedArnoldiPoly_def]
    exact (A.arnoldiPoly_monic 2 _).mul (A.arnoldiPoly_monic 2 _)
  have hqk_deg : qk.natDegree = 4 := by
    dsimp only [qk, pk]; rw [restartedArnoldiPoly_def, restartedArnoldiPoly_def]
    rw [(A.arnoldiPoly_monic 2 _).natDegree_mul' (A.arnoldiPoly_monic 2 _).ne_zero,
      A.arnoldiPoly_natDegree, A.arnoldiPoly_natDegree]
  have hPi_monic : (nodePoly S).Monic := nodePoly_monic S
  have hPi_deg : (nodePoly S).natDegree = 4 := (nodePoly_natDegree S).trans hS_card
  have hC_lt : ∀ c : ℝ, (Polynomial.C c).degree < qk.degree := fun c ↦ by
    rw [Polynomial.degree_eq_natDegree hqk_monic.ne_zero, hqk_deg]
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  have hrk_monic : rk.Monic :=
    (Polynomial.leadingCoeff_sub_of_degree_lt (hC_lt _)).trans hqk_monic
  have hrk_deg : rk.natDegree = 4 :=
    (Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_sub_eq_left_of_degree_lt (hC_lt _))).trans hqk_deg
  have hrk_sub_Pi_deg : (rk - nodePoly S).degree ≤ 3 := by
    by_cases h0 : rk - nodePoly S = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      have hle : (rk - nodePoly S).natDegree ≤ 4 :=
        Polynomial.natDegree_sub_le_of_le hrk_deg.le hPi_deg.le
      have hne4 : (rk - nodePoly S).natDegree ≠ 4 := fun h4 ↦ by
        have hc4 := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, h4, Polynomial.coeff_sub] at hc4
        have hr4 : rk.coeff 4 = 1 := by rw [← hrk_deg]; exact hrk_monic.leadingCoeff
        have hp4 : (nodePoly S).coeff 4 = 1 := by rw [← hPi_deg]; exact hPi_monic.leadingCoeff
        simp [hr4, hp4] at hc4
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (lt_of_le_of_ne hle hne4))
  have hcoeff3 : (rk - nodePoly S).coeff 3 = alpha := by
    have hdiff : rk - nodePoly S =
        (qk - QStar) + Polynomial.C (H_lim - A.restartedArnoldiResidualSq 2 v₀ k) := by
      dsimp only [rk, QStar]; rw [map_sub]; ring
    dsimp only [alpha]
    rw [cubicResidualCoeff_def, hdiff, Polynomial.coeff_add, Polynomial.coeff_C]
    dsimp only [qk, pk, QStar]; simp
  have hgk_deg : gk ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE]
    by_cases h0 : gk = 0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      have hfk_le : (Polynomial.C alpha * fk).degree ≤ 3 :=
        (Polynomial.degree_mul_le _ _).trans (by
          rw [Polynomial.degree_eq_natDegree (lanczosCubicPoly_monic A v₀ k).ne_zero,
            lanczosCubicPoly_natDegree]
          exact (add_le_add_left (Polynomial.degree_C_le (a := alpha)) (3 : WithBot ℕ)).trans_eq
            (zero_add _))
      have hle3 : gk.natDegree ≤ 3 :=
        Polynomial.natDegree_le_of_degree_le ((Polynomial.degree_sub_le _ _).trans
          (max_le hrk_sub_Pi_deg hfk_le))
      have hne3 : gk.natDegree ≠ 3 := fun h3 ↦ by
        have hc3 := Polynomial.leadingCoeff_ne_zero.mpr h0
        dsimp only [gk] at hc3
        rw [Polynomial.leadingCoeff, h3, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff3]
          at hc3
        have hfk3 : fk.coeff 3 = 1 := by
          rw [← lanczosCubicPoly_natDegree A v₀ k]
          exact (lanczosCubicPoly_monic A v₀ k).leadingCoeff
        simp [hfk3] at hc3
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (lt_of_le_of_ne hle3 hne3))
  have krylovPolyInner_sub_left : ∀ (v : EuclideanSpace ℝ I) (p q r : ℝ[X]),
      A.krylovPolyInner v (p - q) r = A.krylovPolyInner v p r - A.krylovPolyInner v q r :=
    fun v p q r ↦ by simp [Matrix.krylovPolyInner_def, map_sub, inner_sub_left]
  have hrk_orth1 : A.krylovPolyInner vk rk 1 = 0 := by
    dsimp only [rk, qk, pk, vk]
    rw [krylovPolyInner_sub_left, krylovPolyInner_q_one_eq hA v₀ k]
    have h11 : A.krylovPolyInner (A.restartedArnoldiSeq 2 v₀ k) 1 1 = 1 := by
      rw [krylovPolyInner_self_real]
      simp [hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k]
    rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
      star_trivial, h11, mul_one, sub_self]
  have hrk_orth_pk : A.krylovPolyInner vk rk pk = 0 := by
    rw [hAh.krylovPolyInner_symm]
    have h0 : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 := Polynomial.mem_degreeLE.mpr (by simp)
    simpa [vk, pk, rk, qk] using krylovPolyInner_mul_residualPoly_eq_zero hA v₀ k h0
  have hrk_orth_Xpk : A.krylovPolyInner vk rk (Polynomial.X * pk) = 0 := by
    rw [hAh.krylovPolyInner_symm]
    have hX : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ 1 :=
      Polynomial.mem_degreeLE.mpr (by rw [Polynomial.degree_X])
    have horth := krylovPolyInner_mul_residualPoly_eq_zero hA v₀ k hX
    simpa [vk, pk, rk, qk, mul_comm pk Polynomial.X] using horth
  obtain ⟨hfk_1, hfk_pk, hfk_Xpk⟩ :=
    krylovPolyInner_lanczosCubicPoly_eq_zero hA hv₀_norm hv₀_grade k
  obtain ⟨hsys_1, hsys_pk, hsys_Xpk⟩ := krylovPolyInner_lanczosSystemPoly hA hv₀_norm hv₀_grade k
    (-A.krylovPolyInner vk (nodePoly S) 1)
    (-A.krylovPolyInner vk (nodePoly S) pk)
    (-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * pk))
  let δ := gk - g_sys
  have hδ_mem : δ ∈ Polynomial.degreeLE ℝ 2 :=
    Submodule.sub_mem _ hgk_deg (lanczosSystemPoly_mem_degreeLE_two A v₀ k _ _ _)
  have hδ_1 : A.krylovPolyInner vk δ 1 = 0 := by
    dsimp only [δ, gk]
    rw [krylovPolyInner_sub_left, krylovPolyInner_sub_left, krylovPolyInner_sub_left,
      ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left, hrk_orth1, hfk_1, hsys_1]
    ring
  have hδ_pk : A.krylovPolyInner vk δ pk = 0 := by
    dsimp only [δ, gk]
    rw [krylovPolyInner_sub_left, krylovPolyInner_sub_left, krylovPolyInner_sub_left,
      ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left, hrk_orth_pk, hfk_pk, hsys_pk]
    ring
  have hδ_Xpk : A.krylovPolyInner vk δ (Polynomial.X * pk) = 0 := by
    dsimp only [δ, gk]
    rw [krylovPolyInner_sub_left, krylovPolyInner_sub_left, krylovPolyInner_sub_left,
      ← Polynomial.smul_eq_C_mul, krylovPolyInner_smul_left, hrk_orth_Xpk, hfk_Xpk, hsys_Xpk]
    ring
  have hδ_coeff : ∀ j : ℕ, δ.coeff j = 0 := by
    have hdeg2 : δ.natDegree ≤ 2 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hδ_mem)
    have hδ_decomp : δ = Polynomial.C (δ.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (δ.coeff 1) * Polynomial.X + Polynomial.C (δ.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | n
      · simp
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : δ.natDegree < n + 3)]
    have hHk_pos : 0 < A.restartedArnoldiResidualSq 2 v₀ k :=
      hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade k
    have hp1 : A.krylovPolyInner vk 1 pk = 0 := by
      rw [hAh.krylovPolyInner_symm]; dsimp only [pk]; rw [restartedArnoldiPoly_def]
      exact A.arnoldiPoly_orthog_degreeLT 2 vk (Polynomial.mem_degreeLT.mpr (by simp))
    have hXp : A.krylovPolyInner vk Polynomial.X pk = 0 := by
      rw [hAh.krylovPolyInner_symm]; dsimp only [pk]; rw [restartedArnoldiPoly_def]
      exact A.arnoldiPoly_orthog_degreeLT 2 vk
        (Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_X]; norm_num))
    have hX2p : A.krylovPolyInner vk (Polynomial.X ^ 2) pk =
        A.restartedArnoldiResidualSq 2 v₀ k := krylovPolyInner_X_sq_restartedArnoldiPoly_eq hA v₀ k
    have hc2_zero : δ.coeff 2 = 0 := by
      have h := hδ_pk
      conv_lhs at h => rw [hδ_decomp]
      have h0p : A.krylovPolyInner vk (Polynomial.C (δ.coeff 0)) pk = 0 := by
        rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
          star_trivial, hp1, mul_zero]
      simp only [krylovPolyInner_add_left, krylovPolyInner_smul_left,
        ← Polynomial.smul_eq_C_mul, star_trivial, h0p, hXp, hX2p, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hHk_pos.ne'
    have hc1_zero : δ.coeff 1 = 0 := by
      have h := hδ_Xpk
      conv_lhs at h => rw [hδ_decomp, hc2_zero]
      have h0Xp : A.krylovPolyInner vk (Polynomial.C (δ.coeff 0)) (Polynomial.X * pk) = 0 := by
        rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
          star_trivial, hAh.krylovPolyInner_mul_right, one_mul, hXp, mul_zero]
      have hXXp : A.krylovPolyInner vk Polynomial.X (Polynomial.X * pk) =
          A.restartedArnoldiResidualSq 2 v₀ k := by
        rw [hAh.krylovPolyInner_mul_right, ← sq]; exact hX2p
      simp only [map_zero, zero_mul, zero_add, krylovPolyInner_add_left,
        krylovPolyInner_smul_left, ← Polynomial.smul_eq_C_mul, star_trivial,
        h0Xp, hXXp, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hHk_pos.ne'
    have hc0_zero : δ.coeff 0 = 0 := by
      have h := hδ_1
      conv_lhs at h => rw [hδ_decomp, hc2_zero, hc1_zero]
      have h11 : A.krylovPolyInner vk 1 1 = 1 := by
        rw [krylovPolyInner_self_real]; dsimp only [vk]
        simp [hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k]
      have h01 : A.krylovPolyInner vk (Polynomial.C (δ.coeff 0)) 1 = δ.coeff 0 := by
        rw [Polynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one, krylovPolyInner_smul_left,
          star_trivial, h11, mul_one]
      simp only [map_zero, zero_mul, zero_add, h01] at h
      exact h
    have hdeg2 : δ.natDegree ≤ 2 :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hδ_mem)
    intro j
    rcases j with _ | _ | _ | j
    · exact hc0_zero
    · exact hc1_zero
    · exact hc2_zero
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact sub_eq_zero.mp (by ext j; rw [hδ_coeff j, Polynomial.coeff_zero])

/-- Uniform $O(\varepsilon_k)$ coefficient-norm bound for the Lanczos cubic remainder
$g_k = r_k - \Pi_S - \alpha_k f_k$ for all $k \ge K_{\mathrm{stab}}$. -/
theorem exists_polyNorm3_lanczosRemainder_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ m ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ m) = S_tail)
    {S : Finset ℝ} (hS_card : S.card = 4) (H_lim : ℝ) :
    ∃ C > 0, ∀ k ≥ K_stab,
      let QStar := nodePoly S + Polynomial.C H_lim
      let alpha := cubicResidualCoeff A v₀ QStar k
      let rk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k -
        Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)
      polyNorm3 (rk - nodePoly S - Polynomial.C alpha * lanczosCubicPoly A v₀ k) ≤
        C * exteriorWeightSum A hA v₀ S_tail S k := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  obtain ⟨C_sys, hC_sys_pos, hC_sys⟩ := polyNorm3_lanczosSystemPoly_le hA hv₀_norm hv₀_grade
  obtain ⟨C_pi, hC_pi_pos, hC_pi⟩ := abs_krylovPolyInner_nodePoly_le_const hA hS_tail S
  obtain ⟨C_p, hC_p_pos, _, _, hC_p, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade
      (hAh.exists_tendsto_restartedArnoldiResidualSq (by omega) hv₀_norm hv₀_grade).choose_spec.2.1
  let R_spec : ℝ := 1 + ∑ ν ∈ S_tail, (1 + |ν| + |ν| ^ 2 + |ν| ^ 3)
  have hR_pos : 0 < R_spec := by positivity
  have heval_le : ∀ {h : ℝ[X]}, h ∈ Polynomial.degreeLE ℝ 3 → ∀ μ ∈ S_tail,
      |h.eval μ| ≤ R_spec * polyNorm3 h := fun {h} hh μ hμ ↦ by
    have hh_lt : h ∈ Polynomial.degreeLT ℝ 4 :=
      (SetLike.ext_iff.mp (Polynomial.degreeLT_succ_eq_degreeLE (R := ℝ) (n := 3)) h).mpr hh
    have heval : h.eval μ = ∑ j : Fin 4, h.coeff (j : ℕ) * μ ^ (j : ℕ) := by
      rw [Polynomial.eval_eq_sum_degreeLTEquiv hh_lt]; rfl
    rw [heval]
    have hsum_R : ∑ j : Fin 4, |μ| ^ (j : ℕ) ≤ R_spec := by
      rw [Fin.sum_univ_four]
      have hterm := Finset.single_le_sum
        (f := fun ν ↦ 1 + |ν| + |ν| ^ 2 + |ν| ^ 3) (fun ν _ ↦ by positivity) hμ
      dsimp only [R_spec]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
      change 1 + |μ| + |μ| ^ 2 + |μ| ^ 3 ≤ 1 + ∑ ν ∈ S_tail, (1 + |ν| + |ν| ^ 2 + |ν| ^ 3)
      linarith
    calc
      |∑ j : Fin 4, h.coeff (j : ℕ) * μ ^ (j : ℕ)|
          ≤ ∑ j : Fin 4, |h.coeff (j : ℕ)| * |μ| ^ (j : ℕ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow])
      _ ≤ ∑ j : Fin 4, polyNorm3 h * |μ| ^ (j : ℕ) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_coeff_le_polyNorm3 j.isLt) (pow_nonneg (abs_nonneg _) _)
      _ = polyNorm3 h * ∑ j : Fin 4, |μ| ^ (j : ℕ) := (Finset.mul_sum _ _ _).symm
      _ ≤ polyNorm3 h * R_spec := mul_le_mul_of_nonneg_left hsum_R (polyNorm3_nonneg h)
      _ = R_spec * polyNorm3 h := mul_comm _ _
  have h1_mem : (1 : ℝ[X]) ∈ Polynomial.degreeLE ℝ 3 := Polynomial.mem_degreeLE.mpr (by simp)
  have h1_norm : polyNorm3 (1 : ℝ[X]) = 1 := by
    rw [← Real.sqrt_sq (polyNorm3_nonneg _), polyNorm3_sq, Fin.sum_univ_four]
    simp [Polynomial.coeff_one]
  refine ⟨C_sys * (C_pi * R_spec * (1 + C_p + C_p)), by positivity, fun k hk ↦ ?_⟩
  dsimp only
  rw [lanczosRemainder_eq_lanczosSystemPoly hA hv₀_norm hv₀_grade hS_card H_lim k]
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let pk := A.restartedArnoldiPoly 2 v₀ k
  have hpk_mem : pk ∈ Polynomial.degreeLE ℝ 3 := by
    dsimp only [pk]
    rw [Polynomial.mem_degreeLE, restartedArnoldiPoly_def,
      Polynomial.degree_eq_natDegree (A.arnoldiPoly_monic 2 vk).ne_zero, A.arnoldiPoly_natDegree]
    norm_num
  have hXpk_mem : Polynomial.X * pk ∈ Polynomial.degreeLE ℝ 3 := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    dsimp only [pk]
    rw [Polynomial.degree_X, restartedArnoldiPoly_def,
      Polynomial.degree_eq_natDegree (A.arnoldiPoly_monic 2 vk).ne_zero, A.arnoldiPoly_natDegree]
    norm_num
  have hXpk_norm : polyNorm3 (Polynomial.X * pk) ≤ C_p := by
    have hpk2 : pk.coeff 3 = 0 := by
      dsimp only [pk]; rw [restartedArnoldiPoly_def]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.arnoldiPoly_natDegree]; omega)
    have hsq : polyNorm3 (Polynomial.X * pk) ^ 2 ≤ polyNorm3 pk ^ 2 := by
      rw [polyNorm3_sq, polyNorm3_sq, Fin.sum_univ_four, Fin.sum_univ_four]
      change (Polynomial.X * pk).coeff 0 ^ 2 + (Polynomial.X * pk).coeff 1 ^ 2 +
        (Polynomial.X * pk).coeff 2 ^ 2 + (Polynomial.X * pk).coeff 3 ^ 2 ≤
        pk.coeff 0 ^ 2 + pk.coeff 1 ^ 2 + pk.coeff 2 ^ 2 + pk.coeff 3 ^ 2
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul, hpk2]
      nlinarith [sq_nonneg (pk.coeff 2)]
    exact ((abs_le_of_sq_le_sq' hsq (polyNorm3_nonneg pk)).2).trans (hC_p k)
  have hb1 := hC_pi k hk 1 (R_spec * 1) fun μ hμ ↦ by
    simpa [h1_norm] using heval_le h1_mem μ hμ
  have hb2 := hC_pi k hk pk (R_spec * C_p) fun μ hμ ↦
    (heval_le hpk_mem μ hμ).trans (mul_le_mul_of_nonneg_left (hC_p k) hR_pos.le)
  have hb3 := hC_pi k hk (Polynomial.X * pk) (R_spec * C_p) fun μ hμ ↦
    (heval_le hXpk_mem μ hμ).trans (mul_le_mul_of_nonneg_left hXpk_norm hR_pos.le)
  have hsum_y : |-A.krylovPolyInner vk (nodePoly S) 1| +
      |-A.krylovPolyInner vk (nodePoly S) pk| +
      |-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * pk)| ≤
      (C_pi * R_spec * (1 + C_p + C_p)) * exteriorWeightSum A hA v₀ S_tail S k := by
    simp only [abs_neg]
    calc
      |A.krylovPolyInner vk (nodePoly S) 1| + |A.krylovPolyInner vk (nodePoly S) pk| +
          |A.krylovPolyInner vk (nodePoly S) (Polynomial.X * pk)|
          ≤ C_pi * (R_spec * 1) * exteriorWeightSum A hA v₀ S_tail S k +
              C_pi * (R_spec * C_p) * exteriorWeightSum A hA v₀ S_tail S k +
              C_pi * (R_spec * C_p) * exteriorWeightSum A hA v₀ S_tail S k := by gcongr
      _ = (C_pi * R_spec * (1 + C_p + C_p)) * exteriorWeightSum A hA v₀ S_tail S k := by ring
  exact (hC_sys k _ _ _).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_y hC_sys_pos.le)

/-- Lemma 5.2 (`\label{lem1}`, `\eqref{eq:lanczos-alpha}`): when `|S| = 4` and the even-index
subsequence admits a cluster point of Krylov grade `4`, for all sufficiently large `k` we have
$|\alpha_{k+1} - \alpha_k| \le C(\alpha_k^2 + \vartheta^k)$ with $\vartheta \in (0, 1)$ from
`exists_exteriorWeightSum_decay`. -/
theorem abs_cubicResidualCoeff_sub_le {A : Matrix I I ℝ} (hA : A.IsSymm)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1) (hv₀_grade : 3 ≤ A.krylovBreakdownIdx v₀)
    (hne : ∀ k : ℕ, A.restartedArnoldiResidualSq 2 v₀ (k + 1) ≠
      A.restartedArnoldiResidualSq 2 v₀ k)
    {K_stab : ℕ} {S_tail : Finset ℝ}
    (hS_tail : ∀ k ≥ K_stab,
      (isHermitian_iff_isSymm.mpr hA).activeEigenvalues (A.restartedArnoldiSeq 2 v₀ k) = S_tail)
    {H_lim : ℝ} (hH : Tendsto (A.restartedArnoldiResidualSq 2 v₀) atTop (𝓝 H_lim))
    {pStar qStar : ℝ[X]} (hpStar_monic : pStar.Monic) (hpStar_deg : pStar.natDegree = 2)
    (hqStar_monic : qStar.Monic) (hqStar_deg : qStar.natDegree = 2)
    (hpStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k) - pStar))
      atTop (𝓝 0))
    (hqStar : Tendsto (fun k ↦ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (2 * k + 1) - qStar))
      atTop (𝓝 0))
    (hS_card : (limitActiveEigenvalues S_tail (pStar * qStar) H_lim).card = 4)
    (hgrade4 : ∃ vStar : EuclideanSpace ℝ I,
      MapClusterPt vStar atTop (fun j : ℕ ↦ A.restartedArnoldiSeq 2 v₀ (2 * j)) ∧
        A.krylovBreakdownIdx vStar = 4) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ᶠ k in atTop,
        |cubicResidualCoeff A v₀ (pStar * qStar) (k + 1) -
            cubicResidualCoeff A v₀ (pStar * qStar) k| ≤
          C * (cubicResidualCoeff A v₀ (pStar * qStar) k ^ 2 + θ ^ k) := by
  have hAh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let S := limitActiveEigenvalues S_tail (pStar * qStar) H_lim
  have hQ_eq : pStar * qStar = nodePoly S + Polynomial.C H_lim :=
    doubleLimitPoly_eq_nodePoly_add_C hpStar_monic hpStar_deg hqStar_monic hqStar_deg hS_card
  obtain ⟨C_ext, hC_ext_pos, θ, hθ_pos, hθ_lt, hext⟩ :=
    exists_exteriorWeightSum_decay hA hv₀_norm hv₀_grade hne hS_tail hH
      hpStar_monic hpStar_deg hqStar_monic hqStar_deg hpStar hqStar hS_card hgrade4
  obtain ⟨C_poly, hC_poly_pos, _, _, -, hvar, -⟩ :=
    restartedArnoldi_two_poly_bounds_and_limits hA hv₀_norm hv₀_grade hH
  obtain ⟨C_up, hC_up_pos, hC_up⟩ := exists_krylovPolyInner_self_le_polyNorm3_sq hA
  obtain ⟨C_f, hC_f_pos, hC_f⟩ := exists_polyNorm3_lanczosCubicPoly_bound hA hv₀_norm hv₀_grade
  obtain ⟨C_g, hC_g_pos, hC_g⟩ :=
    exists_polyNorm3_lanczosRemainder_le hA hv₀_norm hv₀_grade hS_tail hS_card H_lim
  obtain ⟨C_pi, hC_pi_pos, hC_pi⟩ := krylovPolyInner_nodePoly_self_le hA hS_tail S
  have hH0_pos : 0 < A.restartedArnoldiResidualSq 2 v₀ 0 :=
    hAh.restartedArnoldiResidualSq_pos (by omega) hv₀_grade 0
  have hH_ge : ∀ k, A.restartedArnoldiResidualSq 2 v₀ 0 ≤ A.restartedArnoldiResidualSq 2 v₀ k :=
    fun k ↦ hAh.restartedArnoldiResidualSq_mono (by omega) hv₀_norm hv₀_grade (Nat.zero_le k)
  let C_rk := 3 * (C_pi + C_up * C_g ^ 2)
  let C_α := 3 * C_up * C_f ^ 2
  let C_step := C_poly / A.restartedArnoldiResidualSq 2 v₀ 0 * max C_α (C_rk * C_ext)
  refine ⟨C_step, θ, by positivity, hθ_pos, hθ_lt, ?_⟩
  refine (eventually_ge_atTop K_stab).and hext |>.mono fun k ⟨hk_stab, hk_ext⟩ ↦ ?_
  let vk := A.restartedArnoldiSeq 2 v₀ k
  let qk := A.restartedArnoldiPoly 2 v₀ (k + 1) * A.restartedArnoldiPoly 2 v₀ k
  let rk := qk - Polynomial.C (A.restartedArnoldiResidualSq 2 v₀ k)
  let fk := lanczosCubicPoly A v₀ k
  let gk := rk - nodePoly S - Polynomial.C (cubicResidualCoeff A v₀ (pStar * qStar) k) * fk
  let α := cubicResidualCoeff A v₀ (pStar * qStar) k
  have hvk_le : ‖vk‖ ≤ 1 :=
    (hAh.norm_restartedArnoldiSeq_eq_one (by omega) hv₀_norm hv₀_grade k).le
  have hdiff_α : |cubicResidualCoeff A v₀ (pStar * qStar) (k + 1) - α| ≤
      polyNorm3 (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) := by
    have hsub_eq : (A.restartedArnoldiPoly 2 v₀ (k + 2) * A.restartedArnoldiPoly 2 v₀ (k + 1) -
        pStar * qStar) - (qk - pStar * qStar) =
        A.restartedArnoldiPoly 2 v₀ (k + 1) *
          (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) := by
      dsimp only [qk]; ring
    have hcoeff_eq : cubicResidualCoeff A v₀ (pStar * qStar) (k + 1) - α =
        (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k).coeff 1 := by
      dsimp only [α]
      rw [cubicResidualCoeff_def, cubicResidualCoeff_def, ← Polynomial.coeff_sub, hsub_eq,
        Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (A.restartedArnoldiPoly 2 v₀ (k + 1)).coeff i *
            (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k).coeff j) 3,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hp1_2 : (A.restartedArnoldiPoly 2 v₀ (k + 1)).coeff 2 = 1 := by
        rw [restartedArnoldiPoly_def]
        have hm := (A.arnoldiPoly_monic 2 (A.restartedArnoldiSeq 2 v₀ (k + 1))).leadingCoeff
        rwa [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree] at hm
      have hp1_3 : (A.restartedArnoldiPoly 2 v₀ (k + 1)).coeff 3 = 0 := by
        rw [restartedArnoldiPoly_def]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.arnoldiPoly_natDegree]; omega)
      have hd_2 : (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k).coeff 2 =
          0 := by
        rw [Polynomial.coeff_sub]
        have h2a : (A.restartedArnoldiPoly 2 v₀ (k + 2)).coeff 2 = 1 := by
          rw [restartedArnoldiPoly_def]
          have hm := (A.arnoldiPoly_monic 2 (A.restartedArnoldiSeq 2 v₀ (k + 2))).leadingCoeff
          rwa [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree] at hm
        have h2b : (A.restartedArnoldiPoly 2 v₀ k).coeff 2 = 1 := by
          rw [restartedArnoldiPoly_def]
          have hm := (A.arnoldiPoly_monic 2 (A.restartedArnoldiSeq 2 v₀ k)).leadingCoeff
          rwa [Polynomial.leadingCoeff, A.arnoldiPoly_natDegree] at hm
        linarith
      have hd_3 : (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k).coeff 3 =
          0 := by
        rw [Polynomial.coeff_sub]
        have h3a : (A.restartedArnoldiPoly 2 v₀ (k + 2)).coeff 3 = 0 := by
          rw [restartedArnoldiPoly_def]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.arnoldiPoly_natDegree]; omega)
        have h3b : (A.restartedArnoldiPoly 2 v₀ k).coeff 3 = 0 := by
          rw [restartedArnoldiPoly_def]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.arnoldiPoly_natDegree]; omega)
        linarith
      simp only [Nat.reduceSub, Nat.sub_zero, hp1_2, hp1_3, hd_2, hd_3]
      ring
    rw [hcoeff_eq]
    exact abs_coeff_le_polyNorm3 (by decide : (1 : ℕ) < 4)
  have hrk_decomp : rk = nodePoly S + Polynomial.C α * fk + gk := by
    dsimp only [gk, α]; ring
  have hvec_decomp : aeval A.toEuclideanLin rk vk =
      aeval A.toEuclideanLin (nodePoly S) vk +
        α • aeval A.toEuclideanLin fk vk +
        aeval A.toEuclideanLin gk vk := by
    conv_lhs => rw [hrk_decomp]
    simp [map_add, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, one_mul]
  have hrk_norm_sq : ‖aeval A.toEuclideanLin rk vk‖ ^ 2 ≤
      3 * (‖aeval A.toEuclideanLin (nodePoly S) vk‖ ^ 2 +
        α ^ 2 * ‖aeval A.toEuclideanLin fk vk‖ ^ 2 +
        ‖aeval A.toEuclideanLin gk vk‖ ^ 2) := by
    have htri : ‖aeval A.toEuclideanLin rk vk‖ ≤
        ‖aeval A.toEuclideanLin (nodePoly S) vk‖ +
          |α| * ‖aeval A.toEuclideanLin fk vk‖ +
          ‖aeval A.toEuclideanLin gk vk‖ := by
      rw [hvec_decomp]
      calc
        ‖aeval A.toEuclideanLin (nodePoly S) vk + α • aeval A.toEuclideanLin fk vk +
            aeval A.toEuclideanLin gk vk‖
            ≤ ‖aeval A.toEuclideanLin (nodePoly S) vk + α • aeval A.toEuclideanLin fk vk‖ +
                ‖aeval A.toEuclideanLin gk vk‖ := norm_add_le _ _
        _ ≤ ‖aeval A.toEuclideanLin (nodePoly S) vk‖ + ‖α • aeval A.toEuclideanLin fk vk‖ +
              ‖aeval A.toEuclideanLin gk vk‖ := by gcongr; exact norm_add_le _ _
        _ = ‖aeval A.toEuclideanLin (nodePoly S) vk‖ + |α| * ‖aeval A.toEuclideanLin fk vk‖ +
              ‖aeval A.toEuclideanLin gk vk‖ := by rw [norm_smul, Real.norm_eq_abs]
    set x := ‖aeval A.toEuclideanLin (nodePoly S) vk‖
    set y := |α| * ‖aeval A.toEuclideanLin fk vk‖
    set z := ‖aeval A.toEuclideanLin gk vk‖
    have hsq : ‖aeval A.toEuclideanLin rk vk‖ ^ 2 ≤ (x + y + z) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact htri)
    have hy2 : y ^ 2 = α ^ 2 * ‖aeval A.toEuclideanLin fk vk‖ ^ 2 := by
      dsimp only [y]; rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hpi_sq : ‖aeval A.toEuclideanLin (nodePoly S) vk‖ ^ 2 ≤
      C_pi * exteriorWeightSum A hA v₀ S_tail S k := by
    rw [← krylovPolyInner_self_real]; exact hC_pi k hk_stab
  have hfk_mem : fk ∈ Polynomial.degreeLE ℝ 3 := by
    rw [Polynomial.mem_degreeLE,
      Polynomial.degree_eq_natDegree (lanczosCubicPoly_monic A v₀ k).ne_zero,
      lanczosCubicPoly_natDegree]
    exact le_rfl
  have hfk_sq : ‖aeval A.toEuclideanLin fk vk‖ ^ 2 ≤ C_up * C_f ^ 2 := by
    rw [← krylovPolyInner_self_real]
    exact (hC_up vk hvk_le fk hfk_mem).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr
        (by rw [abs_of_nonneg (polyNorm3_nonneg _), abs_of_pos hC_f_pos]; exact hC_f k))
        hC_up_pos.le)
  have hgk_mem : gk ∈ Polynomial.degreeLE ℝ 3 := by
    have hgk2 : gk ∈ Polynomial.degreeLE ℝ 2 := by
      have h := lanczosSystemPoly_mem_degreeLE_two A v₀ k
        (-A.krylovPolyInner vk (nodePoly S) 1)
        (-A.krylovPolyInner vk (nodePoly S) (A.restartedArnoldiPoly 2 v₀ k))
        (-A.krylovPolyInner vk (nodePoly S) (Polynomial.X * A.restartedArnoldiPoly 2 v₀ k))
      rwa [← lanczosRemainder_eq_lanczosSystemPoly hA hv₀_norm hv₀_grade hS_card H_lim k, ← hQ_eq]
        at h
    exact Polynomial.degreeLE_mono (by norm_num) hgk2
  have hgk_norm_le : polyNorm3 gk ≤ C_g * exteriorWeightSum A hA v₀ S_tail S k := by
    have h := hC_g k hk_stab
    dsimp only at h
    rw [← hQ_eq] at h
    exact h
  have heps_nn := exteriorWeightSum_nonneg A hA v₀ S_tail S k
  have heps_le1 := exteriorWeightSum_le_one hA hv₀_norm hv₀_grade hS_tail S hk_stab
  have hgk_sq : ‖aeval A.toEuclideanLin gk vk‖ ^ 2 ≤
      C_up * C_g ^ 2 * exteriorWeightSum A hA v₀ S_tail S k := by
    rw [← krylovPolyInner_self_real]
    calc
      A.krylovPolyInner vk gk gk ≤ C_up * polyNorm3 gk ^ 2 := hC_up vk hvk_le gk hgk_mem
      _ ≤ C_up * (C_g * exteriorWeightSum A hA v₀ S_tail S k) ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq.mpr
              (by rw [abs_of_nonneg (polyNorm3_nonneg _), abs_of_nonneg (by positivity)]
                  exact hgk_norm_le)) hC_up_pos.le
      _ = C_up * C_g ^ 2 * (exteriorWeightSum A hA v₀ S_tail S k *
            exteriorWeightSum A hA v₀ S_tail S k) := by ring
      _ ≤ C_up * C_g ^ 2 * (1 * exteriorWeightSum A hA v₀ S_tail S k) := by gcongr
      _ = C_up * C_g ^ 2 * exteriorWeightSum A hA v₀ S_tail S k := by ring
  have hrk_energy : A.restartedArnoldiResidualSq 2 v₀ k *
      (A.restartedArnoldiResidualSq 2 v₀ (k + 1) - A.restartedArnoldiResidualSq 2 v₀ k) =
      ‖aeval A.toEuclideanLin rk vk‖ ^ 2 := by
    rw [← krylovPolyInner_self_real]
    exact (krylovPolyInner_residualPoly_self_eq hA hv₀_norm hv₀_grade k).symm
  have hH_diff : A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
      A.restartedArnoldiResidualSq 2 v₀ k ≤
      (C_α * α ^ 2 + C_rk * exteriorWeightSum A hA v₀ S_tail S k) /
        A.restartedArnoldiResidualSq 2 v₀ 0 := by
    have hHk_pos : 0 < A.restartedArnoldiResidualSq 2 v₀ k := hH0_pos.trans_le (hH_ge k)
    have hnum_le : ‖aeval A.toEuclideanLin rk vk‖ ^ 2 ≤
        C_α * α ^ 2 + C_rk * exteriorWeightSum A hA v₀ S_tail S k := by
      have h2 : α ^ 2 * ‖aeval A.toEuclideanLin fk vk‖ ^ 2 ≤ α ^ 2 * (C_up * C_f ^ 2) :=
        mul_le_mul_of_nonneg_left hfk_sq (sq_nonneg α)
      dsimp only [C_α, C_rk]; linarith
    calc
      A.restartedArnoldiResidualSq 2 v₀ (k + 1) - A.restartedArnoldiResidualSq 2 v₀ k
          = ‖aeval A.toEuclideanLin rk vk‖ ^ 2 / A.restartedArnoldiResidualSq 2 v₀ k := by
            rw [← hrk_energy]; field_simp [hHk_pos.ne']
      _ ≤ (C_α * α ^ 2 + C_rk * exteriorWeightSum A hA v₀ S_tail S k) /
            A.restartedArnoldiResidualSq 2 v₀ 0 :=
            div_le_div₀ (by positivity) hnum_le hH0_pos (hH_ge k)
  calc
    |cubicResidualCoeff A v₀ (pStar * qStar) (k + 1) - α|
        ≤ polyNorm3 (A.restartedArnoldiPoly 2 v₀ (k + 2) - A.restartedArnoldiPoly 2 v₀ k) :=
          hdiff_α
    _ ≤ C_poly * (A.restartedArnoldiResidualSq 2 v₀ (k + 1) -
          A.restartedArnoldiResidualSq 2 v₀ k) := hvar k
    _ ≤ C_poly * ((C_α * α ^ 2 + C_rk * exteriorWeightSum A hA v₀ S_tail S k) /
          A.restartedArnoldiResidualSq 2 v₀ 0) :=
          mul_le_mul_of_nonneg_left hH_diff hC_poly_pos.le
    _ ≤ C_poly * ((C_α * α ^ 2 + C_rk * (C_ext * θ ^ k)) /
          A.restartedArnoldiResidualSq 2 v₀ 0) := by
          gcongr
    _ ≤ C_step * (α ^ 2 + θ ^ k) := by
          have h1 : C_α ≤ max C_α (C_rk * C_ext) := le_max_left _ _
          have h2 : C_rk * C_ext ≤ max C_α (C_rk * C_ext) := le_max_right _ _
          have hsq_nn : 0 ≤ α ^ 2 := sq_nonneg α
          have hth_nn : 0 ≤ θ ^ k := pow_nonneg hθ_pos.le k
          dsimp only [C_step]
          rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc C_poly]
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ hC_poly_pos.le) hH0_pos.le
          nlinarith

end LanczosCubicAndLemmas

end Papers.arxiv_2610_16492

end
