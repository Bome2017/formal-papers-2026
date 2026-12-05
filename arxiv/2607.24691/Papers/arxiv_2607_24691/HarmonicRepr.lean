module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24691.HarmonicBasis
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Harmonic Polynomial Representations of `SO(3)` and Identities `(H1)`–`(H3)`

Constructive algebraic realization of the irreducible real representations `T^ℓ_h(q)` (`ℓ = 1..4`)
of `SO(3)` acting on homogeneous harmonic polynomials in three variables via the apolar inner
product and Hamilton quaternion coordinates, together with proofs of `(H1)`–`(H3)` and a
computable sparse four-variable polynomial bridge `Poly4` for kernel reduction.

## Main declarations

* `Papers.arxiv_2607_24691.THarmRat`, `THarm`, `linSubst_quatRotPoly_hBasis`:
  rational and real polynomial representation matrices `T^ℓ_h(q)` satisfying `\eqref{eq:defid}`.
* `Papers.arxiv_2607_24691.THarmRat_isHomogeneous`, `THarm_isHomogeneous`:
  homogeneity `(H1)` of degree `2 * (ℓ.1 + 1)`.
* `Papers.arxiv_2607_24691.quatMulPolyReal`, `THarmRat_mul`, `THarm_mul`:
  multiplicativity `(H2)` under the Hamilton product in `MvPolynomial (Fin 8) ℝ`.
* `Papers.arxiv_2607_24691.THarmRat_orth`, `THarm_orth`:
  orthogonality `(H3)` with respect to the diagonal weight matrices `DMat ℓ`.
* `Papers.arxiv_2607_24691.Exp4`, `Poly4`, `mon4`, `toMvPoly4`, `Poly4.normalize`,
  `Poly4.add`, `Poly4.scale`, `Poly4.mul`, `quatRotPoly4`, `THarmPoly4`, `toMvPoly4_THarmPoly4`:
  computable sparse four-variable polynomial reflection bridging `THarmRat` to kernel reduction.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 6.1: polynomial representation matrices `T^ℓ_h` and
    identities `(H1)`–`(H3)`.
  - Section 8.2–8.3: defining relation `\eqref{eq:defid}` and
    conceptual derivation of `(H1)`–`(H3)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped Matrix Quaternion

/-! ### 1. Representation Polynomials `THarmRat`, `THarm`, and Identities `(H1)`–`(H3)` -/

/-- Rational polynomial representation matrix `T^ℓ_h(q) ∈ M_{2d+1}(ℚ[q₀, q₁, q₂, q₃])`
for `ℓ : Fin 4` (`d = ℓ.1 + 1`). -/
noncomputable def THarmRat (ℓ : Fin 4) :
    Matrix (Fin (2 * (ℓ.1 + 1) + 1)) (Fin (2 * (ℓ.1 + 1) + 1)) (MvPolynomial (Fin 4) ℚ) :=
  Matrix.of fun i j ↦
    MvPolynomial.C (1 / apolarInner (hBasis ℓ i) (hBasis ℓ i)) *
      apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i))
        (linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)))

theorem THarmRat_def (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    THarmRat ℓ i j =
      MvPolynomial.C (1 / apolarInner (hBasis ℓ i) (hBasis ℓ i)) *
        apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i))
          (linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j))) := by
  rw [THarmRat]; rfl

/-- Real polynomial representation matrix `T^ℓ_h(q) ∈ M_{2d+1}(ℝ[q₀, q₁, q₂, q₃])`. -/
noncomputable def THarm (ℓ : Fin 4) :
    Matrix (Fin (2 * (ℓ.1 + 1) + 1)) (Fin (2 * (ℓ.1 + 1) + 1)) (MvPolynomial (Fin 4) ℝ) :=
  (THarmRat ℓ).map (MvPolynomial.map (algebraMap ℚ ℝ))

theorem THarm_def (ℓ : Fin 4) :
    THarm ℓ = (THarmRat ℓ).map (MvPolynomial.map (algebraMap ℚ ℝ)) := by
  rw [THarm]

@[simp] theorem THarm_apply (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    THarm ℓ i j = MvPolynomial.map (algebraMap ℚ ℝ) (THarmRat ℓ i j) := by
  rw [THarm_def, Matrix.map_apply]

/-- Defining action identity `\eqref{eq:defid}`:
`h^ℓ_j(R(q)ᵀ x) = ∑ i, THarmRat ℓ i j • h^ℓ_i(x)`. -/
theorem linSubst_quatRotPoly_hBasis (ℓ : Fin 4) (j : Fin (2 * (ℓ.1 + 1) + 1)) :
    linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)) =
      ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
        THarmRat ℓ i j • MvPolynomial.map MvPolynomial.C (hBasis ℓ i) := by
  have horth : quatRotPolyᵀ * quatRotPolyᵀᵀ = (MvPolynomial.normSq (Fin 4) ℚ) ^ 2 • 1 := by
    simpa [Matrix.transpose_transpose] using quatRotPoly_transpose_mul_self
  have hhom : (MvPolynomial.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 4) ℚ)
      (hBasis ℓ j)).IsHomogeneous (ℓ.1 + 1) :=
    (hBasis_isHomogeneous ℓ j).map MvPolynomial.C
  have hlap : MvPolynomial.laplacian
      (MvPolynomial.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 4) ℚ) (hBasis ℓ j)) = 0 := by
    have hmap : ∀ p : MvPolynomial (Fin 3) ℚ,
        MvPolynomial.laplacian
            (MvPolynomial.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 4) ℚ) p) =
          MvPolynomial.map MvPolynomial.C (MvPolynomial.laplacian p) := by
      intro p
      rw [MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map]
    rw [hmap, laplacian_hBasis, map_zero]
  have hmem : linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) (MvPolynomial (Fin 4) ℚ) (ℓ.1 + 1) :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨isHomogeneous_linSubst _ hhom, laplacian_linSubst_eq_zero horth hlap⟩
  have hexp := harmonic_expansion_mvPoly ℓ hmem
  conv_lhs => rw [hexp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [THarmRat_def, mul_comm]

/-- Rational homogeneity `(H1)`: every entry of `THarmRat ℓ` is homogeneous of degree
`2 * (ℓ.1 + 1)`. -/
theorem THarmRat_isHomogeneous (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    (THarmRat ℓ i j).IsHomogeneous (2 * (ℓ.1 + 1)) := by
  rw [THarmRat_def]
  have hA : ∀ r c : Fin 3, (quatRotPolyᵀ r c).IsHomogeneous 2 :=
    fun r c ↦ quatRotPoly_isHomogeneous c r
  have hlin : ∀ α : Fin 3 →₀ ℕ,
      ((linSubst quatRotPolyᵀ
        (MvPolynomial.map MvPolynomial.C (hBasis ℓ j))).coeff α).IsHomogeneous
        (2 * (ℓ.1 + 1)) :=
    coeff_linSubst_map_C_isHomogeneous quatRotPolyᵀ hA (hBasis_isHomogeneous ℓ j)
  have hap : (apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i))
      (linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)))).IsHomogeneous
        (2 * (ℓ.1 + 1)) := by
    rw [apolarInner_eq_sum_of_support_subset (MvPolynomial.support_map_subset _ _)]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
    have hc1 : (∏ k : Fin 3, ((α k).factorial : MvPolynomial (Fin 4) ℚ)).IsHomogeneous 0 := by
      have : (∏ k : Fin 3, ((α k).factorial : MvPolynomial (Fin 4) ℚ)) =
          MvPolynomial.C (∏ k : Fin 3, ((α k).factorial : ℚ)) := by simp [map_prod]
      rw [this]
      exact MvPolynomial.isHomogeneous_C _ _
    have hc2 : ((MvPolynomial.map (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 4) ℚ)
        (hBasis ℓ i)).coeff α).IsHomogeneous 0 := by
      rw [MvPolynomial.coeff_map]
      exact MvPolynomial.isHomogeneous_C _ _
    simpa [zero_add] using (hc1.mul hc2).mul (hlin α)
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul hap

/-- Hypothesis `(H1)`: every entry of `THarm ℓ` is homogeneous of degree `2 * (ℓ.1 + 1)`. -/
theorem THarm_isHomogeneous (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    (THarm ℓ i j).IsHomogeneous (2 * (ℓ.1 + 1)) := by
  rw [THarm_apply]
  exact (THarmRat_isHomogeneous ℓ i j).map (algebraMap ℚ ℝ)

/-- Real Hamilton product polynomials in `MvPolynomial (Fin 8) ℝ`. -/
noncomputable def quatMulPolyReal (i : Fin 4) : MvPolynomial (Fin 8) ℝ :=
  MvPolynomial.map (algebraMap ℚ ℝ) (quatMulPoly i)

theorem quatMulPolyReal_def (i : Fin 4) :
    quatMulPolyReal i = MvPolynomial.map (algebraMap ℚ ℝ) (quatMulPoly i) := by
  rw [quatMulPolyReal]

/-- Rational multiplicativity `(H2)`: substituting `quatMulPoly` into `THarmRat ℓ` equals the
matrix product of the left and right embeddings in `MvPolynomial (Fin 8) ℚ`. -/
theorem THarmRat_mul (ℓ : Fin 4) :
    (THarmRat ℓ).map (MvPolynomial.aeval quatMulPoly) =
      (THarmRat ℓ).map (MvPolynomial.aeval (quatLeftEmb ℚ)) *
        (THarmRat ℓ).map (MvPolynomial.aeval (quatRightEmb ℚ)) := by
  let φM : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 8) ℚ :=
    (MvPolynomial.aeval quatMulPoly).toRingHom
  let φL : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 8) ℚ :=
    (MvPolynomial.aeval (quatLeftEmb ℚ)).toRingHom
  let φR : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 8) ℚ :=
    (MvPolynomial.aeval (quatRightEmb ℚ)).toRingHom
  have hcompC (φ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 8) ℚ)
      (p : MvPolynomial (Fin 3) ℚ) :
      MvPolynomial.map φ.toRingHom (MvPolynomial.map MvPolynomial.C p) =
        MvPolynomial.map MvPolynomial.C p := by
    have hring : φ.toRingHom.comp MvPolynomial.C = MvPolynomial.C := by
      ext a
      simp [MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.map_map, hring]
  have hstep (φ : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 8) ℚ)
      (j : Fin (2 * (ℓ.1 + 1) + 1)) :
      linSubst (quatRotPolyᵀ.map φ.toRingHom) (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)) =
        ∑ i : Fin (2 * (ℓ.1 + 1) + 1),
          φ (THarmRat ℓ i j) • MvPolynomial.map MvPolynomial.C (hBasis ℓ i) := by
    have h := congrArg (MvPolynomial.map φ.toRingHom) (linSubst_quatRotPoly_hBasis ℓ j)
    rw [map_linSubst, hcompC, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, hcompC,
      MvPolynomial.smul_eq_C_mul]
    rfl
  have hmat : quatRotPolyᵀ.map φM = quatRotPolyᵀ.map φR * quatRotPolyᵀ.map φL := by
    have hT := congrArg Matrix.transpose quatRotPoly_comp_mul
    simpa [φM, φL, φR, Matrix.transpose_mul, Matrix.transpose_map] using hT
  refine Matrix.ext fun i j ↦ ?_
  have h1 : linSubst (quatRotPolyᵀ.map φM) (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)) =
      ∑ r : Fin (2 * (ℓ.1 + 1) + 1),
        MvPolynomial.aeval quatMulPoly (THarmRat ℓ r j) •
          MvPolynomial.map MvPolynomial.C (hBasis ℓ r) :=
    hstep (MvPolynomial.aeval quatMulPoly) j
  have h2 : linSubst (quatRotPolyᵀ.map φM) (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)) =
      ∑ r : Fin (2 * (ℓ.1 + 1) + 1),
        (∑ k : Fin (2 * (ℓ.1 + 1) + 1),
          MvPolynomial.aeval (quatLeftEmb ℚ) (THarmRat ℓ r k) *
            MvPolynomial.aeval (quatRightEmb ℚ) (THarmRat ℓ k j)) •
          MvPolynomial.map MvPolynomial.C (hBasis ℓ r) := by
    rw [hmat, linSubst_mul, hstep (MvPolynomial.aeval (quatRightEmb ℚ)) j, map_sum]
    have hterm :
        ∑ k : Fin (2 * (ℓ.1 + 1) + 1),
          linSubst (quatRotPolyᵀ.map φL)
            (MvPolynomial.aeval (quatRightEmb ℚ) (THarmRat ℓ k j) •
              MvPolynomial.map MvPolynomial.C (hBasis ℓ k)) =
        ∑ k : Fin (2 * (ℓ.1 + 1) + 1), ∑ r : Fin (2 * (ℓ.1 + 1) + 1),
          (MvPolynomial.aeval (quatLeftEmb ℚ) (THarmRat ℓ r k) *
            MvPolynomial.aeval (quatRightEmb ℚ) (THarmRat ℓ k j)) •
            MvPolynomial.map MvPolynomial.C (hBasis ℓ r) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hstep (MvPolynomial.aeval (quatLeftEmb ℚ)) k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_smul]
  have heq := h1.symm.trans h2
  have hinner := congrArg (apolarInner (MvPolynomial.map MvPolynomial.C (hBasis ℓ i))) heq
  rw [apolarInner_sum_right, apolarInner_sum_right] at hinner
  simp_rw [apolarInner_smul_right, apolarInner_map] at hinner
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hinner
  · have hne : (MvPolynomial.C (apolarInner (hBasis ℓ i) (hBasis ℓ i)) :
        MvPolynomial (Fin 8) ℚ) ≠ 0 := by
      simpa using apolarInner_hBasis_self_ne_zero ℓ i
    have hres := mul_right_cancel₀ hne hinner
    simpa [Matrix.map_apply, Matrix.mul_apply] using hres
  · intro r _ hri; rw [apolarInner_hBasis_ne ℓ (Ne.symm hri), map_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro r _ hri; rw [apolarInner_hBasis_ne ℓ (Ne.symm hri), map_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Hypothesis `(H2)`: multiplicativity `T^ℓ_h(p * q) = T^ℓ_h(p) * T^ℓ_h(q)` in
`MvPolynomial (Fin 8) ℝ`. -/
theorem THarm_mul (ℓ : Fin 4) :
    (THarm ℓ).map (MvPolynomial.aeval quatMulPolyReal) =
      (THarm ℓ).map (MvPolynomial.aeval (quatLeftEmb ℝ)) *
        (THarm ℓ).map (MvPolynomial.aeval (quatRightEmb ℝ)) := by
  have hcomm (g : Fin 4 → MvPolynomial (Fin 8) ℚ) (p : MvPolynomial (Fin 4) ℚ) :
      MvPolynomial.aeval (fun k ↦ MvPolynomial.map (algebraMap ℚ ℝ) (g k))
        (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      MvPolynomial.map (algebraMap ℚ ℝ) (MvPolynomial.aeval g p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp => simp [hp]
  have hL : (fun k ↦ MvPolynomial.map (algebraMap ℚ ℝ) (quatLeftEmb ℚ k)) = quatLeftEmb ℝ := by
    ext k; simp
  have hR : (fun k ↦ MvPolynomial.map (algebraMap ℚ ℝ) (quatRightEmb ℚ k)) = quatRightEmb ℝ := by
    ext k; simp
  have hM : (fun k ↦ MvPolynomial.map (algebraMap ℚ ℝ) (quatMulPoly k)) = quatMulPolyReal := by
    ext k; rw [quatMulPolyReal_def]
  refine Matrix.ext fun i j ↦ ?_
  have hrat := congrArg (MvPolynomial.map (algebraMap ℚ ℝ))
    (congrFun (congrFun (THarmRat_mul ℓ) i) j)
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] at hrat
  simp only [Matrix.map_apply, Matrix.mul_apply, THarm_apply]
  rw [← hM, hcomm, hrat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hL, ← hR, hcomm, hcomm]

/-- Rational orthogonality `(H3)` in `MvPolynomial (Fin 4) ℚ`. -/
theorem THarmRat_orth (ℓ : Fin 4) :
    (THarmRat ℓ)ᵀ * (Matrix.diagonal fun i ↦ MvPolynomial.C (weightsRat ℓ i)) * THarmRat ℓ =
      (MvPolynomial.normSq (Fin 4) ℚ) ^ (2 * (ℓ.1 + 1)) •
        (Matrix.diagonal fun i ↦ MvPolynomial.C (weightsRat ℓ i)) := by
  have horth : quatRotPolyᵀ * quatRotPolyᵀᵀ = (MvPolynomial.normSq (Fin 4) ℚ) ^ 2 • 1 := by
    simpa [Matrix.transpose_transpose] using quatRotPoly_transpose_mul_self
  let D : ℚ := (Nat.doubleFactorial (2 * (ℓ.1 + 1) + 1) : ℚ)
  have hD_pos : (0 : ℚ) < D := by
    dsimp [D]
    exact_mod_cast Nat.doubleFactorial_pos (2 * (ℓ.1 + 1) + 1)
  have hD_ne : (MvPolynomial.C D : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
    simpa using hD_pos.ne'
  refine Matrix.ext fun j k ↦ ?_
  apply mul_left_cancel₀ hD_ne
  have hw (i : Fin (2 * (ℓ.1 + 1) + 1)) :
      (MvPolynomial.C D : MvPolynomial (Fin 4) ℚ) * MvPolynomial.C (weightsRat ℓ i) =
        MvPolynomial.C (apolarInner (hBasis ℓ i) (hBasis ℓ i)) := by
    rw [← map_mul, weightsRat_eq, mul_div_cancel₀ _ hD_pos.ne']
  have hLHS :
      MvPolynomial.C D *
        (((THarmRat ℓ)ᵀ *
          (Matrix.diagonal fun i ↦ (MvPolynomial.C (weightsRat ℓ i) : MvPolynomial (Fin 4) ℚ)) *
          THarmRat ℓ) j k) =
      apolarInner
        (linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ j)))
        (linSubst quatRotPolyᵀ (MvPolynomial.map MvPolynomial.C (hBasis ℓ k))) := by
    rw [linSubst_quatRotPoly_hBasis, linSubst_quatRotPoly_hBasis, apolarInner_sum_left]
    simp_rw [apolarInner_sum_right, apolarInner_smul_left, apolarInner_smul_right, apolarInner_map]
    have hcol (i : Fin (2 * (ℓ.1 + 1) + 1)) :
        ∑ m : Fin (2 * (ℓ.1 + 1) + 1),
          THarmRat ℓ i j *
            (THarmRat ℓ m k * MvPolynomial.C (apolarInner (hBasis ℓ i) (hBasis ℓ m))) =
        THarmRat ℓ i j *
          (THarmRat ℓ i k * MvPolynomial.C (apolarInner (hBasis ℓ i) (hBasis ℓ i))) := by
      rw [Finset.sum_eq_single i]
      · intro m _ hmi; rw [apolarInner_hBasis_ne ℓ (Ne.symm hmi), map_zero, mul_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hcol]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc MvPolynomial.C D *
          (THarmRat ℓ i j * MvPolynomial.C (weightsRat ℓ i) * THarmRat ℓ i k)
        = THarmRat ℓ i j *
            (THarmRat ℓ i k * (MvPolynomial.C D * MvPolynomial.C (weightsRat ℓ i))) := by ring
      _ = THarmRat ℓ i j *
            (THarmRat ℓ i k * MvPolynomial.C (apolarInner (hBasis ℓ i) (hBasis ℓ i))) := by
          rw [hw i]
  rw [hLHS, apolarInner_linSubst horth
    ((hBasis_isHomogeneous ℓ j).map MvPolynomial.C)
    ((hBasis_isHomogeneous ℓ k).map MvPolynomial.C),
    apolarInner_map, ← pow_mul]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    calc (MvPolynomial.normSq (Fin 4) ℚ) ^ (2 * (ℓ.1 + 1)) *
          MvPolynomial.C (apolarInner (hBasis ℓ j) (hBasis ℓ j))
        = (MvPolynomial.normSq (Fin 4) ℚ) ^ (2 * (ℓ.1 + 1)) *
            (MvPolynomial.C D * MvPolynomial.C (weightsRat ℓ j)) := by rw [hw j]
      _ = MvPolynomial.C D *
            ((MvPolynomial.normSq (Fin 4) ℚ) ^ (2 * (ℓ.1 + 1)) *
              MvPolynomial.C (weightsRat ℓ j)) := by ring
  · simp [hjk, apolarInner_hBasis_ne ℓ hjk]

/-- Hypothesis `(H3)`: orthogonality
`(THarm ℓ)ᵀ * (DMat ℓ).map C * THarm ℓ = |q|^{4(ℓ+1)} • (DMat ℓ).map C` in
`MvPolynomial (Fin 4) ℝ`. -/
theorem THarm_orth (ℓ : Fin 4) :
    (THarm ℓ)ᵀ * (DMat ℓ).map MvPolynomial.C * THarm ℓ =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (ℓ.1 + 1)) • (DMat ℓ).map MvPolynomial.C := by
  let φ : MvPolynomial (Fin 4) ℚ →+* MvPolynomial (Fin 4) ℝ :=
    MvPolynomial.map (algebraMap ℚ ℝ)
  have hnsq : φ (MvPolynomial.normSq (Fin 4) ℚ) = MvPolynomial.normSq (Fin 4) ℝ := by
    simp [φ, MvPolynomial.normSq_def, map_sum, map_pow]
  have hD : (Matrix.diagonal fun i ↦ MvPolynomial.C (weightsRat ℓ i)).map φ =
      (DMat ℓ).map MvPolynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [φ]
    · simp [φ, hij]
  have hmap := congrArg (φ.mapMatrix) (THarmRat_orth ℓ)
  rw [map_mul, map_mul] at hmap
  have hT : φ.mapMatrix (THarmRat ℓ)ᵀ = (THarm ℓ)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    simp [φ, THarm_apply]
  have hM : φ.mapMatrix (THarmRat ℓ) = THarm ℓ := by
    refine Matrix.ext fun i j ↦ ?_
    simp [φ, THarm_apply]
  have hDm : φ.mapMatrix (Matrix.diagonal fun i ↦ MvPolynomial.C (weightsRat ℓ i)) =
      (DMat ℓ).map MvPolynomial.C := hD
  have hR : φ.mapMatrix ((MvPolynomial.normSq (Fin 4) ℚ) ^ (2 * (ℓ.1 + 1)) •
        (Matrix.diagonal fun i ↦ MvPolynomial.C (weightsRat ℓ i))) =
      (MvPolynomial.normSq (Fin 4) ℝ) ^ (2 * (ℓ.1 + 1)) • (DMat ℓ).map MvPolynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_pow, hnsq]
    congr 1
    exact congrFun (congrFun hD i) j
  rw [hT, hM, hDm, hR] at hmap
  exact hmap

/-! ### 2. Computable Sparse Four-Variable Polynomial Bridge (`Poly4`) -/

/-- Exponent quadruple `(e₀, e₁, e₂, e₃)` representing `q₀^e₀ q₁^e₁ q₂^e₂ q₃^e₃`. -/
abbrev Exp4 := ℕ × ℕ × ℕ × ℕ

/-- Computable sparse list representation of a polynomial in `MvPolynomial (Fin 4) ℚ`. -/
abbrev Poly4 := List (Exp4 × ℚ)

/-- Convert an exponent quadruple `(e₀, e₁, e₂, e₃)` to a `Fin 4 →₀ ℕ` multi-index. -/
noncomputable def mon4 (e : Exp4) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2.1, e.2.2.2]

theorem mon4_def (e : Exp4) :
    mon4 e = Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2.1, e.2.2.2] := by
  rw [mon4]

@[simp] theorem mon4_apply_zero (e : Exp4) : mon4 e 0 = e.1 := by rw [mon4_def]; rfl
@[simp] theorem mon4_apply_one (e : Exp4) : mon4 e 1 = e.2.1 := by rw [mon4_def]; rfl
@[simp] theorem mon4_apply_two (e : Exp4) : mon4 e 2 = e.2.2.1 := by rw [mon4_def]; rfl
@[simp] theorem mon4_apply_three (e : Exp4) : mon4 e 3 = e.2.2.2 := by rw [mon4_def]; rfl

theorem mon4_add (e₁ e₂ : Exp4) :
    mon4 (e₁.1 + e₂.1, e₁.2.1 + e₂.2.1, e₁.2.2.1 + e₂.2.2.1, e₁.2.2.2 + e₂.2.2.2) =
      mon4 e₁ + mon4 e₂ := by
  ext j; fin_cases j <;> simp

/-- Interpret a sparse `Poly4` list as a polynomial in `MvPolynomial (Fin 4) ℚ`. -/
noncomputable def toMvPoly4 (p : Poly4) : MvPolynomial (Fin 4) ℚ :=
  (p.map fun t ↦ MvPolynomial.monomial (mon4 t.1) t.2).sum

theorem toMvPoly4_def (p : Poly4) :
    toMvPoly4 p = (p.map fun t ↦ MvPolynomial.monomial (mon4 t.1) t.2).sum := by
  rw [toMvPoly4]

@[simp] theorem toMvPoly4_nil : toMvPoly4 [] = 0 := by rw [toMvPoly4_def]; rfl

@[simp] theorem toMvPoly4_cons (t : Exp4 × ℚ) (p : Poly4) :
    toMvPoly4 (t :: p) = MvPolynomial.monomial (mon4 t.1) t.2 + toMvPoly4 p := by
  rw [toMvPoly4_def, toMvPoly4_def]; rfl

theorem toMvPoly4_append (p q : Poly4) :
    toMvPoly4 (p ++ q) = toMvPoly4 p + toMvPoly4 q := by
  induction p with
  | nil => simp
  | cons t p ih => simp [ih, add_assoc]

private def exp4Lt (a b : Exp4) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2 < b.2.2.2)

/-- Insert a term `(e, c)` into a sorted `Poly4`, combining like exponents and dropping zeros. -/
def Poly4.insertTerm (e : Exp4) (c : ℚ) : Poly4 → Poly4
  | [] => if c = 0 then [] else [(e, c)]
  | (e', c') :: rest =>
    if e = e' then
      let s := c + c'
      if s = 0 then rest else (e', s) :: rest
    else if exp4Lt e e' then
      if c = 0 then (e', c') :: rest else (e, c) :: (e', c') :: rest
    else
      (e', c') :: Poly4.insertTerm e c rest

/-- Normalize a `Poly4` by sorting exponents, combining like terms, and removing zeros. -/
def Poly4.normalize (p : Poly4) : Poly4 :=
  p.foldr (fun t acc ↦ Poly4.insertTerm t.1 t.2 acc) []

/-- Normalized sum of two `Poly4` polynomials. -/
def Poly4.add (p q : Poly4) : Poly4 :=
  p.foldr (fun t acc ↦ Poly4.insertTerm t.1 t.2 acc) (Poly4.normalize q)

/-- Scalar multiplication on `Poly4`. -/
def Poly4.scale (c : ℚ) (p : Poly4) : Poly4 :=
  if c = 0 then [] else p.map fun t ↦ (t.1, c * t.2)

/-- Normalized product of two `Poly4` polynomials. -/
def Poly4.mul (p q : Poly4) : Poly4 :=
  Poly4.normalize <| p.flatMap fun t₁ ↦ q.map fun t₂ ↦
    ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2.1 + t₂.1.2.2.1,
      t₁.1.2.2.2 + t₂.1.2.2.2), t₁.2 * t₂.2)

theorem toMvPoly4_insertTerm (e : Exp4) (c : ℚ) (p : Poly4) :
    toMvPoly4 (Poly4.insertTerm e c p) = MvPolynomial.monomial (mon4 e) c + toMvPoly4 p := by
  induction p with
  | nil =>
    simp only [Poly4.insertTerm]
    split_ifs with hc
    · simp [hc]
    · simp
  | cons t p ih =>
    rcases t with ⟨e', c'⟩
    simp only [Poly4.insertTerm]
    split_ifs with h1 h2 h3 h4
    · subst h1
      rw [toMvPoly4_cons, ← add_assoc, ← map_add, h2, map_zero, zero_add]
    · subst h1
      rw [toMvPoly4_cons, toMvPoly4_cons, ← add_assoc, ← map_add]
    · simp [h4]
    · rfl
    · rw [toMvPoly4_cons, toMvPoly4_cons, ih]
      ring

theorem toMvPoly4_normalize (p : Poly4) : toMvPoly4 (Poly4.normalize p) = toMvPoly4 p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [Poly4.normalize, List.foldr_cons]
    rw [toMvPoly4_insertTerm, ← Poly4.normalize, ih, toMvPoly4_cons]

theorem toMvPoly4_eq_of_normalize_eq {p q : Poly4}
    (h : Poly4.normalize p = Poly4.normalize q) : toMvPoly4 p = toMvPoly4 q := by
  rw [← toMvPoly4_normalize p, ← toMvPoly4_normalize q, h]

theorem toMvPoly4_add (p q : Poly4) :
    toMvPoly4 (Poly4.add p q) = toMvPoly4 p + toMvPoly4 q := by
  induction p with
  | nil => simp [Poly4.add, toMvPoly4_normalize]
  | cons t p ih =>
    simp only [Poly4.add, List.foldr_cons] at ih ⊢
    rw [toMvPoly4_insertTerm, ih, toMvPoly4_cons, add_assoc]

theorem toMvPoly4_scale (c : ℚ) (p : Poly4) :
    toMvPoly4 (Poly4.scale c p) = MvPolynomial.C c * toMvPoly4 p := by
  simp only [Poly4.scale]
  split_ifs with hc
  · simp [hc]
  · induction p with
    | nil => simp
    | cons t p ih =>
      rw [List.map_cons, toMvPoly4_cons, toMvPoly4_cons, ih, mul_add]
      congr 1
      rw [MvPolynomial.C_mul_monomial]

theorem toMvPoly4_mul (p q : Poly4) :
    toMvPoly4 (Poly4.mul p q) = toMvPoly4 p * toMvPoly4 q := by
  rw [Poly4.mul, toMvPoly4_normalize]
  induction p with
  | nil => simp
  | cons t₁ p ih =>
    rw [List.flatMap_cons, toMvPoly4_append, ih, toMvPoly4_cons, add_mul]
    congr 1
    clear ih
    induction q with
    | nil => simp
    | cons t₂ q ihq =>
      rw [List.map_cons, toMvPoly4_cons, toMvPoly4_cons, ihq, mul_add]
      congr 1
      rw [MvPolynomial.monomial_mul_monomial, mon4_add]

/-- Sparse `Poly4` representation of `quatRotPoly`. -/
def quatRotPoly4 (i j : Fin 3) : Poly4 :=
  Matrix.of
    ![![[((2, 0, 0, 0), 1), ((0, 2, 0, 0), 1), ((0, 0, 2, 0), -1), ((0, 0, 0, 2), -1)],
        [((0, 1, 1, 0), 2), ((1, 0, 0, 1), -2)],
        [((0, 1, 0, 1), 2), ((1, 0, 1, 0), 2)]],
      ![[((0, 1, 1, 0), 2), ((1, 0, 0, 1), 2)],
        [((2, 0, 0, 0), 1), ((0, 2, 0, 0), -1), ((0, 0, 2, 0), 1), ((0, 0, 0, 2), -1)],
        [((0, 0, 1, 1), 2), ((1, 1, 0, 0), -2)]],
      ![[((0, 1, 0, 1), 2), ((1, 0, 1, 0), -2)],
        [((0, 0, 1, 1), 2), ((1, 1, 0, 0), 2)],
        [((2, 0, 0, 0), 1), ((0, 2, 0, 0), -1), ((0, 0, 2, 0), -1), ((0, 0, 0, 2), 1)]]] i j

private lemma mon4_eq_prod (a b c d : ℕ) (r : ℚ) :
    MvPolynomial.monomial (mon4 (a, b, c, d)) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four,
    mon4_apply_zero, mon4_apply_one, mon4_apply_two, mon4_apply_three]
  ring

theorem toMvPoly4_quatRotPoly4 (i j : Fin 3) :
    toMvPoly4 (quatRotPoly4 i j) = quatRotPoly i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, quatRotPoly4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, toMvPoly4_cons, toMvPoly4_nil, mon4_eq_prod,
      quatRotPoly_zero_zero, quatRotPoly_zero_one, quatRotPoly_zero_two,
      quatRotPoly_one_zero, quatRotPoly_one_one, quatRotPoly_one_two,
      quatRotPoly_two_zero, quatRotPoly_two_one, quatRotPoly_two_two,
      map_ofNat, map_neg, map_one] <;>
    ring

private abbrev Poly34 := List (Exp3 × Poly4)

private noncomputable def toMvPoly34 (P : Poly34) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin 4) ℚ) :=
  (P.map fun t ↦ MvPolynomial.monomial (mon3 t.1) (toMvPoly4 t.2)).sum

private lemma toMvPoly34_nil : toMvPoly34 [] = 0 := rfl

private lemma toMvPoly34_cons (t : Exp3 × Poly4) (P : Poly34) :
    toMvPoly34 (t :: P) = MvPolynomial.monomial (mon3 t.1) (toMvPoly4 t.2) + toMvPoly34 P := rfl

private lemma toMvPoly34_append (P Q : Poly34) :
    toMvPoly34 (P ++ Q) = toMvPoly34 P + toMvPoly34 Q := by
  induction P with
  | nil => simp [toMvPoly34_nil]
  | cons t P ih => simp [toMvPoly34_cons, ih, add_assoc]

private def exp3Lt (a b : Exp3) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else decide (a.2.2 < b.2.2)

private def insertTerm34 (e : Exp3) (p : Poly4) : Poly34 → Poly34
  | [] => let pn := Poly4.normalize p; if pn.isEmpty then [] else [(e, pn)]
  | (e', p') :: rest =>
    if e = e' then
      let s := Poly4.add p p'
      if s.isEmpty then rest else (e', s) :: rest
    else if exp3Lt e e' then
      let pn := Poly4.normalize p
      if pn.isEmpty then (e', p') :: rest else (e, pn) :: (e', p') :: rest
    else
      (e', p') :: insertTerm34 e p rest

private def normPoly34 (P : Poly34) : Poly34 :=
  P.foldr (fun t acc ↦ insertTerm34 t.1 t.2 acc) []

private def mulPoly34 (P Q : Poly34) : Poly34 :=
  normPoly34 <| P.flatMap fun t₁ ↦ Q.map fun t₂ ↦
    ((t₁.1.1 + t₂.1.1, t₁.1.2.1 + t₂.1.2.1, t₁.1.2.2 + t₂.1.2.2), Poly4.mul t₁.2 t₂.2)

private def powPoly34 (P : Poly34) : ℕ → Poly34
  | 0 => [((0, 0, 0), [((0, 0, 0, 0), 1)])]
  | n + 1 => mulPoly34 P (powPoly34 P n)

private def scalePoly34 (c : ℚ) (P : Poly34) : Poly34 :=
  P.map fun t ↦ (t.1, Poly4.scale c t.2)

private lemma toMvPoly34_insertTerm34 (e : Exp3) (p : Poly4) (P : Poly34) :
    toMvPoly34 (insertTerm34 e p P) =
      MvPolynomial.monomial (mon3 e) (toMvPoly4 p) + toMvPoly34 P := by
  induction P with
  | nil =>
    simp only [insertTerm34]
    split_ifs with h
    · have hnil : Poly4.normalize p = [] := List.isEmpty_iff.mp h
      have hp0 : toMvPoly4 p = 0 := by rw [← toMvPoly4_normalize p, hnil, toMvPoly4_nil]
      simp [hp0, toMvPoly34_nil]
    · simp [toMvPoly34_cons, toMvPoly34_nil, toMvPoly4_normalize]
  | cons t P ih =>
    rcases t with ⟨e', p'⟩
    simp only [insertTerm34]
    split_ifs with h1 h2 h3 h4
    · subst h1
      have hs0 : Poly4.add p p' = [] := List.isEmpty_iff.mp h2
      have hadd0 : toMvPoly4 p + toMvPoly4 p' = 0 := by
        rw [← toMvPoly4_add p p', hs0, toMvPoly4_nil]
      rw [toMvPoly34_cons, ← add_assoc, ← map_add, hadd0, map_zero, zero_add]
    · subst h1
      rw [toMvPoly34_cons, toMvPoly34_cons, toMvPoly4_add, ← add_assoc, ← map_add]
    · have hnil : Poly4.normalize p = [] := List.isEmpty_iff.mp h4
      have hp0 : toMvPoly4 p = 0 := by rw [← toMvPoly4_normalize p, hnil, toMvPoly4_nil]
      simp [hp0]
    · simp [toMvPoly34_cons, toMvPoly4_normalize]
    · rw [toMvPoly34_cons, toMvPoly34_cons, ih]
      ring

private lemma toMvPoly34_normPoly34 (P : Poly34) :
    toMvPoly34 (normPoly34 P) = toMvPoly34 P := by
  induction P with
  | nil => rfl
  | cons t P ih =>
    simp only [normPoly34, List.foldr_cons]
    rw [toMvPoly34_insertTerm34, ← normPoly34, ih, toMvPoly34_cons]

private lemma toMvPoly34_mulPoly34 (P Q : Poly34) :
    toMvPoly34 (mulPoly34 P Q) = toMvPoly34 P * toMvPoly34 Q := by
  rw [mulPoly34, toMvPoly34_normPoly34]
  induction P with
  | nil => simp [toMvPoly34_nil]
  | cons t₁ P ih =>
    rw [List.flatMap_cons, toMvPoly34_append, ih, toMvPoly34_cons, add_mul]
    congr 1
    clear ih
    induction Q with
    | nil => simp [toMvPoly34_nil]
    | cons t₂ Q ihq =>
      rw [List.map_cons, toMvPoly34_cons, toMvPoly34_cons, ihq, mul_add]
      congr 1
      rw [toMvPoly4_mul, MvPolynomial.monomial_mul_monomial, mon3_add]

private lemma toMvPoly34_powPoly34 (P : Poly34) (n : ℕ) :
    toMvPoly34 (powPoly34 P n) = toMvPoly34 P ^ n := by
  induction n with
  | zero =>
    simp only [powPoly34, toMvPoly34_cons, toMvPoly34_nil, add_zero, toMvPoly4_cons,
      toMvPoly4_nil, pow_zero]
    have h4 : mon4 (0, 0, 0, 0) = 0 := by ext j; fin_cases j <;> simp
    have h3 : mon3 (0, 0, 0) = 0 := by ext j; fin_cases j <;> simp
    rw [h4, h3, MvPolynomial.monomial_zero', MvPolynomial.monomial_zero', map_one, map_one]
  | succ n ih =>
    rw [powPoly34, toMvPoly34_mulPoly34, ih, pow_succ']

private lemma toMvPoly34_scalePoly34 (c : ℚ) (P : Poly34) :
    toMvPoly34 (scalePoly34 c P) =
      MvPolynomial.C (MvPolynomial.C c) * toMvPoly34 P := by
  induction P with
  | nil => simp [scalePoly34, toMvPoly34_nil]
  | cons t P ih =>
    rw [scalePoly34, List.map_cons, toMvPoly34_cons, toMvPoly34_cons, ← scalePoly34, ih, mul_add]
    congr 1
    rw [toMvPoly4_scale, MvPolynomial.C_mul_monomial]

private def linVar34 (A : Matrix (Fin 3) (Fin 3) Poly4) (k : Fin 3) : Poly34 :=
  [((1, 0, 0), A k 0), ((0, 1, 0), A k 1), ((0, 0, 1), A k 2)]

private def linSubst34 (A : Matrix (Fin 3) (Fin 3) Poly4) (L : Poly3) : Poly34 :=
  normPoly34 <| L.flatMap fun t ↦
    scalePoly34 (t.2 : ℚ) <|
      mulPoly34 (powPoly34 (linVar34 A 0) t.1.1)
        (mulPoly34 (powPoly34 (linVar34 A 1) t.1.2.1) (powPoly34 (linVar34 A 2) t.1.2.2))

private def apolarInner34 (L : Poly3) (P : Poly34) : Poly4 :=
  Poly4.normalize <| L.flatMap fun t₁ ↦ P.flatMap fun t₂ ↦
    if t₁.1 = t₂.1 then
      Poly4.scale
        (((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℚ) * (t₁.2 : ℚ))
        t₂.2
    else []

private lemma toMvPoly34_linVar34 (A : Matrix (Fin 3) (Fin 3) Poly4) (k : Fin 3) :
    toMvPoly34 (linVar34 A k) = linSubst (A.map toMvPoly4) (MvPolynomial.X k) := by
  rw [linSubst_X, Fin.sum_univ_three, linVar34, toMvPoly34_cons, toMvPoly34_cons,
    toMvPoly34_cons, toMvPoly34_nil, add_zero]
  have hx0 : mon3 (1, 0, 0) = Finsupp.single 0 1 := by ext j; fin_cases j <;> simp
  have hx1 : mon3 (0, 1, 0) = Finsupp.single 1 1 := by ext j; fin_cases j <;> simp
  have hx2 : mon3 (0, 0, 1) = Finsupp.single 2 1 := by ext j; fin_cases j <;> simp
  rw [hx0, hx1, hx2]
  simp [MvPolynomial.monomial_eq, Matrix.map_apply, add_assoc]

private lemma toMvPoly34_linSubst34 (A : Matrix (Fin 3) (Fin 3) Poly4) (L : Poly3) :
    toMvPoly34 (linSubst34 A L) =
      linSubst (A.map toMvPoly4) (MvPolynomial.map MvPolynomial.C (toMvPoly3 L)) := by
  rw [linSubst34, toMvPoly34_normPoly34]
  induction L with
  | nil => simp [toMvPoly34_nil]
  | cons t L ih =>
    rw [List.flatMap_cons, toMvPoly34_append, ih, toMvPoly3_cons, map_add, map_add]
    congr 1
    rw [toMvPoly34_scalePoly34, toMvPoly34_mulPoly34, toMvPoly34_mulPoly34,
      toMvPoly34_powPoly34, toMvPoly34_powPoly34, toMvPoly34_powPoly34,
      toMvPoly34_linVar34, toMvPoly34_linVar34, toMvPoly34_linVar34]
    rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, map_mul, linSubst_C,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, map_mul, map_mul,
      map_pow, map_pow, map_pow, mon3_apply_zero, mon3_apply_one, mon3_apply_two]
    ring

private lemma toMvPoly4_apolarInner34 (L : Poly3) (P : Poly34) :
    toMvPoly4 (apolarInner34 L P) =
      apolarInner (MvPolynomial.map MvPolynomial.C (toMvPoly3 L)) (toMvPoly34 P) := by
  rw [apolarInner34, toMvPoly4_normalize]
  have hsingle (t₁ : Exp3 × ℤ) : ∀ Q : Poly34,
      toMvPoly4 (Q.flatMap fun t₂ ↦
        if t₁.1 = t₂.1 then
          Poly4.scale
            (((t₁.1.1.factorial * t₁.1.2.1.factorial * t₁.1.2.2.factorial : ℕ) : ℚ) * (t₁.2 : ℚ))
            t₂.2
        else []) =
      apolarInner (MvPolynomial.monomial (mon3 t₁.1) (MvPolynomial.C (t₁.2 : ℚ)))
        (toMvPoly34 Q) := by
    intro Q
    induction Q with
    | nil => simp [toMvPoly34_nil]
    | cons t₂ Q ih =>
      rw [List.flatMap_cons, toMvPoly4_append, ih, toMvPoly34_cons, apolarInner_add_right]
      congr 1
      rw [apolarInner_monomial_left, MvPolynomial.coeff_monomial, Fin.prod_univ_three,
        mon3_apply_zero, mon3_apply_one, mon3_apply_two]
      by_cases h : t₁.1 = t₂.1
      · have hm : mon3 t₂.1 = mon3 t₁.1 := by rw [h]
        simp only [h, hm, ↓reduceIte, toMvPoly4_scale]
        simp only [map_mul, map_natCast]
        push_cast
        ring
      · have hm : mon3 t₂.1 ≠ mon3 t₁.1 := fun heq ↦ h (mon3_inj.mp heq).symm
        simp [h, hm]
  induction L with
  | nil => simp
  | cons t₁ L ih =>
    rw [List.flatMap_cons, toMvPoly4_append, hsingle t₁ P, ih, toMvPoly3_cons, map_add,
      apolarInner_add_left, MvPolynomial.map_monomial]

/-- Computable sparse `Poly4` representation of `THarmRat ℓ i j` for kernel reduction. -/
def THarmPoly4 (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) : Poly4 :=
  Poly4.normalize <|
    Poly4.scale (1 / (apolarInner3 (hBasisList ℓ i) (hBasisList ℓ i) : ℚ)) <|
      apolarInner34 (hBasisList ℓ i) <|
        linSubst34 (Matrix.of fun r c ↦ quatRotPoly4 c r) (hBasisList ℓ j)

/-- Bridge theorem: `toMvPoly4 (THarmPoly4 ℓ i j) = THarmRat ℓ i j`. -/
theorem toMvPoly4_THarmPoly4 (ℓ : Fin 4) (i j : Fin (2 * (ℓ.1 + 1) + 1)) :
    toMvPoly4 (THarmPoly4 ℓ i j) = THarmRat ℓ i j := by
  have hA : (Matrix.of fun r c : Fin 3 ↦ quatRotPoly4 c r).map toMvPoly4 = quatRotPolyᵀ := by
    refine Matrix.ext fun r c ↦ ?_
    simp [toMvPoly4_quatRotPoly4]
  rw [THarmPoly4, toMvPoly4_normalize, toMvPoly4_scale, toMvPoly4_apolarInner34,
    toMvPoly34_linSubst34, hA, THarmRat_def, hBasis_def, hBasis_def, apolarInner_toMvPoly3]

end Papers.arxiv_2607_24691
