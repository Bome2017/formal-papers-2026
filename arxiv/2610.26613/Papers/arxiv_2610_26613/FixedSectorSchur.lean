module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.StudyDeterminant
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2610_26613.Invariants

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Fixed-Sector Block Operators and Schur Complement Reduction

Block operators on the $16$-dimensional fixed sector $W_{\mathbf{1}} \cong \mathbb{H}^3 \oplus
\mathbb{H}$ of the two-step octonionic structure operator pencil $P_{\mathbf{a}}$, the orthogonal
splitting $\mathbb{H}^3 = U_3 \oplus U_0$, the explicit inverse and real determinant of $P_{AA}$,
and the quaternionic and $4 \times 4$ real matrix forms of the Schur complement
$\mathcal{S}(\mathbf{a})$, proved under standard Lean axioms.

## Main declarations

* `hAA`, `hA0`, `hA0_injective`, `h0A`, `h00`, `rightMul3`, `PAA`, `P00`, `fixedSectorBlockOp`:
  fixed-sector block operators of the two-step pencil.
* `projU3`, `projU0`, `U3Submodule`, `U0Submodule`, `isCompl_U3Submodule_U0Submodule`, `PAAInv`,
  `det_PAA`: $\mathbb{H}^3 = U_3 \oplus U_0$ splitting, inverse, and $\det P_{AA} = N^4 N_3^2$.
* `schurOp`, `schurOp_eq_four_term`, `kerFixedSectorEquivKerSchur`, `w1RealBasis`,
  `det_fixedSectorBlockOp_eq_schur`: closed four-term Schur complement and block determinant.
* `schurMat`, `d0`, `d1`, `nuCoeff`, `wVec`, `kVec`, `schurMat_eq_diagPlusSkew4`,
  `det_schurOp_eq`: real $4 \times 4$ diagonal-plus-skew matrix and determinant of $\mathcal{S}$.

## Source correspondence

* `sections/B-block-1-16.tex`:
  - `lem:fixed-sector-h`, `eq:fixed-sector-aa-inverse`: `hAA`, `hA0`, `h0A`, `h00`, `PAA`,
    `projU3`, `projU0`, `U3Submodule`, `U0Submodule`, `PAAInv`, `det_PAA`.
  - `lem:fixed-sector-schur`, `eq:fixed-sector-schur-coefficients`,
    `eq:fixed-sector-schur-determinant`, `eq:fixed-sector-trace-norm-data`: `schurOp`,
    `schurOp_eq_four_term`, `det_fixedSectorBlockOp_eq_schur`, `schurMat_eq_diagPlusSkew4`,
    `det_schurOp_eq`.
* `sections/04-determinant-and-locus.tex`:
  - `cor:neither-product`: `hA0_injective`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2610_26613

/-! ### Fixed-sector block operators and the $\mathbb{H}^3 = U_3 \oplus U_0$ decomposition -/

section BlockOperators

private theorem three_quat : (3 : ℍ[ℝ]) = ⟨3, 0, 0, 0⟩ := by
  rw [show (3 : ℍ[ℝ]) = ((3 : ℝ) : ℍ[ℝ]) by norm_cast]; ext <;> simp
private theorem two_quat : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
  rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast]; ext <;> simp
private theorem star_smul_quat (r : ℝ) (q : ℍ[ℝ]) : star (r • q) = r • star q := by ext <;> simp

/-- Block $h_{AA} : \mathbb{H}^3 \to \mathbb{H}^3$,
$(h_{AA}\boldsymbol{\vartheta})_i = \sum_{j=1}^3 (\hat\rho_i \hat\rho_j)\vartheta_j$. -/
def hAA : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) where
  toFun θ i := ∑ j : Fin 3, (qImagBasis i * qImagBasis j) * θ j
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by simp [Finset.smul_sum]
/-- Evaluation formula for `hAA`. -/
@[simp, grind =] theorem hAA_apply (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    hAA θ i = ∑ j : Fin 3, (qImagBasis i * qImagBasis j) * θ j := (rfl)
/-- Block $h_{A0} : \mathbb{H} \to \mathbb{H}^3$,
$(h_{A0}\eta)_i = -4\,\bar{\mathbf{k}}\,\bar\eta\,\mathbf{k}\,\hat\rho_i$. -/
def hA0 : ℍ[ℝ] →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) where
  toFun η i := (-4 : ℝ) • (star qk * star η * qk * qImagBasis i)
  map_add' _ _ := funext fun _ ↦ by simp [star_add, mul_add, add_mul, smul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [star_smul_quat, mul_smul_comm, smul_mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [smul_comm]
/-- Evaluation formula for `hA0`. -/
@[simp, grind =] theorem hA0_apply (η : ℍ[ℝ]) (i : Fin 3) :
    hA0 η i = (-4 : ℝ) • (star qk * star η * qk * qImagBasis i) := (rfl)
/-- The block operator $h_{A0} : \mathbb{H} \to \mathbb{H}^3$ is injective. -/
theorem hA0_injective : Function.Injective hA0 := by
  rw [injective_iff_map_eq_zero]; intro η hη; have h0 := congr_fun hη 0
  simp only [hA0_apply, qImagBasis_def, Matrix.cons_val_zero, Pi.zero_apply] at h0
  have h1 : star qk * star η * qk * qi = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have hqi : qi ≠ 0 := fun h ↦ by simpa [qi_def] using congrArg QuaternionAlgebra.imI h
  have hqk : qk ≠ 0 := fun h ↦ by simpa [qk_def] using congrArg QuaternionAlgebra.imK h
  have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hqi)).resolve_right hqk
  simpa using congrArg star ((mul_eq_zero.mp h3).resolve_left
    (by rw [star_qk]; exact neg_ne_zero.mpr hqk))
/-- Block $h_{0A} : \mathbb{H}^3 \to \mathbb{H}$,
$h_{0A}\boldsymbol{\vartheta} =
\mathbf{k}(\sum_{j=1}^3 \overline{\vartheta_j\hat\rho_j})\bar{\mathbf{k}}$. -/
def h0A : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] where
  toFun θ := qk * (∑ j : Fin 3, star (θ j * qImagBasis j)) * star qk
  map_add' _ _ := by
    simp only [Pi.add_apply, add_mul, star_add, Finset.sum_add_distrib, mul_add, add_mul]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_mul_assoc, star_smul_quat, ← Finset.smul_sum, mul_smul_comm,
      RingHom.id_apply]
/-- Evaluation formula for `h0A`. -/
@[simp, grind =] theorem h0A_apply (θ : Fin 3 → ℍ[ℝ]) :
    h0A θ = qk * (∑ j : Fin 3, star (θ j * qImagBasis j)) * star qk := (rfl)
/-- Block $h_{00} : \mathbb{H} \to \mathbb{H}$, $h_{00}\eta = -4\,\mathrm{Re}(\eta)$. -/
def h00 : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun η := ((-4 * η.re : ℝ) : ℍ[ℝ])
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring
/-- Evaluation formula for `h00`. -/
@[simp, grind =] theorem h00_apply (η : ℍ[ℝ]) : h00 η = ((-4 * η.re : ℝ) : ℍ[ℝ]) := (rfl)
/-- Componentwise right multiplication by $q$ on $\mathbb{H}^3$. -/
def rightMul3 (q : ℍ[ℝ]) : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) where
  toFun θ i := θ i * q
  map_add' _ _ := funext fun _ ↦ add_mul _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp
/-- Evaluation formula for `rightMul3`. -/
@[simp, grind =] theorem rightMul3_apply (q : ℍ[ℝ]) (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    rightMul3 q θ i = θ i * q := (rfl)
/-- Upper-left block $P_{AA}(\mathbf{a}) = h_{AA} - R_{\hat{q}(\mathbf{a})}^{\oplus 3}$. -/
def PAA (a : Fin 4 → ℝ) : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) := hAA - rightMul3 (qHatQuat a)
/-- Defining formula for `PAA`. -/
theorem PAA_def (a : Fin 4 → ℝ) : PAA a = hAA - rightMul3 (qHatQuat a) := (rfl)
/-- Evaluation formula for `PAA`. -/
@[simp, grind =] theorem PAA_apply (a : Fin 4 → ℝ) (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    PAA a θ i = hAA θ i - θ i * qHatQuat a := (rfl)
/-- Lower-right block $P_{00}(\mathbf{a}) = h_{00} - R_{\hat{q}(\mathbf{a})}$. -/
def P00 (a : Fin 4 → ℝ) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun η := h00 η - η * qHatQuat a
  map_add' _ _ := by simp only [map_add, add_mul]; abel
  map_smul' _ _ := by simp only [map_smul, smul_mul_assoc, smul_sub, RingHom.id_apply]
/-- Evaluation formula for `P00`. -/
@[simp, grind =] theorem P00_apply (a : Fin 4 → ℝ) (η : ℍ[ℝ]) :
    P00 a η = h00 η - η * qHatQuat a := (rfl)
/-- Fixed-sector two-step pencil operator on $\mathbb{H}^3 \times \mathbb{H}$. -/
def fixedSectorBlockOp (a : Fin 4 → ℝ) :
    ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) →ₗ[ℝ] ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) where
  toFun x := (PAA a x.1 + hA0 x.2, h0A x.1 + P00 a x.2)
  map_add' _ _ := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
    (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := Prod.ext
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply])
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply])
/-- Evaluation formula for `fixedSectorBlockOp`. -/
@[simp, grind =] theorem fixedSectorBlockOp_apply (a : Fin 4 → ℝ) (θ : Fin 3 → ℍ[ℝ]) (η : ℍ[ℝ]) :
    fixedSectorBlockOp a (θ, η) =
      (hAA θ - (fun i ↦ θ i * qHatQuat a) + hA0 η, h0A θ + h00 η - η * qHatQuat a) :=
  Prod.ext rfl (by
    simp only [fixedSectorBlockOp, LinearMap.coe_mk, AddHom.coe_mk, P00_apply, add_sub_assoc])
/-- Orthogonal projection $\Pi_{U_3} = \mathbf{r}\mathbf{r}^*/3$ onto $U_3 = \mathbf{r}\mathbb{H}$.
-/
noncomputable def projU3 : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) where
  toFun θ i := (1 / 3 : ℝ) • (qImagBasis i * ∑ j : Fin 3, star (qImagBasis j) * θ j)
  map_add' _ _ := funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, RingHom.id_apply]; rw [smul_comm]
/-- Evaluation formula for `projU3`. -/
@[simp, grind =] theorem projU3_apply (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    projU3 θ i = (1 / 3 : ℝ) • (qImagBasis i * ∑ j : Fin 3, star (qImagBasis j) * θ j) := (rfl)
/-- Complementary orthogonal projection $\Pi_{U_0} = I - \Pi_{U_3}$ onto $U_0 = \ker\mathbf{r}^*$.
-/
noncomputable def projU0 : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) := LinearMap.id - projU3
/-- Defining formula for `projU0`. -/
theorem projU0_def : projU0 = LinearMap.id - projU3 := (rfl)
/-- Evaluation formula for `projU0`. -/
@[simp, grind =] theorem projU0_apply (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    projU0 θ i = θ i - projU3 θ i := (rfl)

/-- Idempotence of $\Pi_{U_3}$. -/
@[simp, grind =] theorem projU3_comp_projU3 : projU3 ∘ₗ projU3 = projU3 :=
  LinearMap.ext fun θ ↦ funext fun i ↦ by
    simp only [LinearMap.comp_apply, projU3_apply, mul_smul_comm, ← mul_assoc,
      star_qImagBasis_mul_self, one_mul, Fin.sum_univ_three]; ext <;> simp <;> ring
/-- Complementary sum $\Pi_{U_3} + \Pi_{U_0} = I$. -/
@[simp, grind =] theorem projU3_add_projU0 : projU3 + projU0 = LinearMap.id := by simp [projU0]
/-- Complementary sum $\Pi_{U_0} + \Pi_{U_3} = I$. -/
@[simp, grind =] theorem projU0_add_projU3 : projU0 + projU3 = LinearMap.id := by simp [projU0]
/-- Idempotence of $\Pi_{U_0}$. -/
@[simp, grind =] theorem projU0_comp_projU0 : projU0 ∘ₗ projU0 = projU0 :=
  LinearMap.ext fun θ ↦ by
    change projU0 (θ - projU3 θ) = θ - projU3 θ
    simp only [map_sub, projU0, LinearMap.sub_apply, LinearMap.id_apply,
      show projU3 (projU3 θ) = projU3 θ from DFunLike.congr_fun projU3_comp_projU3 θ]; abel
/-- Orthogonality $\Pi_{U_3} \circ \Pi_{U_0} = 0$. -/
@[simp, grind =] theorem projU3_comp_projU0 : projU3 ∘ₗ projU0 = 0 :=
  LinearMap.ext fun θ ↦ by
    change projU3 (θ - projU3 θ) = 0
    rw [map_sub, show projU3 (projU3 θ) = projU3 θ from DFunLike.congr_fun projU3_comp_projU3 θ,
      sub_self]
/-- Orthogonality $\Pi_{U_0} \circ \Pi_{U_3} = 0$. -/
@[simp, grind =] theorem projU0_comp_projU3 : projU0 ∘ₗ projU3 = 0 :=
  LinearMap.ext fun θ ↦ by
    change projU3 θ - projU3 (projU3 θ) = 0
    rw [show projU3 (projU3 θ) = projU3 θ from DFunLike.congr_fun projU3_comp_projU3 θ, sub_self]

/-- Right $\mathbb{H}$-linearity of $\Pi_{U_3}$. -/
theorem projU3_comm_rightMul3 (q : ℍ[ℝ]) : projU3 ∘ₗ rightMul3 q = rightMul3 q ∘ₗ projU3 :=
  LinearMap.ext fun θ ↦ funext fun i ↦ by
    simp only [LinearMap.comp_apply, projU3_apply, rightMul3_apply, smul_mul_assoc, ← mul_assoc]
    rw [← Finset.sum_mul, mul_assoc]
/-- Right $\mathbb{H}$-linearity of $\Pi_{U_0}$. -/
theorem projU0_comm_rightMul3 (q : ℍ[ℝ]) : projU0 ∘ₗ rightMul3 q = rightMul3 q ∘ₗ projU0 :=
  LinearMap.ext fun θ ↦ funext fun i ↦ by
    have h := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 q) θ) i
    simp only [LinearMap.comp_apply, rightMul3_apply] at h
    simp only [LinearMap.comp_apply, projU0_apply, rightMul3_apply, sub_mul, h]

/-- Rank-one right submodule $U_3 = \mathbf{r}\mathbb{H} \subset \mathbb{H}^3$. -/
noncomputable def U3Submodule : Submodule ℝ (Fin 3 → ℍ[ℝ]) := LinearMap.range projU3
/-- Defining formula for `U3Submodule`. -/
theorem U3Submodule_def : U3Submodule = LinearMap.range projU3 := (rfl)
/-- Rank-two right submodule $U_0 = \ker \mathbf{r}^* \subset \mathbb{H}^3$. -/
noncomputable def U0Submodule : Submodule ℝ (Fin 3 → ℍ[ℝ]) := LinearMap.range projU0
/-- Defining formula for `U0Submodule`. -/
theorem U0Submodule_def : U0Submodule = LinearMap.range projU0 := (rfl)

/-- Membership criterion $\boldsymbol{\vartheta} \in U_3 \iff \exists q,\;
\boldsymbol{\vartheta} = \mathbf{r}q$. -/
theorem mem_U3Submodule_iff (θ : Fin 3 → ℍ[ℝ]) :
    θ ∈ U3Submodule ↔ ∃ q : ℍ[ℝ], θ = fun i ↦ qImagBasis i * q :=
  ⟨fun ⟨ψ, hψ⟩ ↦ ⟨(1 / 3 : ℝ) • ∑ j : Fin 3, star (qImagBasis j) * ψ j,
      by rw [← hψ]; funext i; simp only [projU3_apply, mul_smul_comm]⟩,
    fun ⟨q, hq⟩ ↦ ⟨θ, by
      rw [hq]; funext i
      simp only [projU3_apply, ← mul_assoc, star_qImagBasis_mul_self, one_mul, Fin.sum_univ_three]
      ext <;> simp <;> ring⟩⟩

/-- Membership criterion $\boldsymbol{\vartheta} \in U_0 \iff
\sum_{j=1}^3 \bar{\hat\rho}_j \vartheta_j = 0$. -/
theorem mem_U0Submodule_iff (θ : Fin 3 → ℍ[ℝ]) :
    θ ∈ U0Submodule ↔ ∑ j : Fin 3, star (qImagBasis j) * θ j = 0 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ?_, fun hsum ↦ ⟨θ, funext fun i ↦ by
    rw [projU0_apply, projU3_apply, hsum, mul_zero, smul_zero, sub_zero]⟩⟩
  have h0i := congr_fun (DFunLike.congr_fun projU3_comp_projU0 ψ) 0
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, hψ, projU3_apply] at h0i
  rw [show qImagBasis 0 = qi by simp [qImagBasis_def]] at h0i
  have h1 : qi * ∑ j : Fin 3, star (qImagBasis j) * θ j = 0 :=
    (smul_eq_zero.mp h0i).resolve_left (by norm_num)
  exact (mul_eq_zero.mp h1).resolve_left fun h ↦ by
    simpa [qi_def] using congrArg QuaternionAlgebra.imI h

/-- Direct-sum decomposition $\mathbb{H}^3 = U_3 \oplus U_0$. -/
theorem isCompl_U3Submodule_U0Submodule : IsCompl U3Submodule U0Submodule := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_top_iff]; refine ⟨?_, fun θ _ ↦ ?_⟩
  · ext θ; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨⟨ψ, hψ⟩, hU0⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨zero_mem _, zero_mem _⟩⟩
    rw [mem_U0Submodule_iff] at hU0; funext i
    have hid : projU3 θ i = θ i := by
      rw [← hψ]; exact congr_fun (DFunLike.congr_fun projU3_comp_projU3 ψ) i
    rw [← hid, projU3_apply, hU0, mul_zero, smul_zero]; rfl
  · have hsum : projU3 θ + projU0 θ = θ := DFunLike.congr_fun projU3_add_projU0 θ
    rw [← hsum]; exact Submodule.add_mem_sup ⟨θ, rfl⟩ ⟨θ, rfl⟩

/-- Identity $h_{AA} = -3\,\Pi_{U_3}$. -/
theorem hAA_eq_neg_three_smul_projU3 : hAA = (-3 : ℝ) • projU3 :=
  LinearMap.ext fun θ ↦ funext fun i ↦ by
    simp only [hAA_apply, LinearMap.smul_apply, Pi.smul_apply, projU3_apply, smul_smul,
      Finset.mul_sum, ← mul_assoc, star_qImagBasis, mul_neg, neg_mul]; norm_num

/-- Block decomposition $P_{AA}(\mathbf{a}) = -\Pi_{U_3} R_{\hat{q}+3} - \Pi_{U_0} R_{\hat{q}}$. -/
theorem PAA_eq_proj_decomp (a : Fin 4 → ℝ) :
    PAA a = -(projU3 ∘ₗ rightMul3 (qHatQuat a + 3)) - (projU0 ∘ₗ rightMul3 (qHatQuat a)) :=
  LinearMap.ext fun θ ↦ funext fun i ↦ by
    have hsum : projU3 θ i + projU0 θ i = θ i :=
      congr_fun (DFunLike.congr_fun projU3_add_projU0 θ) i
    have hc3 := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 (qHatQuat a + 3)) θ) i
    have hc0 := congr_fun (DFunLike.congr_fun (projU0_comm_rightMul3 (qHatQuat a)) θ) i
    have hhAA := congr_fun (DFunLike.congr_fun hAA_eq_neg_three_smul_projU3 θ) i
    simp only [LinearMap.comp_apply, rightMul3_apply] at hc3 hc0
    simp only [PAA_apply, hhAA, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, hc3, hc0, mul_add]
    have hmul3 : projU3 θ i * (3 : ℍ[ℝ]) = (3 : ℝ) • projU3 θ i := by
      rw [three_quat]; ext <;> simp <;> ring
    rw [hmul3, ← hsum, add_mul]; ext <;> simp <;> ring

private theorem PAA_apply_decomp (a : Fin 4 → ℝ) (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    PAA a θ i = -(projU3 θ i * (qHatQuat a + 3)) - projU0 θ i * qHatQuat a := by
  rw [PAA_eq_proj_decomp]
  have hc3 := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 (qHatQuat a + 3)) θ) i
  have hc0 := congr_fun (DFunLike.congr_fun (projU0_comm_rightMul3 (qHatQuat a)) θ) i
  simp only [LinearMap.comp_apply, rightMul3_apply] at hc3 hc0
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, Pi.sub_apply,
    Pi.neg_apply, hc3, hc0]

/-- Action of $P_{AA}(\mathbf{a})$ on $U_3$: right multiplication by $-(\hat{q} + 3)$. -/
theorem PAA_eq_on_U3Submodule (a : Fin 4 → ℝ) {θ : Fin 3 → ℍ[ℝ]} (hθ : θ ∈ U3Submodule) :
    PAA a θ = fun i ↦ -(θ i * (qHatQuat a + 3)) := by
  rcases hθ with ⟨ψ, rfl⟩; funext i; rw [PAA_apply_decomp,
    show projU3 (projU3 ψ) = projU3 ψ from DFunLike.congr_fun projU3_comp_projU3 ψ,
    show projU0 (projU3 ψ) = 0 from DFunLike.congr_fun projU0_comp_projU3 ψ]; simp

/-- Action of $P_{AA}(\mathbf{a})$ on $U_0$: right multiplication by $-\hat{q}$. -/
theorem PAA_eq_on_U0Submodule (a : Fin 4 → ℝ) {θ : Fin 3 → ℍ[ℝ]} (hθ : θ ∈ U0Submodule) :
    PAA a θ = fun i ↦ -(θ i * qHatQuat a) := by
  rcases hθ with ⟨ψ, rfl⟩; funext i; rw [PAA_apply_decomp,
    show projU3 (projU0 ψ) = 0 from DFunLike.congr_fun projU3_comp_projU0 ψ,
    show projU0 (projU0 ψ) = projU0 ψ from DFunLike.congr_fun projU0_comp_projU0 ψ]; simp

/-- Explicit inverse $P_{AA}(\mathbf{a})^{-1} = -\Pi_{U_0} R_{\hat{q}^{-1}} -
\Pi_{U_3} R_{(3+\hat{q})^{-1}}$ on $N N_3 \ne 0$. -/
noncomputable def PAAInv (a : Fin 4 → ℝ) : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ]) :=
  -(projU0 ∘ₗ rightMul3 (qHatQuat a)⁻¹) - (projU3 ∘ₗ rightMul3 (qHatQuat a + 3)⁻¹)
/-- Defining formula for `PAAInv`. -/
theorem PAAInv_def (a : Fin 4 → ℝ) :
    PAAInv a = -(projU0 ∘ₗ rightMul3 (qHatQuat a)⁻¹) - (projU3 ∘ₗ rightMul3 (qHatQuat a + 3)⁻¹) :=
  (rfl)

private theorem PAAInv_eq_proj_decomp (a : Fin 4 → ℝ) :
    PAAInv a = -(projU3 ∘ₗ rightMul3 (qHatQuat a + 3)⁻¹) - (projU0 ∘ₗ rightMul3 (qHatQuat a)⁻¹) :=
  by rw [PAAInv_def, sub_eq_add_neg, add_comm, ← sub_eq_add_neg]

private theorem PAAInv_apply_decomp (a : Fin 4 → ℝ) (θ : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    PAAInv a θ i = -(projU0 θ i * (qHatQuat a)⁻¹) - projU3 θ i * (qHatQuat a + 3)⁻¹ := by
  have hc0 := congr_fun (DFunLike.congr_fun (projU0_comm_rightMul3 (qHatQuat a)⁻¹) θ) i
  have hc3 := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 (qHatQuat a + 3)⁻¹) θ) i
  simp only [LinearMap.comp_apply, rightMul3_apply] at hc0 hc3
  simp only [PAAInv, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, Pi.sub_apply,
    Pi.neg_apply, hc0, hc3]

private theorem proj_rightMul_cancel (q₃ q₀ r₃ r₀ : ℍ[ℝ]) (h₃ : r₃ * q₃ = 1) (h₀ : r₀ * q₀ = 1) :
    (-(projU3 ∘ₗ rightMul3 q₃) - (projU0 ∘ₗ rightMul3 q₀)) ∘ₗ
      (-(projU3 ∘ₗ rightMul3 r₃) - (projU0 ∘ₗ rightMul3 r₀)) = LinearMap.id := by
  refine LinearMap.ext fun θ ↦ funext fun i ↦ ?_
  set ψ : Fin 3 → ℍ[ℝ] := (-(projU3 ∘ₗ rightMul3 r₃) - (projU0 ∘ₗ rightMul3 r₀)) θ
  have hc3 := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 r₃) θ) i
  have hc0 := congr_fun (DFunLike.congr_fun (projU0_comm_rightMul3 r₀) θ) i
  have h33 := congr_fun (DFunLike.congr_fun projU3_comp_projU3 (rightMul3 r₃ θ)) i
  have h30 := congr_fun (DFunLike.congr_fun projU3_comp_projU0 (rightMul3 r₀ θ)) i
  have h03 := congr_fun (DFunLike.congr_fun projU0_comp_projU3 (rightMul3 r₃ θ)) i
  have h00 := congr_fun (DFunLike.congr_fun projU0_comp_projU0 (rightMul3 r₀ θ)) i
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, rightMul3_apply]
    at hc3 hc0 h33 h30 h03 h00
  have hA : projU3 ψ i = -(projU3 θ i * r₃) := by
    simp only [ψ, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_sub, map_neg,
      Pi.sub_apply, Pi.neg_apply, h33, h30, hc3, sub_zero]
  have hB : projU0 ψ i = -(projU0 θ i * r₀) := by
    simp only [ψ, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_sub, map_neg,
      Pi.sub_apply, Pi.neg_apply, h03, h00, hc0, neg_zero, zero_sub]
  have hr3 := congr_fun (DFunLike.congr_fun (projU3_comm_rightMul3 q₃) ψ) i
  have hr0 := congr_fun (DFunLike.congr_fun (projU0_comm_rightMul3 q₀) ψ) i
  simp only [LinearMap.comp_apply, rightMul3_apply] at hr3 hr0
  change -(projU3 (rightMul3 q₃ ψ) i) - projU0 (rightMul3 q₀ ψ) i = θ i
  rw [hr3, hr0, hA, hB]; simp only [neg_mul, neg_neg, sub_neg_eq_add, mul_assoc, h₃, h₀, mul_one]
  exact congr_fun (DFunLike.congr_fun projU3_add_projU0 θ) i

/-- Right-inverse identity $P_{AA}(\mathbf{a}) \circ P_{AA}(\mathbf{a})^{-1} = I$ on
$N N_3 \ne 0$. -/
theorem PAA_comp_PAAInv (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    PAA a ∘ₗ PAAInv a = LinearMap.id := by
  rw [PAA_eq_proj_decomp, PAAInv_eq_proj_decomp]
  exact proj_rightMul_cancel (qHatQuat a + 3) (qHatQuat a) (qHatQuat a + 3)⁻¹ (qHatQuat a)⁻¹
    (inv_mul_cancel₀ (qHatQuat_add_three_ne_zero_of_invN3_ne_zero hN3))
    (inv_mul_cancel₀ (qHatQuat_ne_zero_of_invN_ne_zero hN))

/-- Left-inverse identity $P_{AA}(\mathbf{a})^{-1} \circ P_{AA}(\mathbf{a}) = I$ on
$N N_3 \ne 0$. -/
theorem PAAInv_comp_PAA (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    PAAInv a ∘ₗ PAA a = LinearMap.id := by
  rw [PAA_eq_proj_decomp, PAAInv_eq_proj_decomp]
  exact proj_rightMul_cancel (qHatQuat a + 3)⁻¹ (qHatQuat a)⁻¹ (qHatQuat a + 3) (qHatQuat a)
    (mul_inv_cancel₀ (qHatQuat_add_three_ne_zero_of_invN3_ne_zero hN3))
    (mul_inv_cancel₀ (qHatQuat_ne_zero_of_invN_ne_zero hN))

private noncomputable def u3u0Equiv : (Fin 3 → ℍ[ℝ]) ≃ₗ[ℝ] (Fin 3 → ℍ[ℝ]) where
  toFun s := ![qi * (s 0 + s 1 + s 2), qj * (s 0 - s 1 + s 2), qk * (s 0 - (2 : ℝ) • s 2)]
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> ext <;> simp [qi_def, qj_def, qk_def] <;> ring
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> ext <;> simp [qi_def, qj_def, qk_def] <;> ring
  invFun θ :=
    ![(1 / 3 : ℝ) • (star qi * θ 0 + star qj * θ 1 + star qk * θ 2),
      (1 / 2 : ℝ) • (star qi * θ 0 - star qj * θ 1),
      (1 / 6 : ℝ) • (star qi * θ 0 + star qj * θ 1 - (2 : ℝ) • (star qk * θ 2))]
  left_inv _ := funext fun i ↦ by fin_cases i <;> ext <;> simp [qi_def, qj_def, qk_def] <;> ring
  right_inv _ := funext fun i ↦ by fin_cases i <;> ext <;> simp [qi_def, qj_def, qk_def] <;> ring

/-- Real determinant of the $\mathbb{H}^3$ block: $\det P_{AA}(\mathbf{a}) = N^4 N_3^2$. -/
theorem det_PAA (a : Fin 4 → ℝ) : LinearMap.det (PAA a) = (invN a) ^ 4 * (invN3 a) ^ 2 := by
  let Dq : Matrix (Fin 3) (Fin 3) ℍ[ℝ] :=
    Matrix.diagonal ![-(qHatQuat a + 3), -qHatQuat a, -qHatQuat a]
  have hact : ∀ s : Fin 3 → ℍ[ℝ],
      PAA a (u3u0Equiv s) = u3u0Equiv (Matrix.quatRowRightMulLinearMap Dq s) := by
    intro s
    let v0 : Fin 3 → ℍ[ℝ] := ![qi * s 0, qj * s 0, qk * s 0]
    let v1 : Fin 3 → ℍ[ℝ] := ![qi * s 1, -(qj * s 1), 0]
    let v2 : Fin 3 → ℍ[ℝ] := ![qi * s 2, qj * s 2, -((2 : ℝ) • (qk * s 2))]
    have hv0 : v0 ∈ U3Submodule := (mem_U3Submodule_iff v0).mpr
      ⟨s 0, funext fun i ↦ by fin_cases i <;> simp [v0, qImagBasis_def]⟩
    have hv1 : v1 ∈ U0Submodule := (mem_U0Submodule_iff v1).mpr <| by
      simp [v1, qImagBasis_def, Fin.sum_univ_three, ← mul_assoc]
    have hv2 : v2 ∈ U0Submodule := (mem_U0Submodule_iff v2).mpr <| by
      simp [v2, qImagBasis_def, Fin.sum_univ_three, ← mul_assoc]; module
    have hsplit : u3u0Equiv s = v0 + v1 + v2 := funext fun i ↦ by
      fin_cases i <;> simp [u3u0Equiv, v0, v1, v2, mul_add, mul_sub] <;> abel
    have hrow : Matrix.quatRowRightMulLinearMap Dq s =
        ![-(s 0 * (qHatQuat a + 3)), -(s 1 * qHatQuat a), -(s 2 * qHatQuat a)] := funext fun i ↦ by
      fin_cases i <;>
        simp [Matrix.quatRowRightMulLinearMap_apply, Dq, Fin.sum_univ_three, mul_add, add_comm]
    rw [hsplit, map_add, map_add, PAA_eq_on_U3Submodule a hv0, PAA_eq_on_U0Submodule a hv1,
      PAA_eq_on_U0Submodule a hv2, hrow]
    funext i; fin_cases i <;> simp [u3u0Equiv, v0, v1, v2, mul_add, mul_sub, mul_assoc]
  have hconj :
      u3u0Equiv.symm.toLinearMap ∘ₗ PAA a ∘ₗ u3u0Equiv.symm.symm.toLinearMap =
        Matrix.quatRowRightMulLinearMap Dq :=
    LinearMap.ext fun s ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, hact s,
        LinearEquiv.symm_apply_apply]
  have hnegSq : ∀ q : ℍ[ℝ], Quaternion.normSq (-q) = Quaternion.normSq q := fun q ↦ by
    rw [Quaternion.normSq_def', Quaternion.normSq_def']; simp
  rw [← LinearMap.det_conj (PAA a) u3u0Equiv.symm, hconj, Matrix.det_quatRowRightMulLinearMap,
    Matrix.studyDet_diagonal, Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one,
    hnegSq, normSq_qHatQuat, normSq_qHatQuat_add_three]; ring

end BlockOperators

/-! ### Schur reduction, closed form, and diagonal-plus-skew matrix -/

section SchurReduction

/-- Schur complement $\mathcal{S}(\mathbf{a}) = P_{00}(\mathbf{a}) -
h_{0A} \circ P_{AA}(\mathbf{a})^{-1} \circ h_{A0}$ on $\mathbb{H}[\mathbb{R}]$. -/
noncomputable def schurOp (a : Fin 4 → ℝ) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := P00 a - h0A ∘ₗ PAAInv a ∘ₗ hA0
/-- Defining formula for `schurOp`. -/
theorem schurOp_def (a : Fin 4 → ℝ) : schurOp a = P00 a - h0A ∘ₗ PAAInv a ∘ₗ hA0 := (rfl)

/-- Inverse parameter $\zeta_1 = (\mathbf{k}\hat{q}\bar{\mathbf{k}})^{-1}$. -/
noncomputable def schurZeta1 (a : Fin 4 → ℝ) : ℍ[ℝ] := (qk * qHatQuat a * star qk)⁻¹
/-- Defining formula for `schurZeta1`. -/
theorem schurZeta1_def (a : Fin 4 → ℝ) : schurZeta1 a = (qk * qHatQuat a * star qk)⁻¹ := (rfl)

/-- Inverse parameter $\zeta_2 = (3 + \mathbf{k}\hat{q}\bar{\mathbf{k}})^{-1}$. -/
noncomputable def schurZeta2 (a : Fin 4 → ℝ) : ℍ[ℝ] := (3 + qk * qHatQuat a * star qk)⁻¹
/-- Defining formula for `schurZeta2`. -/
theorem schurZeta2_def (a : Fin 4 → ℝ) : schurZeta2 a = (3 + qk * qHatQuat a * star qk)⁻¹ := (rfl)

/-- Left multiplication coefficient $\mathcal{A}$ of $\mathcal{S}(\mathbf{a})$. -/
noncomputable def schurCoeffA (a : Fin 4 → ℝ) : ℍ[ℝ] :=
  (-2 : ℍ[ℝ]) +
    (4 / 3 : ℝ) • ((2 : ℝ) • star (schurZeta1 a) + (6 : ℝ) • schurZeta1 a + star (schurZeta2 a))
/-- Defining formula for `schurCoeffA`. -/
theorem schurCoeffA_def (a : Fin 4 → ℝ) :
    schurCoeffA a = (-2 : ℍ[ℝ]) + (4 / 3 : ℝ) •
      ((2 : ℝ) • star (schurZeta1 a) + (6 : ℝ) • schurZeta1 a + star (schurZeta2 a)) := (rfl)

/-- Right multiplication coefficient $\mathcal{B}$ of $\mathcal{S}(\mathbf{a})$. -/
noncomputable def schurCoeffB (a : Fin 4 → ℝ) : ℍ[ℝ] :=
  -qHatQuat a - (16 / 3 : ℝ) • (schurZeta1 a - schurZeta2 a)
/-- Defining formula for `schurCoeffB`. -/
theorem schurCoeffB_def (a : Fin 4 → ℝ) :
    schurCoeffB a = -qHatQuat a - (16 / 3 : ℝ) • (schurZeta1 a - schurZeta2 a) := (rfl)

/-- Left conjugate-multiplication coefficient $\mathcal{C}$ of $\mathcal{S}(\mathbf{a})$. -/
noncomputable def schurCoeffC (a : Fin 4 → ℝ) : ℍ[ℝ] :=
  (-2 : ℍ[ℝ]) - (8 / 3 : ℝ) • (star (schurZeta1 a) - star (schurZeta2 a))
/-- Defining formula for `schurCoeffC`. -/
theorem schurCoeffC_def (a : Fin 4 → ℝ) :
    schurCoeffC a = (-2 : ℍ[ℝ]) - (8 / 3 : ℝ) • (star (schurZeta1 a) - star (schurZeta2 a)) :=
  (rfl)

/-- Right conjugate-multiplication coefficient $\mathcal{D}$ of $\mathcal{S}(\mathbf{a})$. -/
noncomputable def schurCoeffD (a : Fin 4 → ℝ) : ℍ[ℝ] :=
  -(8 / 3 : ℝ) • (schurZeta1 a - schurZeta2 a)
/-- Defining formula for `schurCoeffD`. -/
theorem schurCoeffD_def (a : Fin 4 → ℝ) :
    schurCoeffD a = -(8 / 3 : ℝ) • (schurZeta1 a - schurZeta2 a) := (rfl)

private theorem qk_conj_mul (x y : ℍ[ℝ]) :
    qk * (x * y) * star qk = (qk * x * star qk) * (qk * y * star qk) := by
  ext <;> simp [qk_def] <;> ring
private theorem qk_conj_star (x : ℍ[ℝ]) : qk * star x * star qk = star (qk * x * star qk) := by
  ext <;> simp [qk_def]
private theorem qk_conj_invol (x : ℍ[ℝ]) : qk * (star qk * x * qk) * star qk = x := by
  ext <;> simp [qk_def]
private theorem qk_conj_inv {x : ℍ[ℝ]} (hx : x ≠ 0) :
    qk * x⁻¹ * star qk = (qk * x * star qk)⁻¹ := by
  have h1 : qk * x * star qk ≠ 0 := fun h0 ↦ by
    have h2 : star qk * (qk * x * star qk) * qk = x := by ext <;> simp [qk_def]
    rw [h0, mul_zero, zero_mul] at h2; exact hx h2.symm
  apply mul_left_cancel₀ h1
  rw [mul_inv_cancel₀ h1, ← qk_conj_mul, mul_inv_cancel₀ hx, mul_one]; ext <;> simp [qk_def]

/-- Closed four-term quaternionic form of $\mathcal{S}(\mathbf{a})$ on $N N_3 \ne 0$:
$\mathcal{S}\eta = \mathcal{A}\eta + \eta\mathcal{B} + \mathcal{C}\bar\eta + \bar\eta\mathcal{D}$.
-/
theorem schurOp_eq_four_term (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) (η : ℍ[ℝ]) :
    schurOp a η = schurCoeffA a * η + η * schurCoeffB a +
      schurCoeffC a * star η + star η * schurCoeffD a := by
  have hz1 : qk * (qHatQuat a)⁻¹ * star qk = schurZeta1 a :=
    qk_conj_inv (qHatQuat_ne_zero_of_invN_ne_zero hN)
  have hz2 : qk * (qHatQuat a + 3)⁻¹ * star qk = schurZeta2 a := by
    rw [qk_conj_inv (qHatQuat_add_three_ne_zero_of_invN3_ne_zero hN3), schurZeta2]
    congr 1; rw [mul_add, add_mul, show qk * (3 : ℍ[ℝ]) * star qk = 3 by
      rw [three_quat]; ext <;> simp [qk_def], add_comm]
  have hsz1 : qk * star (qHatQuat a)⁻¹ * star qk = star (schurZeta1 a) := by
    rw [qk_conj_star, hz1]
  set ξ : ℍ[ℝ] := star qk * star η * qk
  have hξ : qk * ξ * star qk = star η := qk_conj_invol (star η)
  have hsξ : qk * star ξ * star qk = η := by rw [qk_conj_star, hξ, star_star]
  have hS : ∑ j : Fin 3, star (qImagBasis j) * hA0 η j = (-4 : ℝ) • ξ - (8 : ℝ) • star ξ := by
    have hterm : ∀ j : Fin 3,
        star (qImagBasis j) * hA0 η j = (4 : ℝ) • (qImagBasis j * ξ * qImagBasis j) := fun j ↦ by
      simp only [hA0_apply, star_qImagBasis, ξ, mul_smul_comm, neg_mul, smul_neg, ← mul_assoc]
      rw [← neg_smul]; norm_num
    simp_rw [hterm, ← Finset.smul_sum, sum_qImagBasis_mul_mul]; module
  set δ : ℍ[ℝ] := (qHatQuat a)⁻¹ - (qHatQuat a + 3)⁻¹
  have hδ : qk * δ * star qk = schurZeta1 a - schurZeta2 a := by
    simp only [δ, mul_sub, sub_mul, hz1, hz2]
  have hsδ : qk * star δ * star qk = star (schurZeta1 a) - star (schurZeta2 a) := by
    rw [qk_conj_star, hδ, star_sub]
  have hPAAInv : ∀ i : Fin 3, PAAInv a (hA0 η) i = (4 : ℝ) • (ξ * qImagBasis i * (qHatQuat a)⁻¹) +
      (1 / 3 : ℝ) • (qImagBasis i * ((-4 : ℝ) • ξ - (8 : ℝ) • star ξ) * δ) := fun i ↦ by
    rw [PAAInv_apply_decomp, projU0_apply, projU3_apply, hS, hA0_apply]
    simp only [ξ, δ, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
  have hinner : ∑ i : Fin 3, star (PAAInv a (hA0 η) i * qImagBasis i) =
      (-4 : ℝ) • ((star (qHatQuat a)⁻¹ + (2 : ℝ) • (qHatQuat a)⁻¹) * star ξ) +
        (1 / 3 : ℝ) • ((4 : ℝ) • (star δ * star ξ) + (8 : ℝ) • (star δ * ξ) +
          (8 : ℝ) • (ξ * δ) + (16 : ℝ) • (star ξ * δ)) := by
    have hterm : ∀ i : Fin 3, star (PAAInv a (hA0 η) i * qImagBasis i) =
        (4 : ℝ) • (qImagBasis i * star (qHatQuat a)⁻¹ * qImagBasis i) * star ξ + (1 / 3 : ℝ) •
          (qImagBasis i * (star δ * ((-4 : ℝ) • star ξ - (8 : ℝ) • ξ)) * qImagBasis i) := fun i ↦ by
      rw [hPAAInv i, add_mul, star_add]; congr 1 <;>
        simp only [smul_mul_assoc, star_smul_quat, star_mul, star_sub, star_star, star_qImagBasis,
          mul_neg, neg_mul, neg_neg, mul_assoc]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.smul_sum,
      sum_qImagBasis_mul_mul]
    simp only [star_sub, star_mul, star_smul_quat, star_star, mul_sub, sub_mul, add_mul, neg_mul,
      smul_mul_assoc, mul_smul_comm]; module
  have hh0A : h0A (PAAInv a (hA0 η)) =
      (-4 : ℝ) • ((star (schurZeta1 a) + (2 : ℝ) • schurZeta1 a) * η) +
        (1 / 3 : ℝ) • ((4 : ℝ) • ((star (schurZeta1 a) - star (schurZeta2 a)) * η) +
          (8 : ℝ) • ((star (schurZeta1 a) - star (schurZeta2 a)) * star η) +
          (8 : ℝ) • (star η * (schurZeta1 a - schurZeta2 a)) +
          (16 : ℝ) • (η * (schurZeta1 a - schurZeta2 a))) := by
    rw [h0A_apply, hinner]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, qk_conj_mul,
      hsz1, hz1, hsξ, hξ, hsδ, hδ]
  have hP00 : P00 a η = (-2 : ℝ) • η - (2 : ℝ) • star η - η * qHatQuat a := by
    ext <;> simp [P00_apply, h00_apply]; ring
  have h2m : ∀ q : ℍ[ℝ], (-2 : ℍ[ℝ]) * q = (-2 : ℝ) • q := fun q ↦ by rw [two_quat]; ext <;> simp
  change P00 a η - h0A (PAAInv a (hA0 η)) = _; rw [hP00, hh0A]
  simp only [schurCoeffA, schurCoeffB, schurCoeffC, schurCoeffD, add_mul, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_neg, h2m]; module

private theorem PAA_PAAInv_apply (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0)
    (θ : Fin 3 → ℍ[ℝ]) : PAA a (PAAInv a θ) = θ := DFunLike.congr_fun (PAA_comp_PAAInv a hN hN3) θ
private theorem PAAInv_PAA_apply (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0)
    (θ : Fin 3 → ℍ[ℝ]) : PAAInv a (PAA a θ) = θ := DFunLike.congr_fun (PAAInv_comp_PAA a hN hN3) θ
private theorem ker_fixedSector_fst_eq (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0)
    {x : (Fin 3 → ℍ[ℝ]) × ℍ[ℝ]} (hx : x ∈ LinearMap.ker (fixedSectorBlockOp a)) :
    x.1 = -PAAInv a (hA0 x.2) := by
  have h1 : PAA a x.1 + hA0 x.2 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have h := congrArg (PAAInv a) h1
  rw [map_add, map_zero, PAAInv_PAA_apply a hN hN3] at h; exact eq_neg_of_add_eq_zero_left h
private theorem ker_fixedSector_to_schur (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0)
    {x : (Fin 3 → ℍ[ℝ]) × ℍ[ℝ]} (hx : x ∈ LinearMap.ker (fixedSectorBlockOp a)) :
    x.2 ∈ LinearMap.ker (schurOp a) := by
  have h2 : h0A x.1 + P00 a x.2 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  rw [ker_fixedSector_fst_eq a hN hN3 hx, map_neg] at h2
  rw [LinearMap.mem_ker, schurOp, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← h2]; abel
private theorem ker_schur_to_fixedSector (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0)
    {η : ℍ[ℝ]} (hη : η ∈ LinearMap.ker (schurOp a)) :
    (-PAAInv a (hA0 η), η) ∈ LinearMap.ker (fixedSectorBlockOp a) := by
  have hy : P00 a η - h0A (PAAInv a (hA0 η)) = 0 := LinearMap.mem_ker.mp hη
  rw [LinearMap.mem_ker]; refine Prod.ext ?_ ?_
  · simp only [fixedSectorBlockOp, LinearMap.coe_mk, AddHom.coe_mk, map_neg,
      PAA_PAAInv_apply a hN hN3, neg_add_cancel, Prod.fst_zero]
  · simp only [fixedSectorBlockOp, LinearMap.coe_mk, AddHom.coe_mk, map_neg, Prod.snd_zero]
    rw [← hy]; abel
private noncomputable def kerFixedSectorToSchurLM (a : Fin 4 → ℝ) (hN : invN a ≠ 0)
    (hN3 : invN3 a ≠ 0) :
    LinearMap.ker (fixedSectorBlockOp a) →ₗ[ℝ] LinearMap.ker (schurOp a) where
  toFun x := ⟨x.1.2, ker_fixedSector_to_schur a hN hN3 x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private noncomputable def kerSchurToFixedSectorLM (a : Fin 4 → ℝ) (hN : invN a ≠ 0)
    (hN3 : invN3 a ≠ 0) :
    LinearMap.ker (schurOp a) →ₗ[ℝ] LinearMap.ker (fixedSectorBlockOp a) where
  toFun y := ⟨(-PAAInv a (hA0 y.1), y.1), ker_schur_to_fixedSector a hN hN3 y.2⟩
  map_add' _ _ := Subtype.ext <| Prod.ext
    (by simp only [Submodule.coe_add, Prod.fst_add, map_add, neg_add]) rfl
  map_smul' _ _ := Subtype.ext <| Prod.ext
    (by simp only [SetLike.val_smul, Prod.smul_fst, map_smul, smul_neg, RingHom.id_apply]) rfl

/-- Equivalence of kernels $\ker(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) \simeq_{\mathbb{R}}
\ker(\mathcal{S}(\mathbf{a}))$ on $N N_3 \ne 0$. -/
noncomputable def kerFixedSectorEquivKerSchur (a : Fin 4 → ℝ) (hN : invN a ≠ 0)
    (hN3 : invN3 a ≠ 0) :
    LinearMap.ker (fixedSectorBlockOp a) ≃ₗ[ℝ] LinearMap.ker (schurOp a) :=
  LinearEquiv.ofLinearMap (kerFixedSectorToSchurLM a hN hN3) (kerSchurToFixedSectorLM a hN hN3)
    (LinearMap.ext fun _ ↦ Subtype.ext rfl)
    (LinearMap.ext fun x ↦ by
      apply Subtype.ext
      simp only [LinearMap.comp_apply, LinearMap.id_apply, kerFixedSectorToSchurLM,
        kerSchurToFixedSectorLM, LinearMap.coe_mk, AddHom.coe_mk]
      exact Prod.ext (ker_fixedSector_fst_eq a hN hN3 x.2).symm rfl)
/-- Evaluation formula for `kerFixedSectorEquivKerSchur`. -/
@[simp, grind =] theorem kerFixedSectorEquivKerSchur_apply (a : Fin 4 → ℝ) (hN : invN a ≠ 0)
    (hN3 : invN3 a ≠ 0) (x : LinearMap.ker (fixedSectorBlockOp a)) :
    (kerFixedSectorEquivKerSchur a hN hN3 x : ℍ[ℝ]) = x.1.2 := (rfl)
/-- Evaluation formula for the inverse of `kerFixedSectorEquivKerSchur`. -/
@[simp, grind =] theorem kerFixedSectorEquivKerSchur_symm_apply (a : Fin 4 → ℝ) (hN : invN a ≠ 0)
    (hN3 : invN3 a ≠ 0) (y : LinearMap.ker (schurOp a)) :
    ((kerFixedSectorEquivKerSchur a hN hN3).symm y : (Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) =
      (-PAAInv a (hA0 y.1), y.1) := (rfl)

/-- Standard real basis of $\mathbb{H}^3$ indexed by $\mathrm{Fin}\,4 \times \mathrm{Fin}\,3$. -/
noncomputable def h3RealBasis : Module.Basis (Fin 4 × Fin 3) ℝ (Fin 3 → ℍ[ℝ]) :=
  (Pi.basisFun ℝ (Fin 4 × Fin 3)).map (Quaternion.vecToRealLinearEquiv ℝ (Fin 3)).symm
/-- Defining formula for `h3RealBasis`. -/
theorem h3RealBasis_def :
    h3RealBasis =
      (Pi.basisFun ℝ (Fin 4 × Fin 3)).map (Quaternion.vecToRealLinearEquiv ℝ (Fin 3)).symm := (rfl)

/-- Standard real basis of $\mathbb{H}^3 \times \mathbb{H}$ obtained as the product of
`h3RealBasis` and `qRealBasis`. -/
noncomputable def w1RealBasis :
    Module.Basis ((Fin 4 × Fin 3) ⊕ Fin 4) ℝ ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) :=
  h3RealBasis.prod qRealBasis
/-- Defining formula for `w1RealBasis`. -/
theorem w1RealBasis_def : w1RealBasis = h3RealBasis.prod qRealBasis := (rfl)

private def lowerBlockOp (C : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]) :
    ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) →ₗ[ℝ] ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) where
  toFun x := (x.1, C x.1 + x.2)
  map_add' _ _ := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' _ _ := Prod.ext rfl (by simp)
private def upperBlockOp (B : ℍ[ℝ] →ₗ[ℝ] (Fin 3 → ℍ[ℝ])) :
    ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) →ₗ[ℝ] ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) where
  toFun x := (x.1 + B x.2, x.2)
  map_add' _ _ := Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel) rfl
  map_smul' _ _ := Prod.ext (by simp) rfl
private theorem det_lower_block (C : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]) :
    LinearMap.det (lowerBlockOp C) = 1 := by
  rw [← LinearMap.det_toMatrix w1RealBasis (lowerBlockOp C)]
  have hm : LinearMap.toMatrix w1RealBasis w1RealBasis (lowerBlockOp C) =
      Matrix.fromBlocks (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ) 0
        (LinearMap.toMatrix h3RealBasis qRealBasis C) (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext r s; rcases r with i | i <;> rcases s with j | j <;>
      simp [lowerBlockOp, w1RealBasis, LinearMap.toMatrix_apply, Matrix.one_apply,
        Finsupp.single_apply, eq_comm, -qRealBasis_apply]
  rw [hm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
private theorem det_upper_block (B : ℍ[ℝ] →ₗ[ℝ] (Fin 3 → ℍ[ℝ])) :
    LinearMap.det (upperBlockOp B) = 1 := by
  rw [← LinearMap.det_toMatrix w1RealBasis (upperBlockOp B)]
  have hm : LinearMap.toMatrix w1RealBasis w1RealBasis (upperBlockOp B) =
      Matrix.fromBlocks (1 : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ)
        (LinearMap.toMatrix qRealBasis h3RealBasis B) 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext r s; rcases r with i | i <;> rcases s with j | j <;>
      simp [upperBlockOp, w1RealBasis, LinearMap.toMatrix_apply, Matrix.one_apply,
        Finsupp.single_apply, eq_comm, -qRealBasis_apply]
  rw [hm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
private theorem det_prod_block (A : (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] (Fin 3 → ℍ[ℝ])) (D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :
    LinearMap.det (LinearMap.prodMap A D) = LinearMap.det A * LinearMap.det D := by
  rw [← LinearMap.det_toMatrix w1RealBasis, ← LinearMap.det_toMatrix h3RealBasis A,
    ← LinearMap.det_toMatrix qRealBasis D]
  have hm : LinearMap.toMatrix w1RealBasis w1RealBasis (LinearMap.prodMap A D) =
      Matrix.fromBlocks (LinearMap.toMatrix h3RealBasis h3RealBasis A) 0 0
        (LinearMap.toMatrix qRealBasis qRealBasis D) := by
    ext r s; rcases r with i | i <;> rcases s with j | j <;>
      simp [w1RealBasis, LinearMap.toMatrix_apply, -qRealBasis_apply]
  rw [hm, Matrix.det_fromBlocks_zero₂₁]

/-- Block Schur determinant factorization on $N N_3 \ne 0$:
$\det(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) = N^4 N_3^2 \det_{\mathbb{R}} \mathcal{S}(\mathbf{a})$. -/
theorem det_fixedSectorBlockOp_eq_schur (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    LinearMap.det (fixedSectorBlockOp a) =
      (invN a) ^ 4 * (invN3 a) ^ 2 * LinearMap.det (schurOp a) := by
  have hfact : fixedSectorBlockOp a =
      lowerBlockOp (h0A ∘ₗ PAAInv a) ∘ₗ (LinearMap.prodMap (PAA a) (schurOp a)) ∘ₗ
        upperBlockOp (PAAInv a ∘ₗ hA0) := by
    refine LinearMap.ext fun ⟨θ, η⟩ ↦ Prod.ext ?_ ?_
    · simp only [fixedSectorBlockOp, lowerBlockOp, upperBlockOp, LinearMap.comp_apply,
        LinearMap.prodMap_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        PAA_PAAInv_apply a hN hN3]
    · simp only [fixedSectorBlockOp, lowerBlockOp, upperBlockOp, schurOp, LinearMap.comp_apply,
        LinearMap.prodMap_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
        PAAInv_PAA_apply a hN hN3, map_add]; abel
  rw [hfact, LinearMap.det_comp, LinearMap.det_comp, det_lower_block, det_upper_block,
    det_prod_block, det_PAA, one_mul, mul_one]

/-- The $4 \times 4$ real matrix of $\mathcal{S}(\mathbf{a})$ in
$(1, \mathbf{i}, \mathbf{j}, \mathbf{k})$. -/
noncomputable def schurMat (a : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix qRealBasis qRealBasis (schurOp a)
/-- Defining formula for `schurMat`. -/
theorem schurMat_def (a : Fin 4 → ℝ) :
    schurMat a = LinearMap.toMatrix qRealBasis qRealBasis (schurOp a) := (rfl)
/-- Scalar diagonal entry $d_0(\mathbf{a}) = -4 - a_0 + \frac{12(a_0+3)}{N_3}$. -/
noncomputable def d0 (a : Fin 4 → ℝ) : ℝ := -4 - a 0 + 12 * (a 0 + 3) / invN3 a
/-- Defining formula for `d0`. -/
theorem d0_def (a : Fin 4 → ℝ) : d0 a = -4 - a 0 + 12 * (a 0 + 3) / invN3 a := (rfl)
/-- Imaginary diagonal entry
$d_1(\mathbf{a}) = -a_0 + \frac{32 a_0}{3 N} + \frac{4(a_0+3)}{3 N_3}$. -/
noncomputable def d1 (a : Fin 4 → ℝ) : ℝ :=
  -a 0 + 32 * a 0 / (3 * invN a) + 4 * (a 0 + 3) / (3 * invN3 a)
/-- Defining formula for `d1`. -/
theorem d1_def (a : Fin 4 → ℝ) :
    d1 a = -a 0 + 32 * a 0 / (3 * invN a) + 4 * (a 0 + 3) / (3 * invN3 a) := (rfl)
/-- Rational multiplier $\nu(\mathbf{a}) = \frac{4}{3}(\frac{4}{N} - \frac{1}{N_3})$. -/
noncomputable def nuCoeff (a : Fin 4 → ℝ) : ℝ := (4 / 3 : ℝ) * (4 / invN a - 1 / invN3 a)
/-- Defining formula for `nuCoeff`. -/
theorem nuCoeff_def (a : Fin 4 → ℝ) :
    nuCoeff a = (4 / 3 : ℝ) * (4 / invN a - 1 / invN3 a) := (rfl)
/-- First skew vector $\mathbf{w}(\mathbf{a}) = -\mathbf{p} + \frac{4}{N_3}\mathbf{m}$. -/
noncomputable def wVec (a : Fin 4 → ℝ) : Fin 3 → ℝ := -pVec a + (4 / invN3 a) • mVec a
/-- Defining formula for `wVec`. -/
theorem wVec_def (a : Fin 4 → ℝ) : wVec a = -pVec a + (4 / invN3 a) • mVec a := (rfl)
/-- Second skew vector $\mathbf{k}(\mathbf{a}) = \mathbf{p} + \nu(\mathbf{a})\mathbf{m}$. -/
noncomputable def kVec (a : Fin 4 → ℝ) : Fin 3 → ℝ := pVec a + nuCoeff a • mVec a
/-- Defining formula for `kVec`. -/
theorem kVec_def (a : Fin 4 → ℝ) : kVec a = pVec a + nuCoeff a • mVec a := (rfl)

private theorem toMatrix_four_term (A B C D : ℍ[ℝ]) (f : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
    (hf : ∀ η, f η = A * η + η * B + C * star η + star η * D)
    (hCD : C.imI = -D.imI ∧ C.imJ = -D.imJ ∧ C.imK = -D.imK) :
    LinearMap.toMatrix qRealBasis qRealBasis f =
      Matrix.diagPlusSkew4 (A + B + C + D).re (A + B - C - D).re
        ![(A + B).imI, (A + B).imJ, (A + B).imK]
        ![(A - B - (2 : ℝ) • C).imI, (A - B - (2 : ℝ) • C).imJ,
          (A - B - (2 : ℝ) • C).imK] := by
  ext i j; rw [LinearMap.toMatrix_apply, qRealBasis_def, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i <;> fin_cases j <;>
    simp [QuaternionAlgebra.basisOneIJK, hf, Matrix.diagPlusSkew4_def] <;>
    linarith [hCD.1, hCD.2.1, hCD.2.2]

/-- On $N N_3 \ne 0$, the real matrix of $\mathcal{S}(\mathbf{a})$ equals
$\mathrm{diagPlusSkew4}(d_0, d_1, \mathbf{w}, \mathbf{k})$. -/
theorem schurMat_eq_diagPlusSkew4 (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    schurMat a = Matrix.diagPlusSkew4 (d0 a) (d1 a) (wVec a) (kVec a) := by
  have hz1 : schurZeta1 a = (invN a)⁻¹ • qCheckQuat a := inv_qk_mul_qHatQuat_mul_star_qk a
  have hz2 : schurZeta2 a = (invN3 a)⁻¹ • (qCheckQuat a + 3) :=
    inv_three_add_qk_mul_qHatQuat_mul_star_qk a
  have hCD : (schurCoeffC a).imI = -(schurCoeffD a).imI ∧
      (schurCoeffC a).imJ = -(schurCoeffD a).imJ ∧
      (schurCoeffC a).imK = -(schurCoeffD a).imK := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [schurCoeffC, schurCoeffD, hz1, hz2, two_quat, three_quat, qCheckQuat_def] <;> ring
  rw [schurMat_def, toMatrix_four_term (schurCoeffA a) (schurCoeffB a) (schurCoeffC a)
    (schurCoeffD a) (schurOp a) (schurOp_eq_four_term a hN hN3) hCD]
  congr 1
  · simp [schurCoeffA, schurCoeffB, schurCoeffC, schurCoeffD, hz1, hz2, two_quat, three_quat,
      qHatQuat_def, qCheckQuat_def, d0]; ring
  · simp [schurCoeffA, schurCoeffB, schurCoeffC, schurCoeffD, hz1, hz2, two_quat, three_quat,
      qHatQuat_def, qCheckQuat_def, d1]; ring
  · funext i; fin_cases i <;>
      simp [schurCoeffA, schurCoeffB, hz1, hz2, two_quat, three_quat, qHatQuat_def,
        qCheckQuat_def, wVec, pVec_def, mVec_def] <;> ring
  · funext i; fin_cases i <;>
      simp [schurCoeffA, schurCoeffB, schurCoeffC, hz1, hz2, two_quat, three_quat, qHatQuat_def,
        qCheckQuat_def, kVec, nuCoeff, pVec_def, mVec_def] <;> ring

/-- Explicit Schur-complement determinant formula on $N N_3 \ne 0$:
$\det_{\mathbb{R}}\mathcal{S} = d_0 d_1^3 + d_1^2 |\mathbf{w}|^2 + d_0 d_1 |\mathbf{k}|^2 +
(\mathbf{w} \cdot \mathbf{k})^2$. -/
theorem det_schurOp_eq (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    LinearMap.det (schurOp a) =
      d0 a * (d1 a) ^ 3 + (d1 a) ^ 2 * (wVec a ⬝ᵥ wVec a) +
        d0 a * d1 a * (kVec a ⬝ᵥ kVec a) + (wVec a ⬝ᵥ kVec a) ^ 2 := by
  rw [← LinearMap.det_toMatrix qRealBasis (schurOp a), ← schurMat_def,
    schurMat_eq_diagPlusSkew4 a hN hN3, Matrix.det_diagPlusSkew4]

end SchurReduction

end Papers.arxiv_2610_26613
