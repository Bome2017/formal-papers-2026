module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.RealSpectrum
public import Papers.arxiv_2606_08299.SU3Reduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The $\mathbf{12}$-Block and $\mathbf{1}^{\oplus 4}$-Block of $H_{u, Q}$

Formalizes Sections 6.1–6.2 and the $\mathbf{1}^{\oplus 4}$-block kernel analysis of Section 7
of Grigorian (arXiv:2606.08299):
- Lemma `lem:twelve-block` (`opH_on_su3BlockTwelve`, `opH_comp_opH_on_su3BlockTwelve`,
  `eq_zero_of_opH_eq_smul_su3BlockTwelve`, `ker_opH_inf_su3BlockTwelve_eq_bot`): on $\mathbf{12}$,
  $H_{u, Q} = -Q R_{\hat u}$ satisfies $H_{u, Q}^2 = -Q^2 \mathrm{id}$, hence has no real
  eigenvalues for $Q \neq 0$.
- Remark `rem:one-block-basis-not-orthonormal` (`etaVec`, `inner_etaVec_eq_zero`,
  `norm_sq_oneBlock_lincomb`, `etaBasis`): orthogonal basis $(\eta_1, \eta_2, \eta_3, \eta_4)$ of
  $\mathbf{1}^{\oplus 4}$ with squared norms $(1, 7, 6, 6/7)$.
- Lemma `lem:one-block` (`oneBlockRuMatrix`, `oneBlockMatrix`, `opH_oneBlock_coords`,
  `opH_etaBasis_eq_mulVec`, `opH_restrict_su3BlockOne_toMatrix`): explicit $4 \times 4$ matrix
  $M_{\mathbf{1}}(Q)$ of $H_{u, Q}$ on $\mathbf{1}^{\oplus 4}$.
- Corollary `cor:one-block-quartic` and Section 7 kernel vector $v_1(\mu, Q)$ (`quarticPoly`,
  `det_oneBlockMatrix_sub_smul`, `quarticPoly_zero_Q`, `exists_nonzero_mem_su3BlockOne_opH_iff`,
  `v1Coords`, `v1Vec`, `det_oneBlockMinor`, `mem_ker_opH_su3BlockOne_iff`,
  `ker_opH_inf_su3BlockOne_eq_span`, `finrank_ker_opH_inf_su3BlockOne`,
  `ker_opH_inf_su3BlockOne_eq_bot`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Matrix Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section TwelveBlock

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)

/-- The $\mathrm{SU}(3)$-irreducible summand $\mathbf{12}$ lies inside the $G_2$-summand
$\mathbf{27}$. -/
theorem su3BlockTwelve_le_g2Rep27 (u : V) : su3BlockTwelve iso u ≤ g2Rep27 iso := by
  intro w hw
  rw [su3BlockTwelve_def] at hw
  obtain ⟨s, hs, rfl⟩ := hw
  rw [SetLike.mem_coe, mem_su3TwelveSymm_iff] at hs
  exact (mem_g2Rep27_iff iso).mpr ⟨s, hs.1, by simp⟩

/-- **Lemma `lem:twelve-block`** (`eq:twelve-block-H`): on $\mathbf{12}$,
$H_{u, Q}(w) = -Q R_{\hat u}(w)$. -/
theorem opH_on_su3BlockTwelve {u : V} (Q : ℝ) {w : octW V} (hw : w ∈ su3BlockTwelve iso u) :
    opH iso u Q w = (-Q) • rightMulW V (iso u).1 w := by
  rw [opH_apply, structureOp_on_g2Rep27 iso (su3BlockTwelve_le_g2Rep27 iso u hw), zero_sub,
    neg_smul]

/-- The $\mathbf{12}$-block is invariant under $H_{u, Q}$. -/
theorem opH_mem_su3BlockTwelve {u : V} (Q : ℝ) {w : octW V} (hw : w ∈ su3BlockTwelve iso u) :
    opH iso u Q w ∈ su3BlockTwelve iso u := by
  rw [opH_on_su3BlockTwelve iso Q hw]
  exact (su3BlockTwelve iso u).smul_mem (-Q) (rightMulW_mem_su3BlockTwelve iso u hw)

/-- For a unit vector $u \in V$, right multiplication by $\hat u$ squares to $-\mathrm{id}$ on
$W$. -/
theorem rightMulW_comp_rightMulW_unit {u : V} (hu : ‖u‖ = 1) (w : octW V) :
    rightMulW V (iso u).1 (rightMulW V (iso u).1 w) = -w :=
  rightMulW_rightMulW_of_unit (iso u).2 (by change ‖iso u‖ = 1; exact (iso.norm_map u).trans hu) w

/-- On $\mathbf{12}$, $H_{u, Q}^2 = -Q^2 \mathrm{id}$ for any unit vector $u \in V$. -/
theorem opH_comp_opH_on_su3BlockTwelve {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {w : octW V}
    (hw : w ∈ su3BlockTwelve iso u) :
    opH iso u Q (opH iso u Q w) = -(Q ^ 2) • w := by
  rw [opH_on_su3BlockTwelve iso Q (opH_mem_su3BlockTwelve iso Q hw),
    opH_on_su3BlockTwelve iso Q hw, map_smul, rightMulW_comp_rightMulW_unit iso hu w,
    smul_neg, smul_neg, smul_smul, neg_mul_neg, ← sq, neg_smul]

/-- **Lemma `lem:twelve-block`**: for $Q \neq 0$, $H_{u, Q}$ has no real eigenvalues on the
$\mathbf{12}$-block. -/
theorem eq_zero_of_opH_eq_smul_su3BlockTwelve {u : V} (hu : ‖u‖ = 1) {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ)
    {w : octW V} (hw : w ∈ su3BlockTwelve iso u) (heig : opH iso u Q w = μ • w) : w = 0 := by
  have h2 : -(Q ^ 2) • w = (μ ^ 2) • w := by
    rw [← opH_comp_opH_on_su3BlockTwelve iso hu Q hw, heig, map_smul, heig, smul_smul, sq]
  have h0 : (μ ^ 2 + Q ^ 2) • w = 0 := by
    rw [add_smul, ← h2, neg_smul, neg_add_cancel]
  have hpos : μ ^ 2 + Q ^ 2 ≠ 0 := by positivity
  exact (smul_eq_zero.mp h0).resolve_left hpos

/-- For $Q \neq 0$, the $\mu$-eigenspace of $H_{u, Q}$ meets $\mathbf{12}$ trivially. -/
theorem ker_opH_inf_su3BlockTwelve_eq_bot {u : V} (hu : ‖u‖ = 1) {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockTwelve iso u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hker, hw⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hker
  exact eq_zero_of_opH_eq_smul_su3BlockTwelve iso hu hQ μ hw hker

end TwelveBlock

section OneBlockMatrix

/-- The $4 \times 4$ matrix $[R_{\hat u}]_{\mathbf{1}^{\oplus 4}}$ (`eq:one-block-Ru-matrix`) in
the ordered basis $(\eta_1, \eta_2, \eta_3, \eta_4)$. -/
def oneBlockRuMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, -(6 / 7 : ℝ);
     1 / 7, 0, -(6 / 7), 0;
     0, 1, 0, -(1 / 7);
     1, 0, 1, 0]

theorem oneBlockRuMatrix_def :
    oneBlockRuMatrix =
      !![0, -1, 0, -(6 / 7 : ℝ);
         1 / 7, 0, -(6 / 7), 0;
         0, 1, 0, -(1 / 7);
         1, 0, 1, 0] := by
  simp only [oneBlockRuMatrix]

/-- The $4 \times 4$ matrix $M_{\mathbf{1}}(Q)$ (`eq:one-block-matrix`) representing $H_{u, Q}$ on
the $\mathbf{1}^{\oplus 4}$-block in the basis $(\eta_1, \eta_2, \eta_3, \eta_4)$. -/
def oneBlockMatrix (Q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, Q, 6, (6 / 7 : ℝ) * Q;
     -(1 / 7) * Q, -7, (6 / 7) * Q, 0;
     1, -Q, 2, (1 / 7) * Q;
     -Q, 0, -Q, 0]

theorem oneBlockMatrix_def (Q : ℝ) :
    oneBlockMatrix Q =
      !![-1, Q, 6, (6 / 7 : ℝ) * Q;
         -(1 / 7) * Q, -7, (6 / 7) * Q, 0;
         1, -Q, 2, (1 / 7) * Q;
         -Q, 0, -Q, 0] := by
  simp only [oneBlockMatrix]

/-- The characteristic quartic polynomial $p_{\mathbf{1}}(\mu, Q)$ (`eq:one-block-quartic`) of
the $\mathbf{1}^{\oplus 4}$-block. -/
def quarticPoly (μ Q : ℝ) : ℝ :=
  μ ^ 4 + 6 * μ ^ 3 + (2 * Q ^ 2 - 15) * μ ^ 2 + (6 * Q ^ 2 - 56) * μ + Q ^ 4 + Q ^ 2

theorem quarticPoly_def (μ Q : ℝ) :
    quarticPoly μ Q =
      μ ^ 4 + 6 * μ ^ 3 + (2 * Q ^ 2 - 15) * μ ^ 2 + (6 * Q ^ 2 - 56) * μ + Q ^ 4 + Q ^ 2 := by
  simp only [quarticPoly]

/-- Characteristic determinant of $M_{\mathbf{1}}(Q)$ (`cor:one-block-quartic`). -/
theorem det_oneBlockMatrix_sub_smul (μ Q : ℝ) :
    (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = quarticPoly μ Q := by
  rw [oneBlockMatrix_def, quarticPoly_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num
  ring

/-- Consistency check at $Q = 0$: $p_{\mathbf{1}}(\mu, 0) = \mu(\mu + 7)(\mu^2 - \mu - 8)$. -/
theorem quarticPoly_zero_Q (μ : ℝ) :
    quarticPoly μ 0 = μ * (μ + 7) * (μ ^ 2 - μ - 8) := by
  rw [quarticPoly_def]
  ring

/-- Explicit coordinate vector $(x_1, x_2, x_3, x_4)$ of the $\mathbf{1}^{\oplus 4}$-block kernel
vector $v_1(\mu, Q)$ in Section 7. -/
def v1Coords (μ Q : ℝ) : Fin 4 → ℝ :=
  ![6 * (Q ^ 2 - μ ^ 2 - 7 * μ),
    -(6 * Q / 7) * (Q ^ 2 + μ ^ 2),
    -(Q ^ 2 * (μ + 6) + μ * (μ + 1) * (μ + 7)),
    Q * (Q ^ 2 + (μ + 7) ^ 2)]

theorem v1Coords_def (μ Q : ℝ) :
    v1Coords μ Q =
      ![6 * (Q ^ 2 - μ ^ 2 - 7 * μ),
        -(6 * Q / 7) * (Q ^ 2 + μ ^ 2),
        -(Q ^ 2 * (μ + 6) + μ * (μ + 1) * (μ + 7)),
        Q * (Q ^ 2 + (μ + 7) ^ 2)] := by
  simp only [v1Coords]

@[simp] theorem v1Coords_zero (μ Q : ℝ) :
    v1Coords μ Q 0 = 6 * (Q ^ 2 - μ ^ 2 - 7 * μ) := by
  simp [v1Coords_def]

@[simp] theorem v1Coords_one (μ Q : ℝ) :
    v1Coords μ Q 1 = -(6 * Q / 7) * (Q ^ 2 + μ ^ 2) := by
  simp [v1Coords_def]

@[simp] theorem v1Coords_two (μ Q : ℝ) :
    v1Coords μ Q 2 = -(Q ^ 2 * (μ + 6) + μ * (μ + 1) * (μ + 7)) := by
  simp [v1Coords_def]

@[simp] theorem v1Coords_three (μ Q : ℝ) :
    v1Coords μ Q 3 = Q * (Q ^ 2 + (μ + 7) ^ 2) := by
  simp [v1Coords_def]

/-- For $Q \neq 0$, the fourth coordinate $x_4 = Q(Q^2 + (\mu + 7)^2)$ of $v_1(\mu, Q)$ is
nonzero. -/
theorem v1Coords_three_ne_zero {μ Q : ℝ} (hQ : Q ≠ 0) : v1Coords μ Q 3 ≠ 0 := by
  rw [v1Coords_three]
  have hpos : Q ^ 2 + (μ + 7) ^ 2 ≠ 0 := by positivity
  exact mul_ne_zero hQ hpos

/-- On the quartic locus $p_{\mathbf{1}}(\mu, Q) = 0$, $(M_{\mathbf{1}}(Q) - \mu I) v_1(\mu, Q)
= 0$. -/
theorem oneBlockMatrix_sub_mulVec_v1Coords {μ Q : ℝ} (hq : quarticPoly μ Q = 0) :
    (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v1Coords μ Q = 0 := by
  rw [quarticPoly_def] at hq
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;>
    simp only [oneBlockMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, v1Coords_zero, v1Coords_one,
      v1Coords_two, v1Coords_three, Pi.zero_apply] <;>
    norm_num <;>
    linarith

/-- The $3 \times 3$ submatrix of $M_{\mathbf{1}}(Q) - \mu I$ on rows $(0, 2, 3)$ and columns
$(0, 1, 2)$. -/
def oneBlockMinor (μ Q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).submatrix ![0, 2, 3] ![0, 1, 2]

theorem oneBlockMinor_def (μ Q : ℝ) :
    oneBlockMinor μ Q =
      (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).submatrix
        ![0, 2, 3] ![0, 1, 2] := by
  simp only [oneBlockMinor]

/-- The $3 \times 3$ minor on rows $(0, 2, 3)$ and columns $(0, 1, 2)$ of $M_{\mathbf{1}}(Q) -
\mu I$ has determinant $-8 Q^2$, independent of $\mu$. -/
theorem det_oneBlockMinor (μ Q : ℝ) : (oneBlockMinor μ Q).det = -8 * Q ^ 2 := by
  rw [oneBlockMinor_def, oneBlockMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue]
  norm_num
  ring

private theorem mulVec_eq_zero_of_last_eq_zero {μ Q : ℝ} (hQ : Q ≠ 0) {d : Fin 4 → ℝ}
    (hd : (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ d = 0)
    (hd3 : d 3 = 0) : d = 0 := by
  let d' : Fin 3 → ℝ := fun j ↦ d (![0, 1, 2] j)
  have hmul : oneBlockMinor μ Q *ᵥ d' = 0 := by
    ext i
    have hi := congrFun hd (![0, 2, 3] i)
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hd3, mul_zero, add_zero] at hi
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, oneBlockMinor_def]
    simpa [d'] using hi
  have hdet_smul : (oneBlockMinor μ Q).det • d' = 0 := by
    have h1 := congrArg ((oneBlockMinor μ Q).adjugate *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  have hdet_ne : (oneBlockMinor μ Q).det ≠ 0 := by
    rw [det_oneBlockMinor]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hQ)
  have hd'_zero : d' = 0 := (smul_eq_zero.mp hdet_smul).resolve_left hdet_ne
  ext i
  fin_cases i
  · exact congrFun hd'_zero 0
  · exact congrFun hd'_zero 1
  · exact congrFun hd'_zero 2
  · exact hd3

private theorem mulVec_eq_zero_iff_smul_v1Coords {μ Q : ℝ} (hQ : Q ≠ 0)
    (hq : quarticPoly μ Q = 0) (c : Fin 4 → ℝ) :
    (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ c = 0 ↔
      ∃ t : ℝ, c = t • v1Coords μ Q := by
  constructor
  · intro hc
    let t : ℝ := c 3 / v1Coords μ Q 3
    have hsub : (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ
        (c - t • v1Coords μ Q) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hc, oneBlockMatrix_sub_mulVec_v1Coords hq,
        smul_zero, sub_zero]
    have h3 : (c - t • v1Coords μ Q) 3 = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]
      rw [div_mul_cancel₀ _ (v1Coords_three_ne_zero hQ), sub_self]
    exact ⟨t, sub_eq_zero.mp (mulVec_eq_zero_of_last_eq_zero hQ hsub h3)⟩
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, oneBlockMatrix_sub_mulVec_v1Coords hq, smul_zero]

end OneBlockMatrix

section OneBlock

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)

/-- Ordered $G_2$-adapted basis family $(\eta_1, \eta_2, \eta_3, \eta_4)$ of the
$\mathbf{1}^{\oplus 4}$-block (`eq:one-block-basis`). -/
def etaVec (u : V) : Fin 4 → octW V
  | 0 => eta1 u
  | 1 => eta2 iso
  | 2 => eta3 iso u
  | 3 => eta4 iso u

@[simp] theorem etaVec_zero (u : V) : etaVec iso u 0 = eta1 u := by simp only [etaVec]
@[simp] theorem etaVec_one (u : V) : etaVec iso u 1 = eta2 iso := by simp only [etaVec]
@[simp] theorem etaVec_two (u : V) : etaVec iso u 2 = eta3 iso u := by simp only [etaVec]
@[simp] theorem etaVec_three (u : V) : etaVec iso u 3 = eta4 iso u := by simp only [etaVec]

/-- Each vector $\eta_i$ belongs to `su3BlockOne iso u`. -/
theorem etaVec_mem_su3BlockOne (u : V) (i : Fin 4) : etaVec iso u i ∈ su3BlockOne iso u := by
  rw [su3BlockOne_def]
  fin_cases i <;> exact Submodule.subset_span (by simp)

/-- **Remark `rem:one-block-basis-not-orthonormal`** (orthogonality): the four vectors
$(\eta_1, \eta_2, \eta_3, \eta_4)$ are mutually orthogonal when $\|u\| = 1$. -/
theorem inner_etaVec_eq_zero {u : V} (hu : ‖u‖ = 1) {i j : Fin 4} (hij : i ≠ j) :
    ⟪etaVec iso u i, etaVec iso u j⟫_ℝ = 0 := by
  have hi {x y : octW V} {S T : Submodule ℝ (octW V)} (hST : S ⟂ T)
      (hx : x ∈ S) (hy : y ∈ T) : ⟪x, y⟫_ℝ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp hST x hx y hy
  have h0 := eta1_mem_g2Rep7Real u
  have h1 := eta2_mem_g2Rep1 iso
  have h2 := eta3_mem_g2Rep7Imag iso u
  have h3 := eta4_mem_g2Rep27 iso hu
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, 1 => exact hi (isOrtho_g2Rep7Real_g2Rep1 iso) h0 h1
  | 0, 2 => exact hi (isOrtho_g2Rep7Real_g2Rep7Imag iso) h0 h2
  | 0, 3 => exact hi (isOrtho_g2Rep7Real_g2Rep27 iso) h0 h3
  | 1, 0 => exact hi (isOrtho_g2Rep7Real_g2Rep1 iso).symm h1 h0
  | 1, 1 => exact absurd rfl hij
  | 1, 2 => exact hi (isOrtho_g2Rep1_g2Rep7Imag iso) h1 h2
  | 1, 3 => exact hi (isOrtho_g2Rep1_g2Rep27 iso) h1 h3
  | 2, 0 => exact hi (isOrtho_g2Rep7Real_g2Rep7Imag iso).symm h2 h0
  | 2, 1 => exact hi (isOrtho_g2Rep1_g2Rep7Imag iso).symm h2 h1
  | 2, 2 => exact absurd rfl hij
  | 2, 3 => exact hi (isOrtho_g2Rep7Imag_g2Rep27 iso) h2 h3
  | 3, 0 => exact hi (isOrtho_g2Rep7Real_g2Rep27 iso).symm h3 h0
  | 3, 1 => exact hi (isOrtho_g2Rep1_g2Rep27 iso).symm h3 h1
  | 3, 2 => exact hi (isOrtho_g2Rep7Imag_g2Rep27 iso).symm h3 h2
  | 3, 3 => exact absurd rfl hij

/-- **Remark `rem:one-block-basis-not-orthonormal`**: squared norm of a linear combination
$A \eta_1 + B \eta_2 + C \eta_3 + D \eta_4$. -/
theorem norm_sq_oneBlock_lincomb {u : V} (hu : ‖u‖ = 1) (A B C D : ℝ) :
    ‖A • eta1 u + B • eta2 iso + C • eta3 iso u + D • eta4 iso u‖ ^ 2 =
      A ^ 2 + 7 * B ^ 2 + 6 * C ^ 2 + (6 / 7 : ℝ) * D ^ 2 := by
  have ho (i j : Fin 4) (h : i ≠ j := by decide) :
      ⟪etaVec iso u i, etaVec iso u j⟫_ℝ = 0 := inner_etaVec_eq_zero iso hu h
  have h01 : ⟪eta1 u, eta2 iso⟫_ℝ = 0 := ho 0 1
  have h02 : ⟪eta1 u, eta3 iso u⟫_ℝ = 0 := ho 0 2
  have h03 : ⟪eta1 u, eta4 iso u⟫_ℝ = 0 := ho 0 3
  have h10 : ⟪eta2 iso, eta1 u⟫_ℝ = 0 := ho 1 0
  have h12 : ⟪eta2 iso, eta3 iso u⟫_ℝ = 0 := ho 1 2
  have h13 : ⟪eta2 iso, eta4 iso u⟫_ℝ = 0 := ho 1 3
  have h20 : ⟪eta3 iso u, eta1 u⟫_ℝ = 0 := ho 2 0
  have h21 : ⟪eta3 iso u, eta2 iso⟫_ℝ = 0 := ho 2 1
  have h23 : ⟪eta3 iso u, eta4 iso u⟫_ℝ = 0 := ho 2 3
  have h30 : ⟪eta4 iso u, eta1 u⟫_ℝ = 0 := ho 3 0
  have h31 : ⟪eta4 iso u, eta2 iso⟫_ℝ = 0 := ho 3 1
  have h32 : ⟪eta4 iso u, eta3 iso u⟫_ℝ = 0 := ho 3 2
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32]
  simp only [real_inner_self_eq_norm_sq, norm_sq_eta1 hu, norm_sq_eta2 iso,
    norm_sq_eta3 iso hu, norm_sq_eta4 iso hu]
  ring

/-- The four vectors `etaVec iso u` are linearly independent when $\|u\| = 1$. -/
theorem linearIndependent_etaVec {u : V} (hu : ‖u‖ = 1) :
    LinearIndependent ℝ (etaVec iso u) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  rw [Fin.sum_univ_four] at hc
  simp only [etaVec_zero, etaVec_one, etaVec_two, etaVec_three] at hc
  have hsq := norm_sq_oneBlock_lincomb iso hu (c 0) (c 1) (c 2) (c 3)
  rw [hc, norm_zero, zero_pow two_ne_zero] at hsq
  have h0 : c 0 = 0 := by
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  have h1 : c 1 = 0 := by
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  have h2 : c 2 = 0 := by
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  have h3 : c 3 = 0 := by
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The span of `etaVec iso u` equals `su3BlockOne iso u`. -/
theorem span_range_etaVec (u : V) :
    Submodule.span ℝ (Set.range (etaVec iso u)) = su3BlockOne iso u := by
  rw [su3BlockOne_def]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Ordered basis $(\eta_1, \eta_2, \eta_3, \eta_4)$ of `su3BlockOne iso u`. -/
def etaBasis {u : V} (hu : ‖u‖ = 1) : Basis (Fin 4) ℝ (su3BlockOne iso u) :=
  (Basis.span (linearIndependent_etaVec iso hu)).map
    (LinearEquiv.ofEq _ _ (span_range_etaVec iso u))

@[simp] theorem coe_etaBasis_apply {u : V} (hu : ‖u‖ = 1) (i : Fin 4) :
    (etaBasis iso hu i : octW V) = etaVec iso u i := by
  simp [etaBasis]

/-- Coordinate characterization of membership in `su3BlockOne iso u`. -/
theorem mem_su3BlockOne_iff_exists_coords (u : V) {w : octW V} :
    w ∈ su3BlockOne iso u ↔ ∃ c : Fin 4 → ℝ, w = ∑ j : Fin 4, c j • etaVec iso u j := by
  constructor
  · intro hw
    rw [← span_range_etaVec iso u, Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (etaVec_mem_su3BlockOne iso u j)

/-- A linear combination of `etaVec iso u` vanishes iff all four coordinates vanish. -/
theorem sum_etaVec_eq_zero_iff {u : V} (hu : ‖u‖ = 1) (c : Fin 4 → ℝ) :
    (∑ j : Fin 4, c j • etaVec iso u j) = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp (linearIndependent_etaVec iso hu) c h),
    fun h ↦ by simp [h]⟩

/-! ### Action of $h$, $R_{\hat u}$, and $H_{u, Q}$ on $(\eta_1, \eta_2, \eta_3, \eta_4)$ -/

theorem structureOp_eta1 (u : V) : structureOp iso (eta1 u) = -eta1 u + eta3 iso u := by
  rw [eta1_def, structureOp_tensorOfReal, eta3_def]

theorem structureOp_eta2 : structureOp iso (eta2 iso) = (-7 : ℝ) • eta2 iso :=
  structureOp_on_g2Rep1 iso (eta2_mem_g2Rep1 iso)

theorem structureOp_eta3 (u : V) :
    structureOp iso (eta3 iso u) = (6 : ℝ) • eta1 u + (2 : ℝ) • eta3 iso u := by
  rw [eta3_def, structureOp_crossEnd, eta1_def]

theorem structureOp_eta4 {u : V} (hu : ‖u‖ = 1) : structureOp iso (eta4 iso u) = 0 :=
  structureOp_on_g2Rep27 iso (eta4_mem_g2Rep27 iso hu)

/-- Action of $H_{u, Q}$ on $\eta_1$. -/
theorem opH_eta1 (u : V) (Q : ℝ) :
    opH iso u Q (eta1 u) =
      -eta1 u - ((1 / 7 : ℝ) * Q) • eta2 iso + eta3 iso u - Q • eta4 iso u := by
  rw [opH_apply, structureOp_eta1, rightMulW_eta1]
  module

/-- Action of $H_{u, Q}$ on $\eta_2$. -/
theorem opH_eta2 (u : V) (Q : ℝ) :
    opH iso u Q (eta2 iso) = Q • eta1 u - (7 : ℝ) • eta2 iso - Q • eta3 iso u := by
  rw [opH_apply, structureOp_eta2, rightMulW_eta2]
  module

/-- Action of $H_{u, Q}$ on $\eta_3$. -/
theorem opH_eta3 {u : V} (hu : ‖u‖ = 1) (Q : ℝ) :
    opH iso u Q (eta3 iso u) =
      (6 : ℝ) • eta1 u + ((6 / 7 : ℝ) * Q) • eta2 iso + (2 : ℝ) • eta3 iso u - Q • eta4 iso u := by
  rw [opH_apply, structureOp_eta3, rightMulW_eta3 iso hu]
  module

/-- Action of $H_{u, Q}$ on $\eta_4$. -/
theorem opH_eta4 {u : V} (hu : ‖u‖ = 1) (Q : ℝ) :
    opH iso u Q (eta4 iso u) =
      ((6 / 7 : ℝ) * Q) • eta1 u + ((1 / 7 : ℝ) * Q) • eta3 iso u := by
  rw [opH_apply, structureOp_eta4 iso hu, rightMulW_eta4 iso hu]
  module

/-- The $\mathbf{1}^{\oplus 4}$-block is invariant under $H_{u, Q}$. -/
theorem opH_mem_su3BlockOne {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {w : octW V}
    (hw : w ∈ su3BlockOne iso u) : opH iso u Q w ∈ su3BlockOne iso u := by
  obtain ⟨c, rfl⟩ := (mem_su3BlockOne_iff_exists_coords iso u).mp hw
  have hm := etaVec_mem_su3BlockOne iso u
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  match j with
  | 0 =>
    rw [etaVec_zero, opH_eta1]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.neg_mem _ (hm 0)) (Submodule.smul_mem _ _ (hm 1))) (hm 2))
      (Submodule.smul_mem _ _ (hm 3))
  | 1 =>
    rw [etaVec_one, opH_eta2]
    exact Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
      (Submodule.smul_mem _ _ (hm 2))
  | 2 =>
    rw [etaVec_two, opH_eta3 iso hu]
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
      (Submodule.smul_mem _ _ (hm 2))) (Submodule.smul_mem _ _ (hm 3))
  | 3 =>
    rw [etaVec_three, opH_eta4 iso hu]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 2))

/-- **Lemma `lem:one-block`** (coordinate form): action of $H_{u, Q}$ on
$A \eta_1 + B \eta_2 + C \eta_3 + D \eta_4$. -/
theorem opH_oneBlock_coords {u : V} (hu : ‖u‖ = 1) (Q A B C D : ℝ) :
    opH iso u Q (A • eta1 u + B • eta2 iso + C • eta3 iso u + D • eta4 iso u) =
      (-A + Q * B + 6 * C + (6 / 7 : ℝ) * Q * D) • eta1 u +
      (-(1 / 7 : ℝ) * Q * A - 7 * B + (6 / 7 : ℝ) * Q * C) • eta2 iso +
      (A - Q * B + 2 * C + (1 / 7 : ℝ) * Q * D) • eta3 iso u +
      (-Q * A - Q * C) • eta4 iso u := by
  simp only [map_add, map_smul, opH_eta1, opH_eta2, opH_eta3 iso hu, opH_eta4 iso hu]
  module

/-- Matrix action of $R_{\hat u}$ on `su3BlockOne iso u` (`eq:one-block-Ru-matrix`). -/
theorem rightMulW_etaBasis_eq_mulVec {u : V} (hu : ‖u‖ = 1) (c : Fin 4 → ℝ) :
    rightMulW V (iso u).1 (∑ j : Fin 4, c j • etaVec iso u j) =
      ∑ i : Fin 4, (oneBlockRuMatrix *ᵥ c) i • etaVec iso u i := by
  simp only [Fin.sum_univ_four, etaVec_zero, etaVec_one, etaVec_two, etaVec_three, map_add,
    map_smul, rightMulW_eta1, rightMulW_eta2, rightMulW_eta3 iso hu, rightMulW_eta4 iso hu,
    Matrix.mulVec, dotProduct, oneBlockRuMatrix_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Fin.isValue]
  module

/-- **Lemma `lem:one-block`** (matrix-vector form): $H_{u, Q}$ acts on coordinates in the basis
`etaVec iso u` by left multiplication with `oneBlockMatrix Q`. -/
theorem opH_etaBasis_eq_mulVec {u : V} (hu : ‖u‖ = 1) (Q : ℝ) (c : Fin 4 → ℝ) :
    opH iso u Q (∑ j : Fin 4, c j • etaVec iso u j) =
      ∑ i : Fin 4, (oneBlockMatrix Q *ᵥ c) i • etaVec iso u i := by
  simp only [Fin.sum_univ_four, etaVec_zero, etaVec_one, etaVec_two, etaVec_three,
    opH_oneBlock_coords iso hu Q (c 0) (c 1) (c 2) (c 3), Matrix.mulVec, dotProduct,
    oneBlockMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue]
  module

/-- **Lemma `lem:one-block`** (`eq:one-block-matrix`): the matrix of the restriction of $H_{u, Q}$
to `su3BlockOne iso u` in `etaBasis iso hu` equals `oneBlockMatrix Q`. -/
theorem opH_restrict_su3BlockOne_toMatrix {u : V} (hu : ‖u‖ = 1) (Q : ℝ) :
    LinearMap.toMatrix (etaBasis iso hu) (etaBasis iso hu)
      ((opH iso u Q).restrict (fun _ hw ↦ opH_mem_su3BlockOne iso hu Q hw)) =
      oneBlockMatrix Q := by
  let f := (opH iso u Q).restrict (fun _ hw ↦ opH_mem_su3BlockOne iso hu Q hw)
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hcol : ∑ k : Fin 4, ((etaBasis iso hu).repr (f (etaBasis iso hu j))) k • etaVec iso u k =
      ∑ k : Fin 4, oneBlockMatrix Q k j • etaVec iso u k := by
    have hsum := congrArg Subtype.val ((etaBasis iso hu).sum_repr (f (etaBasis iso hu j)))
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_etaBasis_apply] at hsum
    rw [hsum]
    change opH iso u Q (etaBasis iso hu j : octW V) = _
    rw [coe_etaBasis_apply]
    have he := opH_etaBasis_eq_mulVec iso hu Q (Pi.single j (1 : ℝ))
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.mulVec_single, MulOpposite.op_one, Matrix.col_apply] at he
    exact he
  have hdiff : ∑ k : Fin 4,
      (((etaBasis iso hu).repr (f (etaBasis iso hu j))) k - oneBlockMatrix Q k j) •
        etaVec iso u k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hcol, sub_self]
  exact sub_eq_zero.mp (congrFun ((sum_etaVec_eq_zero_iff iso hu _).mp hdiff) i)

/-! ### Quartic eigenvalue criterion and explicit kernel vector $v_1(\mu, Q)$ -/

/-- Explicit $\mathbf{1}^{\oplus 4}$-block kernel vector $v_1(\mu, Q) \in W$ from Section 7. -/
def v1Vec (u : V) (μ Q : ℝ) : octW V :=
  v1Coords μ Q 0 • eta1 u + v1Coords μ Q 1 • eta2 iso +
    v1Coords μ Q 2 • eta3 iso u + v1Coords μ Q 3 • eta4 iso u

theorem v1Vec_def (u : V) (μ Q : ℝ) :
    v1Vec iso u μ Q =
      v1Coords μ Q 0 • eta1 u + v1Coords μ Q 1 • eta2 iso +
        v1Coords μ Q 2 • eta3 iso u + v1Coords μ Q 3 • eta4 iso u := by
  simp only [v1Vec]

theorem v1Vec_eq_sum (u : V) (μ Q : ℝ) :
    v1Vec iso u μ Q = ∑ j : Fin 4, v1Coords μ Q j • etaVec iso u j := by
  rw [v1Vec_def, Fin.sum_univ_four]
  simp

theorem v1Vec_mem_su3BlockOne (u : V) (μ Q : ℝ) : v1Vec iso u μ Q ∈ su3BlockOne iso u :=
  (mem_su3BlockOne_iff_exists_coords iso u).mpr ⟨v1Coords μ Q, v1Vec_eq_sum iso u μ Q⟩

/-- For $Q \neq 0$ and $\|u\| = 1$, the kernel vector $v_1(\mu, Q)$ is nonzero. -/
theorem v1Vec_ne_zero {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ} (hQ : Q ≠ 0) :
    v1Vec iso u μ Q ≠ 0 := by
  intro h0
  rw [v1Vec_eq_sum, sum_etaVec_eq_zero_iff iso hu] at h0
  exact v1Coords_three_ne_zero hQ (congrFun h0 3)

/-- On the quartic locus $p_{\mathbf{1}}(\mu, Q) = 0$, $v_1(\mu, Q)$ is a $\mu$-eigenvector of
$H_{u, Q}$. -/
theorem opH_v1Vec {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ} (hq : quarticPoly μ Q = 0) :
    opH iso u Q (v1Vec iso u μ Q) = μ • v1Vec iso u μ Q := by
  rw [v1Vec_eq_sum, opH_etaBasis_eq_mulVec iso hu Q, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hi := congrFun (oneBlockMatrix_sub_mulVec_v1Coords hq) i
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] at hi
  exact hi

/-- **Corollary `cor:one-block-quartic`**: $\mu$ is an eigenvalue of $H_{u, Q}$ on the
$\mathbf{1}^{\oplus 4}$-block iff $p_{\mathbf{1}}(\mu, Q) = 0$. -/
theorem exists_nonzero_mem_su3BlockOne_opH_iff {u : V} (hu : ‖u‖ = 1) (μ Q : ℝ) :
    (∃ w ∈ su3BlockOne iso u, w ≠ 0 ∧ opH iso u Q w = μ • w) ↔ quarticPoly μ Q = 0 := by
  constructor
  · rintro ⟨w, hw, hne, heig⟩
    obtain ⟨c, rfl⟩ := (mem_su3BlockOne_iff_exists_coords iso u).mp hw
    have hc_ne : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hmul : (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ c = 0 := by
      rw [opH_etaBasis_eq_mulVec iso hu Q, Finset.smul_sum] at heig
      have hdiff : ∑ i : Fin 4,
          ((oneBlockMatrix Q *ᵥ c) i - μ * c i) • etaVec iso u i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, heig, sub_self]
      have h0 := (sum_etaVec_eq_zero_iff iso hu _).mp hdiff
      ext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact congrFun h0 i
    have hdet_smul : (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det • c = 0 := by
      have h1 := congrArg
        ((oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)).adjugate *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    rw [← det_oneBlockMatrix_sub_smul]
    exact (smul_eq_zero.mp hdet_smul).resolve_right hc_ne
  · intro hq
    by_cases hQ : Q ≠ 0
    · exact ⟨v1Vec iso u μ Q, v1Vec_mem_su3BlockOne iso u μ Q,
        v1Vec_ne_zero iso hu hQ, opH_v1Vec iso hu hq⟩
    · push Not at hQ
      subst hQ
      rw [quarticPoly_zero_Q, mul_eq_zero, mul_eq_zero] at hq
      have hm := etaVec_mem_su3BlockOne iso u
      rcases hq with (rfl | h7) | hquad
      · refine ⟨eta4 iso u, hm 3, ?_, by rw [opH_eta4 iso hu]; simp⟩
        intro h0
        have hn := norm_sq_eta4 iso hu
        rw [h0, norm_zero, zero_pow two_ne_zero] at hn
        norm_num at hn
      · have hμ : μ = -7 := by linarith
        subst hμ
        refine ⟨eta2 iso, hm 1, ?_, by rw [opH_eta2]; module⟩
        intro h0
        have hn := norm_sq_eta2 iso
        rw [h0, norm_zero, zero_pow two_ne_zero] at hn
        norm_num at hn
      · let w : octW V := (μ - 2) • eta1 u + eta3 iso u
        have hw : w ∈ su3BlockOne iso u :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ (hm 0)) (hm 2)
        have hne : w ≠ 0 := fun h0 ↦ by
          have hn := norm_sq_oneBlock_lincomb iso hu (μ - 2) 0 1 0
          simp only [zero_smul, add_zero, one_smul] at hn
          change ‖w‖ ^ 2 = _ at hn
          rw [h0, norm_zero, zero_pow two_ne_zero] at hn
          nlinarith [sq_nonneg (μ - 2)]
        refine ⟨w, hw, hne, ?_⟩
        have hc := opH_oneBlock_coords iso hu 0 (μ - 2) 0 1 0
        simp only [zero_smul, add_zero, one_smul, zero_mul, mul_zero, mul_one, sub_zero,
          neg_zero] at hc
        change opH iso u 0 w = _ at hc
        rw [hc]
        have hcoeff : -(μ - 2) + 6 = μ * (μ - 2) := by linarith
        rw [hcoeff]
        dsimp only [w]
        module

/-- Exact $1$-dimensional kernel characterization on the $\mathbf{1}^{\oplus 4}$-block for
$Q \neq 0$ and $p_{\mathbf{1}}(\mu, Q) = 0$. -/
theorem mem_ker_opH_su3BlockOne_iff {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ} (hQ : Q ≠ 0)
    (hq : quarticPoly μ Q = 0) {w : octW V} (hw : w ∈ su3BlockOne iso u) :
    opH iso u Q w = μ • w ↔ w ∈ Submodule.span ℝ {v1Vec iso u μ Q} := by
  obtain ⟨c, rfl⟩ := (mem_su3BlockOne_iff_exists_coords iso u).mp hw
  have heq : opH iso u Q (∑ j : Fin 4, c j • etaVec iso u j) =
      μ • ∑ j : Fin 4, c j • etaVec iso u j ↔
      (oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ c = 0 := by
    rw [opH_etaBasis_eq_mulVec iso hu Q, Finset.smul_sum, ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    have hrew : ∑ x : Fin 4, ((oneBlockMatrix Q *ᵥ c) x • etaVec iso u x -
        μ • c x • etaVec iso u x) =
        ∑ x : Fin 4, ((oneBlockMatrix Q - μ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ c) x •
          etaVec iso u x := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul]
    rw [hrew, sum_etaVec_eq_zero_iff iso hu]
  rw [heq, mulVec_eq_zero_iff_smul_v1Coords hQ hq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    rw [v1Vec_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_smul]
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [v1Vec_eq_sum, Finset.smul_sum] at ht
    have hdiff : ∑ j : Fin 4, (c j - t * v1Coords μ Q j) • etaVec iso u j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ht, sub_self]
    ext j
    exact sub_eq_zero.mp (congrFun ((sum_etaVec_eq_zero_iff iso hu _).mp hdiff) j)

/-- For $Q \neq 0$ and $p_{\mathbf{1}}(\mu, Q) = 0$, the intersection of the $\mu$-eigenspace of
$H_{u, Q}$ with $\mathbf{1}^{\oplus 4}$ is spanned by $v_1(\mu, Q)$. -/
theorem ker_opH_inf_su3BlockOne_eq_span {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ} (hQ : Q ≠ 0)
    (hq : quarticPoly μ Q = 0) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockOne iso u =
      Submodule.span ℝ {v1Vec iso u μ Q} := by
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · rintro ⟨heig, hw⟩
    exact (mem_ker_opH_su3BlockOne_iff iso hu hQ hq hw).mp heig
  · intro hw
    have hw1 : w ∈ su3BlockOne iso u :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (v1Vec_mem_su3BlockOne iso u μ Q) hw
    exact ⟨(mem_ker_opH_su3BlockOne_iff iso hu hQ hq hw1).mpr hw, hw1⟩

/-- For $Q \neq 0$ and $p_{\mathbf{1}}(\mu, Q) = 0$, the $\mathbf{1}^{\oplus 4}$-block
contribution to the $\mu$-eigenspace of $H_{u, Q}$ has dimension $1$. -/
theorem finrank_ker_opH_inf_su3BlockOne {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ} (hQ : Q ≠ 0)
    (hq : quarticPoly μ Q = 0) :
    Module.finrank ℝ
      (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockOne iso u :
        Submodule ℝ (octW V)) = 1 := by
  rw [ker_opH_inf_su3BlockOne_eq_span iso hu hQ hq]
  exact finrank_span_singleton (v1Vec_ne_zero iso hu hQ)

/-- Away from the quartic locus ($p_{\mathbf{1}}(\mu, Q) \neq 0$), the $\mu$-eigenspace of
$H_{u, Q}$ meets $\mathbf{1}^{\oplus 4}$ trivially. -/
theorem ker_opH_inf_su3BlockOne_eq_bot {u : V} (hu : ‖u‖ = 1) {μ Q : ℝ}
    (hq : quarticPoly μ Q ≠ 0) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockOne iso u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨hker, hw⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero] at hker
  by_contra hne
  exact hq ((exists_nonzero_mem_su3BlockOne_opH_iff iso hu μ Q).mp ⟨w, hw, hne, hker⟩)

end OneBlock

end Papers.arxiv_2606_08299

end
