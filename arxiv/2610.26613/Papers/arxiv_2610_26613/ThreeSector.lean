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

public import Papers.arxiv_2610_26613.RealSpectrum
public import Papers.arxiv_2610_26613.SectorInvariants

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Sector Label Actions, Reduction, and Determinant

Exact label actions $R_p w_{X,\gamma} = w_{X,p\gamma}$ and
$h w_{X,\gamma} = w_{X,-4\mathrm{Re}\,\gamma}$ on $W_{\mathbf{3}}$, tensor factorization
$P_{\mathbf{a}}|_{W_{\mathbf{3}}} \cong I_{\mathfrak{su}(2)} \otimes P_{\mathbf{3}}$,
the determinant identity $\det(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) = p_{\mathbf{3}}^3$, and the
exact kernel classification on the round $3$-sphere $S$, proved under standard Lean axioms.

## Source correspondence

* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`):
  - `lem:three-block-label-actions`: `octRightMul_wElem`, `structureOp_wElem`.
  - `prop:three-block-reduction`: `twoStepPencil_on_sectorW3`,
    `twoStepPencil_reducedCoords_on_sectorW3`, `pencilP3`, `sectorW3Equiv_pencilW3`.
  - `thm:three-block-determinant`: `p3Poly`, `sphereS`, `det_pencilP3`,
    `detW3_eq_p3Poly_pow_three`, `p3Poly_eq_normSq`, `p3Poly_eq_of_invariants`,
    `p3Poly_eq_zero_iff`, `zero_mem_sphereS`, `sphereS_a0_bounds`,
    `ker_pencilW3_ne_bot_iff`, `ker_pencilP3_of_not_mem_sphereS`,
    `ker_pencilP3_of_mem_sphereS_ne_zero`, `ker_pencilP3_zero`, `ker_pencilW3_eq_map`,
    `finrank_ker_pencilW3_eq_three_mul`, `finrank_ker_pencilW3_of_not_mem_sphereS`,
    `finrank_ker_pencilW3_of_mem_sphereS_ne_zero`, `finrank_ker_pencilW3_zero`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding imQuat mem_imQuat_iff pairStabDer mem_pairStabDer_iff
  imQuatToDerOfTriple

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

section ThreeSector

/-- Polynomial $p_{\mathbf{3}}(\mathbf{a}) = N(\mathbf{a})(N(\mathbf{a}) + 4 a_0)$
(`thm:three-block-determinant`). -/
def p3Poly (a : Fin 4 → ℝ) : ℝ := invN a * (invN a + 4 * a 0)

/-- Defining formula for `p3Poly`. -/
theorem p3Poly_def (a : Fin 4 → ℝ) : p3Poly a = invN a * (invN a + 4 * a 0) := (rfl)

/-- Round $3$-sphere $S = \{\mathbf{a} \in \mathbb{R}^4 : (a_0 + 2)^2 + a_1^2 + a_2^2 + a_3^2 = 4\}$
(`thm:three-block-determinant`). -/
def sphereS : Set (Fin 4 → ℝ) := {a | (a 0 + 2) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 4}

/-- Defining formula for `sphereS`. -/
theorem sphereS_def :
    sphereS = {a : Fin 4 → ℝ | (a 0 + 2) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 4} := (rfl)

/-- Membership criterion for `sphereS`. -/
@[simp, grind =] theorem mem_sphereS_iff {a : Fin 4 → ℝ} :
    a ∈ sphereS ↔ (a 0 + 2) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 4 := Iff.rfl

/-- The origin $0 \in \mathbb{R}^4$ lies on `sphereS`. -/
theorem zero_mem_sphereS : (0 : Fin 4 → ℝ) ∈ sphereS := by simp; norm_num

/-- Every point on `sphereS` satisfies $-4 \le a_0 \le 0$. -/
theorem sphereS_a0_bounds {a : Fin 4 → ℝ} (ha : a ∈ sphereS) : -4 ≤ a 0 ∧ a 0 ≤ 0 := by
  rw [mem_sphereS_iff] at ha
  have hsq : (a 0 + 2) ^ 2 ≤ 4 := by
    nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
  constructor <;> nlinarith

/-- Quaternionic norm form $p_{\mathbf{3}} = |\check{q}|^2(|\check{q} + 2|^2 - 4)$
(`eq:three-block-determinant`). -/
theorem p3Poly_eq_normSq (a : Fin 4 → ℝ) :
    p3Poly a = Quaternion.normSq (qCheckQuat a) * (Quaternion.normSq (qCheckQuat a + 2) - 4) := by
  have h2 : (2 : ℍ[ℝ]) = ⟨2, 0, 0, 0⟩ := by
    rw [show (2 : ℍ[ℝ]) = ((2 : ℝ) : ℍ[ℝ]) by norm_cast]; ext <;> simp
  rw [p3Poly_def, normSq_qCheckQuat, h2, Quaternion.normSq_def']
  simp only [qCheckQuat_def, invN_def, invX_def, invY_def, Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add]
  ring

/-- `p3Poly a` depends on `a` only through `a 0` and `invX a + invY a`. -/
theorem p3Poly_eq_of_invariants (a : Fin 4 → ℝ) :
    p3Poly a = (a 0 ^ 2 + (invX a + invY a)) * (a 0 ^ 2 + (invX a + invY a) + 4 * a 0) := by
  rw [p3Poly_def, invN_def]; ring

private lemma invN_eq_zero_iff (a : Fin 4 → ℝ) : invN a = 0 ↔ a = 0 := by
  rw [invN_def, invX_def, invY_def]
  constructor
  · intro h
    have h0 : a 0 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)])
    have h1 : a 1 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 2), sq_nonneg (a 3)])
    have h2 : a 2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 3)])
    have h3 : a 3 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)])
    funext i; fin_cases i <;> assumption
  · rintro rfl; simp

/-- Vanishing locus of `p3Poly` is precisely the round $3$-sphere `sphereS`. -/
theorem p3Poly_eq_zero_iff (a : Fin 4 → ℝ) : p3Poly a = 0 ↔ a ∈ sphereS := by
  rw [p3Poly_def, mul_eq_zero, invN_eq_zero_iff, mem_sphereS_iff]
  have hrel : invN a + 4 * a 0 = (a 0 + 2) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 - 4 := by
    rw [invN_def, invX_def, invY_def]; ring
  rw [hrel, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_mem_sphereS) id, Or.inr⟩

/-- The $4 \times 4$ real-linear operator $P_{\mathbf{3}}(\gamma) = -4\mathrm{Re}\,\gamma -
\check{q}\gamma$ on $\mathbb{H}$ (`prop:three-block-reduction`). -/
def pencilP3 (a : Fin 4 → ℝ) : Module.End ℝ ℍ[ℝ] where
  toFun γ := ((-4 * γ.re : ℝ) : ℍ[ℝ]) - qCheckQuat a * γ
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

/-- Pointwise evaluation of `pencilP3`. -/
@[simp, grind =] theorem pencilP3_apply (a : Fin 4 → ℝ) (γ : ℍ[ℝ]) :
    pencilP3 a γ = ((-4 * γ.re : ℝ) : ℍ[ℝ]) - qCheckQuat a * γ := (rfl)

private lemma det_fin_four_real (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Fin.castSucc_lt_iff_succ_le]
  norm_num; ring

/-- Determinant of the $4 \times 4$ block $P_{\mathbf{3}}$ equals `p3Poly a`
(`thm:three-block-determinant` (i)). -/
theorem det_pencilP3 (a : Fin 4 → ℝ) : LinearMap.det (pencilP3 a) = p3Poly a := by
  rw [← LinearMap.det_toMatrix qRealBasis, det_fin_four_real]
  have hrep (q : ℍ[ℝ]) (i : Fin 4) :
      qRealBasis.repr q i = (![q.re, q.imI, q.imJ, q.imK] : Fin 4 → ℝ) i := by
    have hq : q = q.re • qRealBasis 0 + q.imI • qRealBasis 1 + q.imJ • qRealBasis 2 +
        q.imK • qRealBasis 3 := by
      ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    fin_cases i <;> simp
  have hent (i j : Fin 4) :
      LinearMap.toMatrix qRealBasis qRealBasis (pencilP3 a) i j =
        (![(pencilP3 a (qBasis j)).re, (pencilP3 a (qBasis j)).imI,
          (pencilP3 a (qBasis j)).imJ, (pencilP3 a (qBasis j)).imK] : Fin 4 → ℝ) i := by
    rw [LinearMap.toMatrix_apply, qRealBasis_apply, hrep]
  simp [hent, pencilP3_apply, qCheckQuat_def, qBasis_zero, qBasis_one, qBasis_two,
    qBasis_three, qi_def, qj_def, qk_def, p3Poly_def, invN_def, invX_def, invY_def]
  ring

/-- Kernel of `pencilP3 a` is trivial off `sphereS` (`thm:three-block-determinant` (iii)). -/
theorem ker_pencilP3_of_not_mem_sphereS {a : Fin 4 → ℝ} (ha : a ∉ sphereS) :
    LinearMap.ker (pencilP3 a) = ⊥ := by
  rw [← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, det_pencilP3]
  exact isUnit_iff_ne_zero.mpr (mt (p3Poly_eq_zero_iff a).mp ha)

/-- Kernel of `pencilP3 a` on $S \setminus \{0\}$ is $\mathbb{R} \overline{\check{q}}$
(`thm:three-block-determinant` (iii)). -/
theorem ker_pencilP3_of_mem_sphereS_ne_zero {a : Fin 4 → ℝ} (ha : a ∈ sphereS) (h0 : a ≠ 0) :
    LinearMap.ker (pencilP3 a) = Submodule.span ℝ {star (qCheckQuat a)} := by
  have hN : invN a ≠ 0 := mt (invN_eq_zero_iff a).mp h0
  have hS : invN a + 4 * a 0 = 0 := by
    rw [mem_sphereS_iff] at ha; rw [invN_def, invX_def, invY_def]; linarith
  have hmem : star (qCheckQuat a) ∈ LinearMap.ker (pencilP3 a) := by
    rw [LinearMap.mem_ker, pencilP3_apply, Quaternion.self_mul_star, normSq_qCheckQuat]
    ext <;> simp [qCheckQuat_def]; linarith
  refine le_antisymm (fun γ hγ ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
  rw [LinearMap.mem_ker, pencilP3_apply, sub_eq_zero] at hγ
  have hmul := congrArg (star (qCheckQuat a) * ·) hγ.symm
  rw [← mul_assoc, Quaternion.star_mul_self, normSq_qCheckQuat] at hmul
  have hlin : invN a • γ = (-4 * γ.re) • star (qCheckQuat a) := by
    have hL : ((invN a : ℝ) : ℍ[ℝ]) * γ = invN a • γ := by ext <;> simp
    have hR : star (qCheckQuat a) * ((-4 * γ.re : ℝ) : ℍ[ℝ]) =
        (-4 * γ.re) • star (qCheckQuat a) := by ext <;> simp <;> ring
    rw [← hL, ← hR]; exact hmul
  rw [Submodule.mem_span_singleton]
  refine ⟨(-4 * γ.re) / invN a, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← hlin, inv_smul_smul₀ hN]

/-- Kernel of `pencilP3 0` is $\mathrm{Im}\,\mathbb{H}$ (`thm:three-block-determinant` (iii)). -/
theorem ker_pencilP3_zero : LinearMap.ker (pencilP3 0) = imQuat := by
  ext γ; rw [LinearMap.mem_ker, pencilP3_apply, mem_imQuat_iff]
  have hq : qCheckQuat 0 = 0 := by ext <;> simp [qCheckQuat_def]
  rw [hq, zero_mul, sub_zero]
  exact ⟨fun h ↦ by have := congrArg QuaternionAlgebra.re h; simp at this; linarith,
    fun h ↦ by ext <;> simp [h]⟩

private lemma finrank_imQuat_local : Module.finrank ℝ imQuat = 3 := by
  let vec : Fin 3 → imQuat := fun i ↦ ⟨qImagBasis i, by
    rw [mem_imQuat_iff]; fin_cases i <;> simp [qImagBasis_def, qi_def, qj_def, qk_def]⟩
  have hli : LinearIndependent ℝ vec := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc' := congrArg Subtype.val hc
    simp only [Fin.sum_univ_three, ZeroMemClass.coe_zero, Submodule.coe_add,
      SetLike.val_smul] at hc'
    fin_cases i
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imI hc'
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imJ hc'
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imK hc'
  have hsp : Submodule.span ℝ (Set.range vec) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x = x.1.imI • vec 0 + x.1.imJ • vec 1 + x.1.imK • vec 2 := Subtype.ext <| by
      ext <;> simp [vec, qImagBasis_def, qi_def, qj_def, qk_def, mem_imQuat_iff.mp x.2]
    rw [hx]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [← finrank_top, ← hsp, finrank_span_eq_card hli, Fintype.card_fin]

section ThreeSectorOnW
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma projHatH_mem (u v p : 𝕆) : projHatH u v p ∈ quatH u v := by
  rw [projHatH_def]; exact Submodule.starProjection_apply_mem (quatH u v) p

private lemma projHatB_mem (u v p : 𝕆) : projHatB u v p ∈ hatB u v := by
  rw [projHatB_def]; exact Submodule.starProjection_apply_mem (hatB u v) p

private lemma pairStabDer_vanish_quatH {u v : 𝕆} (X : pairStabDer u v) {p : 𝕆}
    (hp : p ∈ quatH u v) : X.1 p = 0 := by
  obtain ⟨hder, hXu, hXv⟩ := mem_pairStabDer_iff.mp X.2
  have h1 : X.1 1 = 0 := octDer_map_one (mem_octDerSubmodule_iff.mpr hder)
  rw [quatH_eq_span] at hp
  refine Submodule.span_induction (p := fun z _ ↦ X.1 z = 0) ?_ (map_zero X.1)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hp
  rintro x (rfl | rfl | rfl | rfl)
  exacts [h1, hXu, hXv, by rw [hder, hXu, hXv, zero_mul, mul_zero, add_zero]]

private lemma pairStabDer_apply_projHatB {u v : 𝕆} (X : pairStabDer u v) (p : 𝕆) :
    X.1 (projHatB u v p) = X.1 p := by
  have hp : p = projHatH u v p + projHatB u v p :=
    (LinearMap.congr_fun (projHatH_add_projHatB u v) p).symm
  conv_rhs => rw [hp]
  rw [map_add, pairStabDer_vanish_quatH X (projHatH_mem u v p), zero_add]

private lemma eq_of_inner_tmul {w₁ w₂ : W}
    (h : ∀ (p : 𝕆) (y : V), ⟪w₁, p ⊗ₜ[ℝ] y⟫_ℝ = ⟪w₂, p ⊗ₜ[ℝ] y⟫_ℝ) : w₁ = w₂ := by
  apply sub_eq_zero.mp; apply inner_self_eq_zero (𝕜 := ℝ).mp
  have hall : ∀ z : W, ⟪w₁ - w₂, z⟫_ℝ = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul p y => rw [inner_sub_left, h p y, sub_self]
    | add _ _ h₁ h₂ => rw [inner_add_right, h₁, h₂, add_zero]
  exact hall (w₁ - w₂)

private lemma wElem_eq_tensorOfEnd {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    let T : Im𝕆 →ₗ[ℝ] Im𝕆 :=
      { toFun := fun z ↦ ⟨X.1 z.1 * quatEmbed huv γ,
          hatB_le_imaginary u v (mul_quatEmbed_mem_hatB huv
            (by rw [← pairStabDer_apply_projHatB X z.1]
                exact pairStabDer_mem_hatB huv X (projHatB_mem u v z.1)) γ)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add, add_mul])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul, smul_mul_assoc]) }
    wElem ι u v X γ = tensorOfEnd ι T := by
  intro T
  refine eq_of_inner_tmul fun p y ↦ ?_
  rw [inner_tensorOfEnd_tmul, wElem_eq_sum ι huv (stdOrthonormalBasis ℝ (hatB u v)) X γ, sum_inner]
  let e := stdOrthonormalBasis ℝ (hatB u v)
  have hterm (α : _) :
      ⟪(X.1 (e α).1 * quatEmbed huv γ) ⊗ₜ[ℝ] ι.symm ⟨(e α).1, hatB_le_imaginary u v (e α).2⟩,
        p ⊗ₜ[ℝ] y⟫_ℝ =
      ⟪X.1 (⟪(e α).1, (ι y).1⟫_ℝ • (e α).1) * quatEmbed huv γ, p⟫_ℝ := by
    rw [TensorProduct.inner_tmul, ι.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    change ⟪X.1 (e α).1 * quatEmbed huv γ, p⟫_ℝ * ⟪(e α).1, (ι y).1⟫_ℝ = _
    rw [map_smul, smul_mul_assoc, real_inner_smul_left, mul_comm]
  rw [Finset.sum_congr rfl fun α _ ↦ hterm α, ← sum_inner, ← Finset.sum_mul, ← map_sum]
  have hproj : ∑ α, ⟪(e α).1, (ι y).1⟫_ℝ • (e α).1 = projHatB u v (ι y).1 := by
    have h1 := congrArg Subtype.val
      (e.sum_repr' ((hatB u v).orthogonalProjectionOnto (ι y).1))
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1
    rw [projHatB_def]; change _ = ((hatB u v).orthogonalProjectionOnto (ι y).1 : 𝕆)
    rw [← h1]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1; exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (e α) (ι y).1).symm
  rw [hproj, pairStabDer_apply_projHatB X (ι y).1]; rfl

/-- Right-multiplication label action $R_p w_{X,\gamma} = w_{X,p\gamma}$
(`lem:three-block-label-actions`). -/
theorem octRightMul_wElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (X : pairStabDer u v)
    (γ p : ℍ[ℝ]) :
    octRightMul V (quatEmbed huv p) (wElem ι u v X γ) = wElem ι u v X (p * γ) := by
  let e := stdOrthonormalBasis ℝ (hatB u v)
  rw [wElem_eq_sum ι huv e X γ, wElem_eq_sum ι huv e X (p * γ), map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [octRightMul_tmul]
  have hmem : X.1 (e α).1 ∈ (quatSubspace u v)ᗮ := by
    rw [← quatH_def, ← hatB_def]; exact pairStabDer_mem_hatB huv X (e α).2
  rw [perp_mul_quatEmbed_mul_quatEmbed huv hmem γ p]

/-- Structure-operator label action $h w_{X,\gamma} = w_{X,-4\mathrm{Re}\,\gamma}$
(`lem:three-block-label-actions`). -/
theorem structureOp_wElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (X : pairStabDer u v)
    (γ : ℍ[ℝ]) :
    structureOp ι (wElem ι u v X γ) = wElem ι u v X ((-4 * γ.re : ℝ) : ℍ[ℝ]) := by
  have hXder : X.1 ∈ octDerSubmodule :=
    mem_octDerSubmodule_iff.mpr (mem_pairStabDer_iff.mp X.2).1
  have h1 : structureOp ι (wElem ι u v X 1) = (-4 : ℝ) • wElem ι u v X 1 := by
    have hmem : wElem ι u v X 1 ∈ g2Comp14 ι := by
      have heq := wElem_eq_tensorOfEnd ι huv X 1
      dsimp only at heq
      have hTeq : tensorOfEnd ι (octDerRestrict X.1 hXder) = wElem ι u v X 1 := by
        rw [heq]; congr 1; exact LinearMap.ext fun z ↦ Subtype.ext (by simp)
      rw [← hTeq]; exact octDer_tensorOfEnd_mem_g2Comp14 ι hXder
    exact structureOp_on_g2Comp14 ι hmem
  have him : ∀ β : ℍ[ℝ], β.re = 0 → structureOp ι (wElem ι u v X β) = 0 := fun β hβ ↦ by
    apply structureOp_on_g2Comp27 ι
    have heq := wElem_eq_tensorOfEnd ι huv X β
    dsimp only at heq
    let T : Im𝕆 →ₗ[ℝ] Im𝕆 :=
      { toFun := fun z ↦ ⟨X.1 z.1 * quatEmbed huv β,
          hatB_le_imaginary u v (mul_quatEmbed_mem_hatB huv
            (by rw [← pairStabDer_apply_projHatB X z.1]
                exact pairStabDer_mem_hatB huv X (projHatB_mem u v z.1)) β)⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add, add_mul])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul, smul_mul_assoc]) }
    have heqT : wElem ι u v X β = tensorOfEnd ι T := heq
    rw [heqT]; refine tensorOfEnd_mem_g2Comp27 ι (fun z₁ z₂ ↦ ?_) ?_
    · have hq : star (quatEmbed huv β) = -quatEmbed huv β := by
        rw [← quatEmbed_map_star huv, show star β = -β by ext <;> simp [hβ], map_neg]
      have hXq : X.1 (quatEmbed huv β) = 0 :=
        pairStabDer_vanish_quatH X (quatEmbed_mem_quatH huv β)
      have hb1 : projHatB u v z₁.1 ∈ hatB u v := projHatB_mem u v z₁.1
      have hb2 : projHatB u v z₂.1 ∈ hatB u v := projHatB_mem u v z₂.1
      have horth (x : 𝕆) (hx : x ∈ hatB u v) (z : 𝕆) : ⟪x, z⟫_ℝ = ⟪x, projHatB u v z⟫_ℝ := by
        have hdecomp : z = projHatH u v z + projHatB u v z :=
          (LinearMap.congr_fun (projHatH_add_projHatB u v) z).symm
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, real_inner_comm (projHatH u v z) x,
          (Submodule.mem_orthogonal (quatH u v) x).mp (hatB_def u v ▸ hx) _ (projHatH_mem u v z),
          zero_add]
      change ⟪X.1 z₁.1 * quatEmbed huv β, z₂.1⟫_ℝ = ⟪z₁.1, X.1 z₂.1 * quatEmbed huv β⟫_ℝ
      rw [← pairStabDer_apply_projHatB X z₁.1, ← pairStabDer_apply_projHatB X z₂.1,
        horth _ (mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv X hb1) β) z₂.1,
        real_inner_comm (X.1 (projHatB u v z₂.1) * quatEmbed huv β) z₁.1,
        horth _ (mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv X hb2) β) z₁.1,
        real_inner_comm (projHatB u v z₁.1),
        inner_mul_right, hq, mul_neg, inner_neg_right,
        octDer_inner_skew hXder (hatB_le_imaginary u v hb1)
          (hatB_le_imaginary u v (mul_quatEmbed_mem_hatB huv hb2 β)),
        neg_neg, (mem_octDerSubmodule_iff.mp hXder) (projHatB u v z₂.1) (quatEmbed huv β),
        hXq, mul_zero, add_zero]
    · have htr : LinearMap.trace ℝ Im𝕆 T = ⟪g2TraceVec ι, wElem ι u v X β⟫_ℝ := by
        rw [heqT, g2TraceVec_def, inner_tensorOfEnd_tensorOfEnd,
          LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rfl
      rw [htr, real_inner_comm (wElem ι u v X β) (g2TraceVec ι)]
      have htrW1 : g2TraceVec ι ∈ sectorW1 ι u v :=
        (mem_sectorW1_iff ι).mpr fun k _ ↦ g2Act_g2TraceVec ι k
      exact (Submodule.mem_orthogonal (sectorW3 ι u v) (g2TraceVec ι)).mp
        (sectorW1_le_orthogonal_sectorW3 ι huv htrW1) _ (wElem_mem_sectorW3 ι u v X β)
  let β : ℍ[ℝ] := ⟨0, γ.imI, γ.imJ, γ.imK⟩
  have hγ : γ = γ.re • (1 : ℍ[ℝ]) + β := by ext <;> simp [β]
  have hres : ((-4 * γ.re : ℝ) : ℍ[ℝ]) = (-4 * γ.re) • (1 : ℍ[ℝ]) := by ext <;> simp
  calc structureOp ι (wElem ι u v X γ)
    _ = structureOp ι (wElemBilin ι u v X (γ.re • (1 : ℍ[ℝ]) + β)) := by
          rw [wElemBilin_apply, ← hγ]
    _ = γ.re • structureOp ι (wElem ι u v X 1) + structureOp ι (wElem ι u v X β) := by
          simp only [map_add, map_smul, wElemBilin_apply]
    _ = (-4 * γ.re) • wElem ι u v X 1 := by
          rw [h1, him β rfl, add_zero, smul_smul]; ring_nf
    _ = wElem ι u v X ((-4 * γ.re : ℝ) : ℍ[ℝ]) := by
          rw [hres, ← wElemBilin_apply ι u v X ((-4 * γ.re) • (1 : ℍ[ℝ])), map_smul,
            wElemBilin_apply]

/-- On $W_{\mathbf{3}}$, $P_{\mathbf{a}}$ agrees with $h - R_{\check{q}}$
(`prop:three-block-reduction` (i)). -/
theorem twoStepPencil_on_sectorW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ)
    {w : W} (hw : w ∈ sectorW3 ι u v) :
    twoStepPencil ι u v a w = structureOp ι w - octRightMul V (qCheckOct u v a) w := by
  have hm : w ∈ halfMinus V u v := sectorW3_le_halfMinus ι huv hw
  have hplus : projPlus V u v w = 0 := by
    rw [← range_projMinus (V := V) u v] at hm; obtain ⟨y, rfl⟩ := hm
    exact LinearMap.congr_fun (projPlus_comp_projMinus u v) y
  have hminus : projMinus V u v w = w := by
    rw [← range_projMinus (V := V) u v] at hm; obtain ⟨y, rfl⟩ := hm
    exact LinearMap.congr_fun (projMinus_comp_projMinus u v) y
  rw [twoStepPencil_eq_halves ι huv a]
  simp [hplus, hminus]

/-- For an adapted pair $(\lambda_1, \lambda_2)$, $P_{\mathbf{a}}|_{W_{\mathbf{3}}}$ equals
$h - R_{\lambda_2 \lambda_1}$ (`prop:three-block-reduction` (i)). -/
theorem twoStepPencil_reducedCoords_on_sectorW3 {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v) {w : W} (hw : w ∈ sectorW3 ι u v) :
    twoStepPencil ι u v (reducedCoords μ₁ Q₁ μ₂ α β) w =
      structureOp ι w - octRightMul V (lam₂ * lam₁) w := by
  rw [twoStepPencil_on_sectorW3 ι huv _ hw, qCheckOct_reducedCoords huv h₁ h₂]

/-- Under `sectorW3Equiv`, `pencilW3` corresponds to $I_{\mathfrak{su}(2)} \otimes P_{\mathbf{3}}$
(`prop:three-block-reduction` (ii)). -/
theorem sectorW3Equiv_pencilW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ)
    (z : pairStabDer u v ⊗[ℝ] ℍ[ℝ]) :
    pencilW3 ι huv a (sectorW3Equiv ι huv z) =
      sectorW3Equiv ι huv ((pencilP3 a).lTensor (pairStabDer u v) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul X γ =>
    apply Subtype.ext
    rw [pencilW3_apply_coe, sectorW3Equiv_tmul, twoStepPencil_on_sectorW3 ι huv a
        (wElem_mem_sectorW3 ι u v X γ), qCheckOct_eq_quatEmbed huv, structureOp_wElem ι huv,
      octRightMul_wElem ι huv, LinearMap.lTensor_tmul, sectorW3Equiv_tmul, pencilP3_apply,
      ← wElemBilin_apply ι u v X, ← wElemBilin_apply ι u v X, ← map_sub, wElemBilin_apply]
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private noncomputable def pairStabDerBasis {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.Basis (Fin 3) ℝ (pairStabDer u v) :=
  (Module.finBasis ℝ (pairStabDer u v)).reindex (finCongr <| by
    obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
    rw [← (imQuatToDerOfTriple ht).finrank_eq, finrank_imQuat_local])

private noncomputable def sectorW3ToFin3Quat {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    sectorW3 ι u v ≃ₗ[ℝ] (Fin 3 → ℍ[ℝ]) :=
  (sectorW3Equiv ι huv).symm.trans <|
    (LinearEquiv.rTensor ℍ[ℝ] (pairStabDerBasis huv).equivFun).trans <|
      { toFun := TensorProduct.lift <| LinearMap.mk₂ ℝ (fun f q i ↦ f i • q)
          (fun _ _ _ ↦ funext fun _ ↦ add_smul _ _ _)
          (fun _ _ _ ↦ funext fun _ ↦ mul_smul _ _ _)
          (fun _ _ _ ↦ funext fun _ ↦ smul_add _ _ _)
          (fun _ _ _ ↦ funext fun _ ↦ smul_comm _ _ _)
        invFun := fun g ↦ ∑ i : Fin 3, Pi.single i (1 : ℝ) ⊗ₜ[ℝ] g i
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ map_smul _ _ _
        left_inv := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul f q =>
            simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
            have hf : f = ∑ i : Fin 3, f i • Pi.single i (1 : ℝ) := funext fun j ↦ by
              simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hf]
            rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.smul_tmul]
          | add _ _ h₁ h₂ =>
            simp only [map_add, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib,
              h₁, h₂]
        right_inv := fun g ↦ funext fun j ↦ by
          simp [map_sum, Finset.sum_apply, Pi.single_apply] }

private lemma sectorW3ToFin3Quat_tmul {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (X : pairStabDer u v) (γ : ℍ[ℝ]) (j : Fin 3) :
    sectorW3ToFin3Quat ι huv (sectorW3Equiv ι huv (X ⊗ₜ[ℝ] γ)) j =
      (pairStabDerBasis huv).repr X j • γ := by
  simp [sectorW3ToFin3Quat, LinearEquiv.rTensor_tmul]

private lemma sectorW3ToFin3Quat_pencilW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (w : sectorW3 ι u v) (i : Fin 3) :
    sectorW3ToFin3Quat ι huv (pencilW3 ι huv a w) i =
      pencilP3 a (sectorW3ToFin3Quat ι huv w i) := by
  obtain ⟨z, rfl⟩ := (sectorW3Equiv ι huv).surjective w
  rw [sectorW3Equiv_pencilW3 ι huv a z]
  induction z using TensorProduct.inductionOn with
  | tmul X γ =>
    rw [LinearMap.lTensor_tmul, sectorW3ToFin3Quat_tmul, sectorW3ToFin3Quat_tmul, map_smul]
  | add _ _ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂]

/-- Three-sector determinant identity $\det(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) =
p_{\mathbf{3}}(\mathbf{a})^3$ (`thm:three-block-determinant` (i)). -/
theorem detW3_eq_p3Poly_pow_three {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    detW3 ι huv a = (p3Poly a) ^ 3 := by
  let e1 := sectorW3ToFin3Quat ι huv
  let e2 : (Fin 3 → ℍ[ℝ]) ≃ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] :=
    { toFun := fun g ↦ (g 0, g 1, g 2)
      invFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun g ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let e := (e1.trans e2).symm
  let Pblk : Module.End ℝ (ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) :=
    (pencilP3 a).prodMap ((pencilP3 a).prodMap (pencilP3 a))
  have hconj : pencilW3 ι huv a = e.toLinearMap ∘ₗ Pblk ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro w; apply e.symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact Prod.ext (sectorW3ToFin3Quat_pencilW3 ι huv a w 0)
      (Prod.ext (sectorW3ToFin3Quat_pencilW3 ι huv a w 1)
        (sectorW3ToFin3Quat_pencilW3 ι huv a w 2))
  rw [detW3_def, hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_prodMap,
    det_pencilP3]
  ring

/-- Singularity of $P_{\mathbf{a}}|_{W_{\mathbf{3}}}$ characterizes the round $3$-sphere `sphereS`
(`thm:three-block-determinant` (ii)). -/
theorem ker_pencilW3_ne_bot_iff {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    LinearMap.ker (pencilW3 ι huv a) ≠ ⊥ ↔ a ∈ sphereS := by
  have hker : LinearMap.ker (pencilW3 ι huv a) = ⊥ ↔ LinearMap.ker (pencilP3 a) = ⊥ := by
    let e := sectorW3ToFin3Quat ι huv
    constructor
    · intro h; refine (Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_
      have hw : e.symm (fun _ ↦ q) ∈ LinearMap.ker (pencilW3 ι huv a) := by
        rw [LinearMap.mem_ker]; apply e.injective; funext i
        rw [sectorW3ToFin3Quat_pencilW3, e.apply_symm_apply, map_zero, Pi.zero_apply]
        exact LinearMap.mem_ker.mp hq
      have h0 : e.symm (fun _ ↦ q) = 0 := by rwa [h, Submodule.mem_bot] at hw
      simpa using congrFun (congrArg e h0) 0
    · intro h; refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ e.injective <| funext fun i ↦ ?_
      have hq : e w i ∈ LinearMap.ker (pencilP3 a) := by
        rw [LinearMap.mem_ker, ← sectorW3ToFin3Quat_pencilW3 ι huv a, LinearMap.mem_ker.mp hw,
          map_zero, Pi.zero_apply]
      rw [h, Submodule.mem_bot] at hq; simpa using hq
  rw [ne_eq, hker, ← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, det_pencilP3,
    isUnit_iff_ne_zero, not_not, p3Poly_eq_zero_iff]

/-- Under `sectorW3Equiv`, $\ker(P_{\mathbf{a}}|_{W_{\mathbf{3}}})$ corresponds to
$\mathfrak{su}(2) \otimes \ker P_{\mathbf{3}}$ (`thm:three-block-determinant` (iii)). -/
theorem ker_pencilW3_eq_map {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    LinearMap.ker (pencilW3 ι huv a) =
      Submodule.map (sectorW3Equiv ι huv).toLinearMap
        (LinearMap.range ((LinearMap.ker (pencilP3 a)).subtype.lTensor (pairStabDer u v))) := by
  let b := pairStabDerBasis huv
  refine le_antisymm (fun w hw ↦ ?_) ?_
  · obtain ⟨z, rfl⟩ := (sectorW3Equiv ι huv).surjective w
    rw [LinearMap.mem_ker, sectorW3Equiv_pencilW3] at hw
    have hz0 : (pencilP3 a).lTensor (pairStabDer u v) z = 0 :=
      (sectorW3Equiv ι huv).injective (hw.trans (sectorW3Equiv ι huv).map_zero.symm)
    refine ⟨z, ?_, rfl⟩
    let coords : Fin 3 → ℍ[ℝ] := sectorW3ToFin3Quat ι huv (sectorW3Equiv ι huv z)
    have hzk : ∀ i : Fin 3, coords i ∈ LinearMap.ker (pencilP3 a) := fun i ↦ by
      rw [LinearMap.mem_ker, ← sectorW3ToFin3Quat_pencilW3 ι huv a, sectorW3Equiv_pencilW3, hz0,
        (sectorW3Equiv ι huv).map_zero, map_zero, Pi.zero_apply]
    refine ⟨∑ i : Fin 3, b i ⊗ₜ[ℝ] ⟨coords i, hzk i⟩, ?_⟩
    apply (sectorW3Equiv ι huv).injective
    apply (sectorW3ToFin3Quat ι huv).injective
    funext j
    rw [map_sum ((LinearMap.ker (pencilP3 a)).subtype.lTensor _),
      ← LinearEquiv.coe_toLinearMap (sectorW3Equiv ι huv), map_sum,
      ← LinearEquiv.coe_toLinearMap (sectorW3ToFin3Quat ι huv), map_sum]
    simp only [LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, Submodule.coe_subtype,
      Finset.sum_apply, sectorW3ToFin3Quat_tmul]
    have hterm (i : Fin 3) :
        (pairStabDerBasis huv).repr (b i) j • coords i = if i = j then coords i else 0 := by
      simp [b, Module.Basis.repr_self, Finsupp.single_apply]
    simp_rw [hterm]; simp [coords]
  · rintro _ ⟨_, ⟨u', rfl⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearEquiv.coe_toLinearMap, sectorW3Equiv_pencilW3]
    have h0 : (pencilP3 a).lTensor (pairStabDer u v)
        ((LinearMap.ker (pencilP3 a)).subtype.lTensor (pairStabDer u v) u') = 0 := by
      induction u' using TensorProduct.inductionOn with
      | tmul X γ => simp [LinearMap.lTensor_tmul, LinearMap.mem_ker.mp γ.2]
      | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    rw [h0, (sectorW3Equiv ι huv).map_zero]

/-- Dimension formula $\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) =
3 \dim_{\mathbb{R}} \ker P_{\mathbf{3}}$ (`thm:three-block-determinant` (iii)). -/
theorem finrank_ker_pencilW3_eq_three_mul {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    Module.finrank ℝ (LinearMap.ker (pencilW3 ι huv a)) =
      3 * Module.finrank ℝ (LinearMap.ker (pencilP3 a)) := by
  let e := sectorW3ToFin3Quat ι huv
  let eK : LinearMap.ker (pencilW3 ι huv a) ≃ₗ[ℝ] (Fin 3 → LinearMap.ker (pencilP3 a)) :=
    { toFun := fun w i ↦ ⟨e w.1 i, by
        rw [LinearMap.mem_ker, ← sectorW3ToFin3Quat_pencilW3 ι huv a, LinearMap.mem_ker.mp w.2,
          map_zero, Pi.zero_apply]⟩
      invFun := fun g ↦ ⟨e.symm (fun i ↦ (g i).1), by
        rw [LinearMap.mem_ker]; apply e.injective; funext i
        rw [sectorW3ToFin3Quat_pencilW3, e.apply_symm_apply, map_zero, Pi.zero_apply]
        exact LinearMap.mem_ker.mp (g i).2⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ funext fun _ ↦ Subtype.ext (by simp)
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun g ↦ funext fun i ↦ Subtype.ext (by simp) }
  rw [eK.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- Off $S$, $\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) = 0$
(`thm:three-block-determinant` (iii)). -/
theorem finrank_ker_pencilW3_of_not_mem_sphereS {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha : a ∉ sphereS) :
    Module.finrank ℝ (LinearMap.ker (pencilW3 ι huv a)) = 0 := by
  rw [finrank_ker_pencilW3_eq_three_mul ι huv, ker_pencilP3_of_not_mem_sphereS ha, finrank_bot,
    mul_zero]

/-- On $S \setminus \{0\}$, $\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) = 3$
(`thm:three-block-determinant` (iii)). -/
theorem finrank_ker_pencilW3_of_mem_sphereS_ne_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} (ha : a ∈ sphereS) (h0 : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (pencilW3 ι huv a)) = 3 := by
  have hne : star (qCheckQuat a) ≠ 0 := fun hs ↦ h0 <| (invN_eq_zero_iff a).mp <| by
    have hq : qCheckQuat a = 0 := by simpa using congrArg star hs
    rw [← normSq_qCheckQuat, hq, map_zero]
  rw [finrank_ker_pencilW3_eq_three_mul ι huv, ker_pencilP3_of_mem_sphereS_ne_zero ha h0,
    finrank_span_singleton hne, mul_one]

/-- At $\mathbf{a} = 0$, $\dim_{\mathbb{R}} \ker(P_{0}|_{W_{\mathbf{3}}}) = 9$
(`thm:three-block-determinant` (iii)). -/
theorem finrank_ker_pencilW3_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (LinearMap.ker (pencilW3 ι huv 0)) = 9 := by
  rw [finrank_ker_pencilW3_eq_three_mul ι huv, ker_pencilP3_zero, finrank_imQuat_local]

end ThreeSectorOnW

end ThreeSector

end Papers.arxiv_2610_26613
