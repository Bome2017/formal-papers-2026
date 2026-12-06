module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2605_04688.StateStability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Backward Linear Adjoint System and Joint Continuity

Third-order spatial directional operator $w \mapsto J\nabla_x^3 \psi(t, X)[w, a]$, Euclidean
adjoints of the state linearization operators, Carathéodory construction and uniqueness of the
backward adjoint trajectory $(p, q)$ solving (`eq:adjoint`), sharp uniform bounds, time
$1/2$-Hölder and spatial Lipschitz regularity, and joint continuity on $[0, T] \times [0, 1]$
(Lemma `lem:adjoint_wp`).

## Main declarations

* `Papers.arxiv_2605_04688.velThirdOrder`, `Papers.arxiv_2605_04688.norm_velThirdOrder_le`,
  `Papers.arxiv_2605_04688.norm_velThirdOrder_adjoint_le`: third-order spatial operator
  $w \mapsto J\nabla_x^3 \psi(x)[w, a]$ and its sharp $B^{(3)}$ operator-norm bounds on
  $\overline{\Omega}$.
* `Papers.arxiv_2605_04688.exists_velJacobian_extBasis_taylor_bound`: global second-order Taylor
  remainder estimate for the extended velocity Jacobian.
* `Papers.arxiv_2605_04688.adjointQ`, `Papers.arxiv_2605_04688.adjointP`,
  `Papers.arxiv_2605_04688.adjoint_unique`: unique backward Carathéodory solution $(p, q)$ of
  (`eq:adjoint_p`)--(`eq:adjoint_tc`).
* `Papers.arxiv_2605_04688.adjointQBoundU`, `Papers.arxiv_2605_04688.adjointPBoundU`,
  `Papers.arxiv_2605_04688.norm_adjointQ_le`, `Papers.arxiv_2605_04688.norm_adjointP_le`:
  uniform $L^\infty([0, T] \times [0, 1])$ bounds on $q$ and $p$.
* `Papers.arxiv_2605_04688.continuousOn_adjointP`,
  `Papers.arxiv_2605_04688.continuousOn_adjointQ`,
  `Papers.arxiv_2605_04688.continuousOn_adjointPair`,
  `Papers.arxiv_2605_04688.adjoint_wellPosed`: joint continuity on $[0, T] \times [0, 1]$ and
  bundled well-posedness of the adjoint system (Lemma `lem:adjoint_wp`).

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 3.2 (Lemma 3.7 (`lem:adjoint_wp`), lines 526--551): `velThirdOrder`, `adjointP`,
    `adjointQ`,
    `continuousOn_adjointPair`, `adjoint_wellPosed`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

section AlgebraicHelpers

private lemma neg_neg_sub_eq_add {G : Type*} [AddCommGroup G] (x y : G) :
    -(-x - y) = x + y := by abel

private lemma neg_sub_neg_sub_eq {G : Type*} [AddCommGroup G] (a b c d : G) :
    (-a - b) - (-c - d) = -((a - c) + (b - d)) := by abel

private lemma sub_add_of_add_eq {G : Type*} [AddCommGroup G] (yT x y z : G) (h : x + y = z) :
    (yT + y) - (yT + z) = -x := by
  rw [← h]; abel

private lemma clm_apply_sub_split {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L₁ L₂ : E →L[ℝ] F) (v₁ v₂ : E) :
    L₁ v₁ - L₂ v₂ = L₁ (v₁ - v₂) + (L₁ - L₂) v₂ := by
  rw [map_sub, sub_apply]; abel

end AlgebraicHelpers

/-! ### Third-order spatial operator $J\nabla_x^3 \psi[\cdot, a]$ and extended bounds -/

section ThirdOrderOperators

private lemma norm_flip_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] (F →L[ℝ] G)) (v : F) : ‖B.flip v‖ ≤ ‖B‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg B) (norm_nonneg v))
    fun w ↦ ?_
  rw [ContinuousLinearMap.flip_apply]
  calc ‖B w v‖
    _ ≤ ‖B w‖ * ‖v‖ := (B w).le_opNorm v
    _ ≤ (‖B‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm w) (norm_nonneg v)
    _ = (‖B‖ * ‖v‖) * ‖w‖ := by ring

private noncomputable def flipOp :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) →L[ℝ]
    (EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ B.flip
      map_add' := fun B₁ B₂ ↦ by ext a w; simp
      map_smul' := fun c B ↦ by ext a w; simp }
    1 fun B ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun a ↦ norm_flip_le B a

/-- Third-order spatial directional operator $w \mapsto J\nabla_x^3 \psi(x)[w, a]$, defined as the
spatial Fréchet derivative of `velJacobian h v` at $x$ in direction $w$ evaluated at $a$. -/
@[nolint defsWithUnderscore]
noncomputable def velThirdOrder {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x a : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (fderiv ℝ (velJacobian h v) x).flip a

/-- Definitional unfolding of `velThirdOrder`. -/
lemma velThirdOrder_def {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x a : EuclideanSpace ℝ (Fin 2)) :
    velThirdOrder h v x a = (fderiv ℝ (velJacobian h v) x).flip a := by
  rw [velThirdOrder]

@[simp]
lemma velThirdOrder_apply {N : ℕ} (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (x a w : EuclideanSpace ℝ (Fin 2)) :
    velThirdOrder h v x a w = fderiv ℝ (velJacobian h v) x w a := by
  rw [velThirdOrder_def, ContinuousLinearMap.flip_apply]

/-- Sharp operator-norm bound $\|J\nabla_x^2 \psi(x)^\top\|_{\mathrm{op}} \le
\sqrt{N}\,B^{(2)}\,|v|$ for $x \in \overline{\Omega}$. -/
theorem norm_velJacobian_adjoint_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    ‖(velJacobian h v x).adjoint‖ ≤ Real.sqrt N * basisConst Ω h 2 * ‖v‖ := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_velJacobian_le hΩ hb v hx

/-- Sharp operator-norm bound $\|J\nabla_x^3 \psi(x)[\cdot, a]\|_{\mathrm{op}} \le
\sqrt{N}\,B^{(3)}\,|v|\,|a|$ for $x \in \overline{\Omega}$. -/
theorem norm_velThirdOrder_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ‖velThirdOrder h v x a‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖v‖ * ‖a‖ := by
  rw [velThirdOrder_def]
  exact (norm_flip_le _ a).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_velJacobian_le hΩ hb v hx) (norm_nonneg a))

/-- Sharp operator-norm bound on the Euclidean adjoint
$\|(J\nabla_x^3 \psi(x)[\cdot, a])^\top\|_{\mathrm{op}} \le \sqrt{N}\,B^{(3)}\,|v|\,|a|$ for
$x \in \overline{\Omega}$. -/
theorem norm_velThirdOrder_adjoint_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ‖(velThirdOrder h v x a).adjoint‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖v‖ * ‖a‖ := by
  rw [LinearIsometryEquiv.norm_map]
  exact norm_velThirdOrder_le hΩ hb v hx a

/-- On $\overline{\Omega}$, the spatial derivative of the extended velocity Jacobian agrees with
`fderiv ℝ (velJacobian h v)`. -/
theorem fderiv_velJacobian_extBasis_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    fderiv ℝ (velJacobian (extBasis hΩ hb) v) x = fderiv ℝ (velJacobian h v) x := by
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  have hev : velJacobian (extBasis hΩ hb) v =ᶠ[𝓝 x] velJacobian h v := by
    filter_upwards [hU_open.mem_nhds (hU_sub hx)] with y hy
    rw [velJacobian_def, velJacobian_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hev_g : gradient (extBasis hΩ hb k) =ᶠ[𝓝 y] gradient (h k) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      have hev_z : extBasis hΩ hb k =ᶠ[𝓝 z] h k :=
        Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) (hU_eq k)
      simp only [gradient, hev_z.fderiv_eq]
    rw [hev_g.fderiv_eq]
  exact hev.fderiv_eq

/-- On $\overline{\Omega}$, `velThirdOrder (extBasis hΩ hb)` coincides with `velThirdOrder h`. -/
theorem velThirdOrder_extBasis_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω)
    (a : EuclideanSpace ℝ (Fin 2)) :
    velThirdOrder (extBasis hΩ hb) v x a = velThirdOrder h v x a := by
  rw [velThirdOrder_def, velThirdOrder_def, fderiv_velJacobian_extBasis_eq_on_closure hΩ hb v hx]

private lemma contDiff_and_compactSupport_extBasisJac {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N) :
    ContDiff ℝ 2 (fun x ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) ∧
    HasCompactSupport (fun x ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) := by
  have hgrad_smooth : ContDiff ℝ 3 (gradient (extBasis hΩ hb k)) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
      ((contDiff_extBasis hΩ hb k).fderiv_right (m := 3) (by simp))
  have hgrad_supp : HasCompactSupport (gradient (extBasis hΩ hb k)) := by
    refine (hasCompactSupport_extBasis hΩ hb k).of_isClosed_subset isClosed_closure ?_
    refine (isClosed_tsupport _).closure_subset_iff.mpr fun x hx ↦ ?_
    by_contra hnot
    have hev : extBasis hΩ hb k =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact hx (by simp [gradient, hev.fderiv_eq])
  let compJ := ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) symplecticJ
  have heq : (fun x ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)) =
      fun x ↦ compJ (fderiv ℝ (gradient (extBasis hΩ hb k)) x) := rfl
  rw [heq]
  exact ⟨compJ.contDiff.comp (hgrad_smooth.fderiv_right (m := 2) (by norm_num)),
    (hgrad_supp.fderiv ℝ).comp_left (map_zero compJ)⟩

private lemma fderiv_velJacobian_extBasis_eq_sum {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (velJacobian (extBasis hΩ hb) v) x =
      ∑ k : Fin N, v k •
        fderiv ℝ (fun y ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y)) x := by
  have hfun : velJacobian (extBasis hΩ hb) v =
      fun y ↦ ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y)) :=
    funext fun y ↦ velJacobian_def _ v y
  rw [hfun]
  have hfd : HasFDerivAt
      (fun y ↦ ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y)))
      (∑ k : Fin N, v k •
        fderiv ℝ (fun y ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y)) x) x :=
    HasFDerivAt.fun_sum fun k _ ↦
      (((contDiff_and_compactSupport_extBasisJac hΩ hb k).1.differentiable
        (by norm_num) x).hasFDerivAt).const_smul (v k)
  exact hfd.fderiv

/-- Global operator-norm bound on `velJacobian (extBasis hΩ hb)` across $\mathbb{R}^2$. -/
theorem exists_velJacobian_extBasis_bound {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)),
      ‖velJacobian (extBasis hΩ hb) v x‖ ≤ C * ‖v‖ := by
  have hk : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x)‖ ≤ M := fun k ↦ by
    obtain ⟨hsmooth, hsupp⟩ := contDiff_and_compactSupport_extBasisJac hΩ hb k
    obtain ⟨M₀, hM₀⟩ := hsmooth.continuous.norm.bddAbove_range_of_hasCompactSupport
      (hsupp.comp_left norm_zero)
    exact ⟨max M₀ 0, le_max_right _ _,
      fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hk
  refine ⟨∑ k : Fin N, M k, Finset.sum_nonneg fun k _ ↦ hM_nn k, fun v x ↦ ?_⟩
  rw [velJacobian_def]
  calc ‖∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x))‖
    _ ≤ ∑ k : Fin N, ‖v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) x))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin N, ‖v‖ * M k := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (PiLp.norm_apply_le v k) (hM_le k x) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ k : Fin N, M k) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Global uniform bound and spatial Lipschitz bound on `fderiv ℝ (velJacobian (extBasis hΩ hb) v)`
across $\mathbb{R}^2$. -/
theorem exists_fderiv_velJacobian_extBasis_bound_lip {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ (M₃ L₃ : ℝ), 0 ≤ M₃ ∧ 0 ≤ L₃ ∧
      (∀ (v : EuclideanSpace ℝ (Fin N)) (x : EuclideanSpace ℝ (Fin 2)),
        ‖fderiv ℝ (velJacobian (extBasis hΩ hb) v) x‖ ≤ M₃ * ‖v‖) ∧
      (∀ (v : EuclideanSpace ℝ (Fin N)) (x y : EuclideanSpace ℝ (Fin 2)),
        ‖fderiv ℝ (velJacobian (extBasis hΩ hb) v) x -
          fderiv ℝ (velJacobian (extBasis hΩ hb) v) y‖ ≤ L₃ * ‖v‖ * ‖x - y‖) := by
  have hk : ∀ k : Fin N, ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x, ‖fderiv ℝ
        (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x‖ ≤ M) ∧
      (∀ x y, ‖fderiv ℝ
        (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x -
        fderiv ℝ
        (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) y‖ ≤
        L * ‖x - y‖) := fun k ↦ by
    obtain ⟨hsmooth, hsupp⟩ := contDiff_and_compactSupport_extBasisJac hΩ hb k
    let Jk := fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)
    have hfd_smooth : ContDiff ℝ 1 (fderiv ℝ Jk) := hsmooth.fderiv_right (m := 1) (by norm_num)
    have hfd_supp : HasCompactSupport (fderiv ℝ Jk) := hsupp.fderiv ℝ
    have hfd2_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ Jk)) := hfd_supp.fderiv ℝ
    obtain ⟨M₀, hM₀⟩ := hfd_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
      (hfd_supp.comp_left norm_zero)
    obtain ⟨L₀, hL₀⟩ :=
      (hfd_smooth.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
        (hfd2_supp.comp_left norm_zero)
    let M := max M₀ 0
    let L := max L₀ 0
    have hL_nn : 0 ≤ L := le_max_right _ _
    have hlip := lipschitzWith_of_nnNorm_fderiv_le (hfd_smooth.differentiable one_ne_zero)
      (C := Real.toNNReal L) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nn]
        exact (hL₀ (mem_range_self z)).trans (le_max_left _ _)
    refine ⟨M, L, le_max_right _ _, hL_nn,
      fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left _ _), fun x y ↦ ?_⟩
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL_nn] using hlip.dist_le_mul x y
  choose M L hM_nn hL_nn hM_le hL_le using hk
  refine ⟨∑ k : Fin N, M k, ∑ k : Fin N, L k,
    Finset.sum_nonneg fun k _ ↦ hM_nn k, Finset.sum_nonneg fun k _ ↦ hL_nn k,
    fun v x ↦ ?_, fun v x y ↦ ?_⟩
  · rw [fderiv_velJacobian_extBasis_eq_sum hΩ hb v x]
    calc ‖∑ k : Fin N, v k •
            fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x‖
      _ ≤ ∑ k : Fin N, ‖v k •
            fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin N, ‖v‖ * M k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le v k) (hM_le k x) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ k : Fin N, M k) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
  · rw [fderiv_velJacobian_extBasis_eq_sum hΩ hb v x,
      fderiv_velJacobian_extBasis_eq_sum hΩ hb v y, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin N, (v k •
            fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x -
            v k •
            fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) y)‖
      _ ≤ ∑ k : Fin N, ‖v k •
            (fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) x -
              fderiv ℝ (fun z ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) z)) y)‖ :=
        by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
          rw [smul_sub]
      _ ≤ ∑ k : Fin N, ‖v‖ * (L k * ‖x - y‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le v k) (hL_le k x y) (norm_nonneg _) (norm_nonneg _)
      _ = (∑ k : Fin N, L k) * ‖v‖ * ‖x - y‖ := by
          simp only [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Global second-order Taylor remainder bound for the extended velocity Jacobian:
$\|J\nabla_x^2 \tilde{\psi}(y) - J\nabla_x^2 \tilde{\psi}(x) -
D(J\nabla_x^2 \tilde{\psi})(x)(y - x)\|_{\mathrm{op}} \le C_4\,|v|\,\|y - x\|^2$. -/
theorem exists_velJacobian_extBasis_taylor_bound {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ (v : EuclideanSpace ℝ (Fin N)) (x y : EuclideanSpace ℝ (Fin 2)),
      ‖velJacobian (extBasis hΩ hb) v y - velJacobian (extBasis hΩ hb) v x -
        fderiv ℝ (velJacobian (extBasis hΩ hb) v) x (y - x)‖ ≤
        C₄ * ‖v‖ * ‖y - x‖ ^ 2 := by
  obtain ⟨_, L₃, _, hL₃_nn, _, hL₃_lip⟩ := exists_fderiv_velJacobian_extBasis_bound_lip hΩ hb
  refine ⟨L₃, hL₃_nn, fun v x y ↦ ?_⟩
  let Jv := velJacobian (extBasis hΩ hb) v
  have hJv_diff : ∀ z, DifferentiableAt ℝ Jv z := fun z ↦ by
    have hfun : Jv =
        fun w ↦ ∑ k : Fin N, v k • (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) w)) :=
      funext fun w ↦ velJacobian_def _ v w
    rw [hfun]
    exact DifferentiableAt.fun_sum fun k _ ↦
      (((contDiff_and_compactSupport_extBasisJac hΩ hb k).1.differentiable
        (by norm_num) z).const_smul (v k))
  let g := fun z ↦ Jv z - fderiv ℝ Jv x z
  have hg_diff : ∀ z, HasFDerivAt g (fderiv ℝ Jv z - fderiv ℝ Jv x) z := fun z ↦
    (hJv_diff z).hasFDerivAt.sub (fderiv ℝ Jv x).hasFDerivAt
  have hseg : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z‖ ≤ (L₃ * ‖v‖) * ‖y - x‖ := fun z hz ↦ by
    rw [(hg_diff z).fderiv]
    obtain ⟨a, b, _, hb', hab, rfl⟩ := hz
    have hzx : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
      have hsub : a • x + b • y - x = b • (y - x) := by
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb']
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact (hL₃_lip v (a • x + b • y) x).trans
      (mul_le_mul_of_nonneg_left hzx (mul_nonneg hL₃_nn (norm_nonneg v)))
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg_diff z).differentiableAt) hseg (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hg_sub : g y - g x = Jv y - Jv x - fderiv ℝ Jv x (y - x) := by
    simp only [g, map_sub]; abel
  rw [hg_sub] at hmvt
  simpa only [Jv, sq, mul_assoc] using hmvt

/-- Strong measurability and $L^1$ integrability of `velJacobian (extBasis hΩ hb)` along any
continuous trajectory on $[0, T]$. -/
theorem aestronglyMeasurable_and_integrableOn_velJacobian_ext
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) {X : ℝ → EuclideanSpace ℝ (Fin 2)} (hX : ContinuousOn X (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (X t))
      (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (X t)‖) (Icc 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (X t))
      (volume.restrict (Icc 0 T)) := by
    have hfun : (fun t ↦ velJacobian (extBasis hΩ hb) (u t) (X t)) =
        fun t ↦ ∑ k : Fin N, u t k •
          (symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) (X t))) :=
      funext fun t ↦ velJacobian_def _ _ _
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hcoord : AEStronglyMeasurable (fun t ↦ u t k) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hop_cont : ContinuousOn
        (fun t ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) (X t))) (Icc 0 T) :=
      (contDiff_and_compactSupport_extBasisJac hΩ hb k).1.continuous.comp_continuousOn hX
    exact hcoord.smul (hop_cont.aestronglyMeasurable measurableSet_Icc)
  obtain ⟨C, _, hC_le⟩ := exists_velJacobian_extBasis_bound hΩ hb
  refine ⟨hmeas, Integrable.mono' ((integrableOn_norm_control u).const_mul C) hmeas.norm ?_⟩
  refine Eventually.of_forall fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hC_le (u t) (X t)

/-- Strong measurability and $L^1$ integrability of `velThirdOrder (extBasis hΩ hb)` along any
continuous pair of trajectories $(X, a)$ on $[0, T]$. -/
theorem aestronglyMeasurable_and_integrableOn_velThirdOrder_ext
    {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) {X a : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hX : ContinuousOn X (Icc 0 T)) (ha : ContinuousOn a (Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t))
      (volume.restrict (Icc 0 T)) ∧
    IntegrableOn (fun t ↦ ‖velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t)‖) (Icc 0 T) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t))
      (volume.restrict (Icc 0 T)) := by
    have hfun : (fun t ↦ velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t)) =
        fun t ↦ ∑ k : Fin N, u t k •
          (flipOp (fderiv ℝ (fun y ↦ symplecticJ.comp
            (fderiv ℝ (gradient (extBasis hΩ hb k)) y)) (X t)) (a t)) := by
      ext t w
      simp only [velThirdOrder_apply, fderiv_velJacobian_extBasis_eq_sum hΩ hb (u t) (X t),
        sum_apply, smul_apply, flipOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousLinearMap.flip_apply]
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hcoord : AEStronglyMeasurable (fun t ↦ u t k) (volume.restrict (Icc 0 T)) :=
      (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hfd_cont : Continuous
        (fderiv ℝ (fun y ↦ symplecticJ.comp (fderiv ℝ (gradient (extBasis hΩ hb k)) y))) :=
      ((contDiff_and_compactSupport_extBasisJac hΩ hb k).1.fderiv_right
        (m := 1) (by norm_num)).continuous
    have hop_cont : ContinuousOn
        (fun t ↦ flipOp (fderiv ℝ (fun y ↦ symplecticJ.comp
          (fderiv ℝ (gradient (extBasis hΩ hb k)) y)) (X t)) (a t)) (Icc 0 T) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        ((flipOp.continuous.comp_continuousOn (hfd_cont.comp_continuousOn hX)).prodMk ha)
    exact hcoord.smul (hop_cont.aestronglyMeasurable measurableSet_Icc)
  obtain ⟨M₃, _, hM₃_nn, _, hM₃_le, _⟩ := exists_fderiv_velJacobian_extBasis_bound_lip hΩ hb
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  let C := M₃ * max Ma 0
  refine ⟨hmeas, Integrable.mono' ((integrableOn_norm_control u).const_mul C) hmeas.norm ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have ha_le : ‖a t‖ ≤ max Ma 0 := (hMa t ht).trans (le_max_left Ma 0)
  have hflip_le : ‖velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t)‖ ≤
      ‖fderiv ℝ (velJacobian (extBasis hΩ hb) (u t)) (X t)‖ * ‖a t‖ := by
    rw [velThirdOrder_def]
    exact norm_flip_le _ _
  calc ‖velThirdOrder (extBasis hΩ hb) (u t) (X t) (a t)‖
    _ ≤ (M₃ * ‖u t‖) * max Ma 0 :=
        hflip_le.trans (mul_le_mul (hM₃_le (u t) (X t)) ha_le (norm_nonneg _)
          (mul_nonneg hM₃_nn (norm_nonneg _)))
    _ = C * ‖u t‖ := by dsimp only [C]; ring

end ThirdOrderOperators

/-! ### Backward Carathéodory construction of $(p, q)$ and uniqueness -/

section AdjointConstruction

/-- Backward $L^1$-Carathéodory-Lipschitz property for the tangent-adjoint equation
(`eq:adjoint_q`). -/
theorem isCaratheodoryLipschitzOn_adjointQ {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t q ↦ -(velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint q - 0)
      0 T (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)‖) := by
  obtain ⟨hmeas, hint⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  exact ODE.isCaratheodoryLipschitzOn_neg_adjoint hT hmeas hint integrableOn_zero

/-- Tangent adjoint $q(t, s)$ solving $-\partial_t q(t, s) = J\nabla_x^2 \psi(t, X(t, s))^\top
q(t, s)$ with terminal condition $q(T, s) = -\nabla\ell_\varepsilon(a(T, s))$ (`eq:adjoint_q`,
`eq:adjoint_tc`). -/
@[nolint defsWithUnderscore]
noncomputable def adjointQ {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).backwardSol
    (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s)) t

/-- Definitional unfolding of `adjointQ`. -/
lemma adjointQ_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    adjointQ hΩ hb hT ε u γ₀ t s =
      (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).backwardSol
        (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s)) t := by
  rw [adjointQ]

@[simp]
theorem adjointQ_terminal {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    adjointQ hΩ hb hT ε u γ₀ T s = -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) :=
  (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).backwardSol_terminal _

/-- Time continuity of $t \mapsto q(t, s)$ on $[0, T]$. -/
theorem continuousOn_adjointQ_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ adjointQ hΩ hb hT ε u γ₀ t s) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).continuousOn_backwardSol _

/-- Absolute continuity of $t \mapsto q(t, s)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_adjointQ {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ adjointQ hΩ hb hT ε u γ₀ t s) 0 T :=
  (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).absolutelyContinuousOnInterval_backwardSol _

private lemma integrableOn_adjointP_forcing_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    IntegrableOn (fun t ↦
      (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
        (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s)) (Icc 0 T) := by
  obtain ⟨hB_meas, hB_int⟩ := aestronglyMeasurable_and_integrableOn_velThirdOrder_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s) (continuousOn_stateTan_time hΩ hb hT u γ₀ s)
  have hq_cont := continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s
  have hadj_meas : AEStronglyMeasurable
      (fun t ↦ (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
        (stateTan hΩ hb hT u γ₀ t s)).adjoint) (volume.restrict (Icc 0 T)) :=
    ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hB_meas
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
        (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s))
      (volume.restrict (Icc 0 T)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hadj_meas.prodMk (hq_cont.aestronglyMeasurable measurableSet_Icc))
  obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  refine Integrable.mono' (hB_int.mul_const (max Mq 0)) hmeas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ?_
  let B := velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
    (stateTan hΩ hb hT u γ₀ t s)
  calc ‖B.adjoint (adjointQ hΩ hb hT ε u γ₀ t s)‖
    _ ≤ ‖B.adjoint‖ * ‖adjointQ hΩ hb hT ε u γ₀ t s‖ :=
        B.adjoint.le_opNorm (adjointQ hΩ hb hT ε u γ₀ t s)
    _ = ‖B‖ * ‖adjointQ hΩ hb hT ε u γ₀ t s‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖B‖ * max Mq 0 :=
        mul_le_mul_of_nonneg_left ((hMq t ht).trans (le_max_left Mq 0)) (norm_nonneg B)

/-- Backward $L^1$-Carathéodory-Lipschitz property for the position-adjoint equation
(`eq:adjoint_p`). -/
theorem isCaratheodoryLipschitzOn_adjointP {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ODE.IsCaratheodoryLipschitzOn
      (fun t p ↦ -(velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint p -
        (velThirdOrder (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s))
      0 T (fun t ↦ ‖velJacobian (extBasis hΩ hb) (u t) (statePos hΩ hb hT u γ₀ t s)‖) := by
  obtain ⟨hmeas, hint⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  exact ODE.isCaratheodoryLipschitzOn_neg_adjoint hT hmeas hint
    (integrableOn_adjointP_forcing_ext hΩ hb hT ε u γ₀ s)

/-- Position adjoint $p(t, s)$ solving $-\partial_t p(t, s) = J\nabla_x^2 \psi(t, X(t, s))^\top
p(t, s) + (J\nabla_x^3 \psi(t, X(t, s))[\cdot, a(t, s)])^\top q(t, s)$ with terminal condition
$p(T, s) = 0$ (`eq:adjoint_p`, `eq:adjoint_tc`). -/
@[nolint defsWithUnderscore]
noncomputable def adjointP {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).backwardSol 0 t

/-- Definitional unfolding of `adjointP`. -/
lemma adjointP_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (t s : ℝ) :
    adjointP hΩ hb hT ε u γ₀ t s =
      (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).backwardSol 0 t := by
  rw [adjointP]

@[simp]
theorem adjointP_terminal {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    adjointP hΩ hb hT ε u γ₀ T s = 0 :=
  (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).backwardSol_terminal 0

/-- Time continuity of $t \mapsto p(t, s)$ on $[0, T]$. -/
theorem continuousOn_adjointP_time {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    ContinuousOn (fun t ↦ adjointP hΩ hb hT ε u γ₀ t s) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).continuousOn_backwardSol 0

/-- Absolute continuity of $t \mapsto p(t, s)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_adjointP {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ adjointP hΩ hb hT ε u γ₀ t s) 0 T :=
  (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).absolutelyContinuousOnInterval_backwardSol
    0

/-- Extended backward integral equation for `adjointQ` on $[0, T]$. -/
theorem adjointQ_eq_add_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    adjointQ hΩ hb hT ε u γ₀ t s =
      -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) + ∫ τ in t..T,
        (velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
          (adjointQ hΩ hb hT ε u γ₀ τ s) := by
  let hf := isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s
  have h1 := hf.backwardSol_eq_sub_intervalIntegral
    (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s)) t ht
  rw [adjointQ_def, h1, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [← adjointQ_def, sub_zero, neg_neg]

/-- Backward integral equation for `adjointQ` on $[0, T] \times [0, 1]$ (`eq:adjoint_q`,
`eq:adjoint_tc`). -/
theorem adjointQ_eq_add_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    adjointQ hΩ hb hT ε u γ₀ t s =
      -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) + ∫ τ in t..T,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
          (adjointQ hΩ hb hT ε u γ₀ τ s) := by
  rw [adjointQ_eq_add_intervalIntegral_ext hΩ hb hT ε u γ₀ s ht]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.2] at hτ
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
    (statePos_mem_closure hΩ hb hT u hγ ⟨ht.1.trans hτ.1, hτ.2⟩ hs)]

/-- Extended backward integral equation for `adjointP` on $[0, T]$. -/
theorem adjointP_eq_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    adjointP hΩ hb hT ε u γ₀ t s =
      ∫ τ in t..T,
        ((velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
          (adjointP hΩ hb hT ε u γ₀ τ s) +
        (velThirdOrder (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s)).adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)) := by
  let hf := isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s
  have h1 := hf.backwardSol_eq_sub_intervalIntegral 0 t ht
  rw [adjointP_def, h1, zero_sub, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [← adjointP_def]
    exact neg_neg_sub_eq_add _ _

/-- Backward integral equation for `adjointP` on $[0, T] \times [0, 1]$ (`eq:adjoint_p`,
`eq:adjoint_tc`). -/
theorem adjointP_eq_intervalIntegral {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    adjointP hΩ hb hT ε u γ₀ t s =
      ∫ τ in t..T,
        ((velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
          (adjointP hΩ hb hT ε u γ₀ τ s) +
        (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s)).adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)) := by
  rw [adjointP_eq_intervalIntegral_ext hΩ hb hT ε u γ₀ s ht]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.2] at hτ
  have hcl := statePos_mem_closure hΩ hb hT u hγ ⟨ht.1.trans hτ.1, hτ.2⟩ hs
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl]

/-- Almost-everywhere differential equation for `adjointQ` (`eq:adjoint_q`). -/
theorem ae_hasDerivAt_adjointQ {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s)
        (-(velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint
          (adjointQ hΩ hb hT ε u γ₀ t s)) t := by
  have hderiv := (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s).ae_hasDerivAt_backwardSol
    (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s))
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
  have ht' := ht hmem
  rw [sub_zero, velJacobian_extBasis_eq_on_closure hΩ hb (u t)
    (statePos_mem_closure hΩ hb hT u hγ hmem hs)] at ht'
  exact ht'

/-- Almost-everywhere differential equation for `adjointP` (`eq:adjoint_p`). -/
theorem ae_hasDerivAt_adjointP {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ adjointP hΩ hb hT ε u γ₀ τ s)
        (-(velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint
          (adjointP hΩ hb hT ε u γ₀ t s) -
        (velThirdOrder h (u t) (statePos hΩ hb hT u γ₀ t s)
          (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s)) t := by
  have hderiv := (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s).ae_hasDerivAt_backwardSol 0
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
  have hcl := statePos_mem_closure hΩ hb hT u hγ hmem hs
  have ht' := ht hmem
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u t) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u t) hcl] at ht'
  exact ht'

/-- Uniqueness of the backward adjoint system (`eq:adjoint`): any continuous pair $(p, q)$ on
$[0, T]$ solving the backward integral equations coincides with `(adjointP · s, adjointQ · s)`. -/
theorem adjoint_unique {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (ε : ℝ) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1)
    {p q : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp_cont : ContinuousOn p (Icc 0 T)) (hq_cont : ContinuousOn q (Icc 0 T))
    (hp_sol : ∀ t ∈ Icc 0 T,
      p t = ∫ τ in t..T,
        ((velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (p τ) +
        (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
          (stateTan hΩ hb hT u γ₀ τ s)).adjoint (q τ)))
    (hq_sol : ∀ t ∈ Icc 0 T,
      q t = -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) + ∫ τ in t..T,
        (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (q τ)) :
    EqOn p (fun t ↦ adjointP hΩ hb hT ε u γ₀ t s) (Icc 0 T) ∧
      EqOn q (fun t ↦ adjointQ hΩ hb hT ε u γ₀ t s) (Icc 0 T) := by
  let hfQ := isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s
  let hfP := isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s
  have hq_eq : EqOn q (fun t ↦ adjointQ hΩ hb hT ε u γ₀ t s) (Icc 0 T) := by
    refine hfQ.eqOn_backwardSol_of_eq_sub_intervalIntegral hq_cont fun t ht ↦ ?_
    rw [hq_sol t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.2] at hτ
    rw [sub_zero, neg_neg, velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
      (statePos_mem_closure hΩ hb hT u hγ ⟨ht.1.trans hτ.1, hτ.2⟩ hs)]
  refine ⟨?_, hq_eq⟩
  refine hfP.eqOn_backwardSol_of_eq_sub_intervalIntegral hp_cont fun t ht ↦ ?_
  rw [hp_sol t ht, zero_sub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.2] at hτ
  have hτT : τ ∈ Icc 0 T := ⟨ht.1.trans hτ.1, hτ.2⟩
  have hcl := statePos_mem_closure hΩ hb hT u hγ hτT hs
  rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
    velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl, hq_eq hτT]
  exact (neg_neg_sub_eq_add _ _).symm

end AdjointConstruction

/-! ### Uniform bounds, regularity, joint continuity, and Lemma `lem:adjoint_wp` -/

section AdjointRegularityAndWellPosedness

/-- Uniform $u$-dependent bound on the tangent adjoint $q(t, s)$:
$M_q(u) = \exp\bigl(\sqrt{N}\,B^{(2)}\int_0^T |u(\tau)|\,d\tau\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def adjointQBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (u : ControlSpace N T) : ℝ :=
  Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖)

/-- Definitional unfolding of `adjointQBoundU`. -/
lemma adjointQBoundU_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (u : ControlSpace N T) :
    adjointQBoundU Ω h u =
      Real.exp (Real.sqrt N * basisConst Ω h 2 * ∫ τ in (0 : ℝ)..T, ‖u τ‖) := by
  rw [adjointQBoundU]

/-- Uniform $u$-dependent bound on the position adjoint $p(t, s)$. -/
@[nolint defsWithUnderscore]
noncomputable def adjointPBoundU (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) : ℝ :=
  (Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u *
    ∫ τ in (0 : ℝ)..T, ‖u τ‖) * adjointQBoundU Ω h u

/-- Definitional unfolding of `adjointPBoundU`. -/
lemma adjointPBoundU_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) {N : ℕ} {T : ℝ}
    (h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (u : ControlSpace N T) :
    adjointPBoundU Ω h γ₀ u =
      (Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u *
        ∫ τ in (0 : ℝ)..T, ‖u τ‖) * adjointQBoundU Ω h u := by
  rw [adjointPBoundU]

private lemma exp_integral_velJacobian_ext_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    Real.exp (∫ τ in t..T,
      ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖) ≤
      adjointQBoundU Ω h u := by
  rw [adjointQBoundU_def]
  refine Real.exp_le_exp.mpr ?_
  obtain ⟨_, hk_int⟩ := aestronglyMeasurable_and_integrableOn_velJacobian_ext hΩ hb u
    (continuousOn_statePos_time hΩ hb hT u γ₀ s)
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have hk_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr (hk_int.mono_set hsub)
  have hu_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (((integrableOn_norm_control u).mono_set hsub).const_mul (Real.sqrt N * basisConst Ω h 2))
  have h1 : (∫ τ in t..T,
      ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖) ≤
      ∫ τ in t..T, Real.sqrt N * basisConst Ω h 2 * ‖u τ‖ := by
    refine intervalIntegral.integral_mono_on ht.2 hk_i hu_i fun τ hτ ↦ ?_
    have hcl := statePos_mem_closure hΩ hb hT u hγ (hsub hτ) hs
    rw [velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl]
    exact norm_velJacobian_le hΩ hb (u τ) hcl
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
    (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))

private lemma norm_backwardSol_sub_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s₁ : ℝ} (hs₁ : s₁ ∈ Icc 0 1)
    (f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (pb₁ : EuclideanSpace ℝ (Fin 2)) (p₂ : ℝ → EuclideanSpace ℝ (Fin 2))
    (CT Cg : ℝ) (hCT : 0 ≤ CT) (hCg : 0 ≤ Cg)
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T
      (fun τ ↦ ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₁)‖))
    (hp₂_cont : ContinuousOn p₂ (Icc 0 T))
    (hf₂_int : IntegrableOn (fun τ ↦ f₂ τ (p₂ τ)) (Icc 0 T))
    (hp₂_sol : ∀ r ∈ Icc 0 T, p₂ r = p₂ T - ∫ τ in r..T, f₂ τ (p₂ τ))
    (hT_le : ‖pb₁ - p₂ T‖ ≤ CT)
    (hrem_le : ∀ τ ∈ Icc 0 T, ‖f₁ τ (p₂ τ) - f₂ τ (p₂ τ)‖ ≤ Cg * ‖u τ‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖hf₁.backwardSol pb₁ t - p₂ t‖ ≤
      (CT + Cg * ∫ τ in (0 : ℝ)..T, ‖u τ‖) * adjointQBoundU Ω h u := by
  have hgr := ODE.norm_sub_le_of_eq_sub_intervalIntegral hf₁ (hf₁.continuousOn_backwardSol pb₁)
    hp₂_cont hf₂_int
    (fun r hr ↦ by
      rw [hf₁.backwardSol_terminal]
      exact hf₁.backwardSol_eq_sub_intervalIntegral pb₁ r hr)
    hp₂_sol t ht
  rw [hf₁.backwardSol_terminal] at hgr
  have hdiff_int : IntegrableOn (fun τ ↦ ‖f₁ τ (p₂ τ) - f₂ τ (p₂ τ)‖) (Icc 0 T) :=
    ((hf₁.integrableOn_comp hp₂_cont).sub hf₂_int).norm
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
  have hi_lhs := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (hdiff_int.mono_set hsub)
  have hi_rhs := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (((integrableOn_norm_control u).mono_set hsub).const_mul Cg)
  have hint_le : (∫ τ in t..T, ‖f₁ τ (p₂ τ) - f₂ τ (p₂ τ)‖) ≤
      Cg * ∫ τ in (0 : ℝ)..T, ‖u τ‖ := by
    refine (intervalIntegral.integral_mono_on ht.2 hi_lhs hi_rhs fun τ hτ ↦
      hrem_le τ (hsub hτ)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (integrableOn_norm_control u)))
      hCg
  refine hgr.trans (mul_le_mul (add_le_add hT_le hint_le)
    (exp_integral_velJacobian_ext_le hΩ hb hT u hγ ht hs₁) (Real.exp_nonneg _) ?_)
  exact add_nonneg hCT
    (mul_nonneg hCg (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _))

private lemma norm_backwardSol_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s : ℝ} (hs : s ∈ Icc 0 1)
    {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (pb : EuclideanSpace ℝ (Fin 2)) (CT Cg : ℝ) (hCT : 0 ≤ CT) (hCg : 0 ≤ Cg)
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T
      (fun τ ↦ ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s)‖))
    (hT_le : ‖pb‖ ≤ CT)
    (hrem_le : ∀ τ ∈ Icc 0 T, ‖f τ 0‖ ≤ Cg * ‖u τ‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖hf.backwardSol pb t‖ ≤
      (CT + Cg * ∫ τ in (0 : ℝ)..T, ‖u τ‖) * adjointQBoundU Ω h u := by
  simpa only [sub_zero] using
    norm_backwardSol_sub_le hΩ hb hT u hγ hs f (fun _ _ ↦ 0) pb (fun _ ↦ 0) CT Cg hCT hCg hf
      continuousOn_const integrableOn_zero (fun _ _ ↦ by simp)
      (by simpa only [sub_zero] using hT_le)
      (fun τ hτ ↦ by simpa only [sub_zero] using hrem_le τ hτ) ht

private lemma norm_backwardSol_sub_backwardSol_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) {s₁ : ℝ} (hs₁ : s₁ ∈ Icc 0 1)
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {k₂ : ℝ → ℝ}
    (pb₁ pb₂ : EuclideanSpace ℝ (Fin 2)) (CT Cg : ℝ) (hCT : 0 ≤ CT) (hCg : 0 ≤ Cg)
    (hf₁ : ODE.IsCaratheodoryLipschitzOn f₁ 0 T
      (fun τ ↦ ‖velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₁)‖))
    (hf₂ : ODE.IsCaratheodoryLipschitzOn f₂ 0 T k₂)
    (hT_le : ‖pb₁ - pb₂‖ ≤ CT)
    (hrem_le : ∀ τ ∈ Icc 0 T,
      ‖f₁ τ (hf₂.backwardSol pb₂ τ) - f₂ τ (hf₂.backwardSol pb₂ τ)‖ ≤ Cg * ‖u τ‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖hf₁.backwardSol pb₁ t - hf₂.backwardSol pb₂ t‖ ≤
      (CT + Cg * ∫ τ in (0 : ℝ)..T, ‖u τ‖) * adjointQBoundU Ω h u :=
  norm_backwardSol_sub_le hΩ hb hT u hγ hs₁ f₁ f₂ pb₁ (hf₂.backwardSol pb₂) CT Cg hCT hCg hf₁
    (hf₂.continuousOn_backwardSol pb₂)
    (hf₂.integrableOn_comp (hf₂.continuousOn_backwardSol pb₂))
    (fun r hr ↦ by
      rw [hf₂.backwardSol_terminal]
      exact hf₂.backwardSol_eq_sub_intervalIntegral pb₂ r hr)
    (by rwa [hf₂.backwardSol_terminal])
    hrem_le ht

private lemma norm_sub_time_of_backward_integral {N : ℕ} {T : ℝ}
    (u : ControlSpace N T) (y F : ℝ → EuclideanSpace ℝ (Fin 2))
    (yT : EuclideanSpace ℝ (Fin 2)) (C : ℝ) (hC : 0 ≤ C)
    (hF_int : IntegrableOn F (Icc 0 T))
    (hy_sol : ∀ t ∈ Icc 0 T, y t = yT + ∫ τ in t..T, F τ)
    (hF_le : ∀ τ ∈ Icc 0 T, ‖F τ‖ ≤ C * ‖u τ‖)
    {t t' : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) :
    ‖y t - y t'‖ ≤ C * ‖u‖ * Real.sqrt |t - t'| := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b →
      ‖y b - y a‖ ≤ C * ‖u‖ * Real.sqrt (b - a) := by
    intro a b ha hb_mem hab
    have hi_ab := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hF_int.mono_set (Icc_subset_Icc ha.1 hb_mem.2))
    have hi_bT := (intervalIntegrable_iff_integrableOn_Icc_of_le hb_mem.2).mpr
      (hF_int.mono_set (Icc_subset_Icc_left hb_mem.1))
    have hdiff : y b - y a = -∫ τ in a..b, F τ := by
      rw [hy_sol b hb_mem, hy_sol a ha]
      exact sub_add_of_add_eq yT _ _ _
        (intervalIntegral.integral_add_adjacent_intervals hi_ab hi_bT)
    rw [hdiff, norm_neg]
    have hbd_int : IntervalIntegrable (fun τ ↦ C * ‖u τ‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (((integrableOn_norm_control u).mono_set (Icc_subset_Icc ha.1 hb_mem.2)).const_mul C)
    calc ‖∫ τ in a..b, F τ‖
      _ ≤ ∫ τ in a..b, C * ‖u τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (Eventually.of_forall fun τ hτ ↦ hF_le τ ⟨ha.1.trans hτ.1.le, hτ.2.trans hb_mem.2⟩)
            hbd_int
      _ = C * ∫ τ in a..b, ‖u τ‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ C * (Real.sqrt (b - a) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_control_le_sub ha.1 hab hb_mem.2 u) hC
      _ = C * ‖u‖ * Real.sqrt (b - a) := by ring
  rcases le_total t' t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t' t ht' ht h
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle t t' ht ht' h

/-- **Uniform bound on `adjointQ`**: $|q(t, s)| \le M_q(u)$ for all
$(t, s) \in [0, T] \times [0, 1]$ and $\varepsilon > 0$. -/
theorem norm_adjointQ_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖adjointQ hΩ hb hT ε u γ₀ t s‖ ≤ adjointQBoundU Ω h u := by
  rw [adjointQ_def]
  have hbd := norm_backwardSol_le hΩ hb hT u hγ hs
    (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s)) 1 0 zero_le_one le_rfl
    (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s)
    (by rw [norm_neg]; exact norm_regNormGrad_le_one hε _)
    (fun _ _ ↦ by simp) ht
  simpa only [zero_mul, add_zero, one_mul] using hbd

/-- **Uniform bound on `adjointP`**: $|p(t, s)| \le M_p(u)$ for all
$(t, s) \in [0, T] \times [0, 1]$ and $\varepsilon > 0$. -/
theorem norm_adjointP_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖adjointP hΩ hb hT ε u γ₀ t s‖ ≤ adjointPBoundU Ω h γ₀ u := by
  rw [adjointP_def]
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMq_nn : 0 ≤ adjointQBoundU Ω h u := by
    rw [adjointQBoundU_def]; exact Real.exp_nonneg _
  let Cg := Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u
  have hCg_nn : 0 ≤ Cg := mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (basisConst_nonneg Ω h 3)) hMa_nn) hMq_nn
  have hbd := norm_backwardSol_le hΩ hb hT u hγ hs 0 0 Cg le_rfl hCg_nn
    (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s) (by simp)
    (fun τ hτ ↦ by
      have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
      simp only [map_zero, neg_zero, zero_sub, norm_neg]
      rw [velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl]
      let B := velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)
      have hB : ‖B.adjoint‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u :=
        (norm_velThirdOrder_adjoint_le hΩ hb (u τ) hcl _).trans
          (mul_le_mul_of_nonneg_left (norm_stateTan_le hΩ hb hT u hγ hτ hs)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
              (norm_nonneg _)))
      calc ‖B.adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)‖
        _ ≤ ‖B.adjoint‖ * ‖adjointQ hΩ hb hT ε u γ₀ τ s‖ := B.adjoint.le_opNorm _
        _ ≤ (Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u) *
              adjointQBoundU Ω h u :=
            mul_le_mul hB (norm_adjointQ_le hΩ hb hT hε u hγ hτ hs) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
                (basisConst_nonneg Ω h 3)) (norm_nonneg _)) hMa_nn)
        _ = Cg * ‖u τ‖ := by dsimp only [Cg]; ring)
    ht
  rw [zero_add] at hbd
  rw [adjointPBoundU_def]
  simpa only [Cg, mul_assoc] using hbd

/-- Time $1/2$-Hölder bound on `adjointQ` over $[0, T] \times [0, 1]$. -/
theorem norm_adjointQ_sub_time_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t t' s : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖adjointQ hΩ hb hT ε u γ₀ t s - adjointQ hΩ hb hT ε u γ₀ t' s‖ ≤
      Real.sqrt N * basisConst Ω h 2 * adjointQBoundU Ω h u * ‖u‖ * Real.sqrt |t - t'| := by
  have hf := isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)
  have hint_all : IntegrableOn F (Icc 0 T) := by
    refine (hf.integrableOn_comp (continuousOn_adjointQ_time hΩ hb hT ε u γ₀ s)).neg.congr_fun ?_
      measurableSet_Icc
    intro τ hτ
    rw [Pi.neg_apply, sub_zero, neg_neg, velJacobian_extBasis_eq_on_closure hΩ hb (u τ)
      (statePos_mem_closure hΩ hb hT u hγ hτ hs)]
  refine norm_sub_time_of_backward_integral u (fun r ↦ adjointQ hΩ hb hT ε u γ₀ r s) F
    (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s))
    (Real.sqrt N * basisConst Ω h 2 * adjointQBoundU Ω h u)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      (by rw [adjointQBoundU_def]; exact Real.exp_nonneg _))
    hint_all (fun r hr ↦ adjointQ_eq_add_intervalIntegral hΩ hb hT ε u hγ hr hs)
    (fun τ hτ ↦ ?_) ht ht'
  let A := velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
  calc ‖A.adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)‖
    _ ≤ ‖A.adjoint‖ * ‖adjointQ hΩ hb hT ε u γ₀ τ s‖ := A.adjoint.le_opNorm _
    _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u τ‖) * adjointQBoundU Ω h u :=
        mul_le_mul
          (norm_velJacobian_adjoint_le hΩ hb (u τ) (statePos_mem_closure hΩ hb hT u hγ hτ hs))
          (norm_adjointQ_le hΩ hb hT hε u hγ hτ hs) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) (norm_nonneg _))
    _ = Real.sqrt N * basisConst Ω h 2 * adjointQBoundU Ω h u * ‖u τ‖ := by ring

/-- Time $1/2$-Hölder bound on `adjointP` over $[0, T] \times [0, 1]$. -/
theorem norm_adjointP_sub_time_le {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀)
    {t t' s : ℝ} (ht : t ∈ Icc 0 T) (ht' : t' ∈ Icc 0 T) (hs : s ∈ Icc 0 1) :
    ‖adjointP hΩ hb hT ε u γ₀ t s - adjointP hΩ hb hT ε u γ₀ t' s‖ ≤
      (Real.sqrt N * basisConst Ω h 2 * adjointPBoundU Ω h γ₀ u +
        Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u) *
        ‖u‖ * Real.sqrt |t - t'| := by
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMq_nn : 0 ≤ adjointQBoundU Ω h u := by
    rw [adjointQBoundU_def]; exact Real.exp_nonneg _
  have hMp_nn : 0 ≤ adjointPBoundU Ω h γ₀ u := by
    rw [adjointPBoundU_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 3)) hMa_nn) hMq_nn)
      (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _)) hMq_nn
  have hf := isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
    (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (adjointP hΩ hb hT ε u γ₀ τ s) +
      (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
        (stateTan hΩ hb hT u γ₀ τ s)).adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)
  have hint_all : IntegrableOn F (Icc 0 T) := by
    refine (hf.integrableOn_comp (continuousOn_adjointP_time hΩ hb hT ε u γ₀ s)).neg.congr_fun ?_
      measurableSet_Icc
    intro τ hτ
    have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
    rw [Pi.neg_apply, velJacobian_extBasis_eq_on_closure hΩ hb (u τ) hcl,
      velThirdOrder_extBasis_eq_on_closure hΩ hb (u τ) hcl]
    exact neg_neg_sub_eq_add _ _
  let Cp := Real.sqrt N * basisConst Ω h 2 * adjointPBoundU Ω h γ₀ u +
    Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u
  refine norm_sub_time_of_backward_integral u (fun r ↦ adjointP hΩ hb hT ε u γ₀ r s) F 0 Cp
    (add_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2)) hMp_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3)) hMa_nn)
        hMq_nn))
    hint_all (fun r hr ↦ by rw [zero_add]; exact adjointP_eq_intervalIntegral hΩ hb hT ε u hγ hr hs)
    (fun τ hτ ↦ ?_) ht ht'
  have hcl := statePos_mem_closure hΩ hb hT u hγ hτ hs
  let A := velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)
  let B := velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s) (stateTan hΩ hb hT u γ₀ τ s)
  have h1 : ‖A.adjoint (adjointP hΩ hb hT ε u γ₀ τ s)‖ ≤
      Real.sqrt N * basisConst Ω h 2 * adjointPBoundU Ω h γ₀ u * ‖u τ‖ := by
    calc ‖A.adjoint (adjointP hΩ hb hT ε u γ₀ τ s)‖
      _ ≤ ‖A.adjoint‖ * ‖adjointP hΩ hb hT ε u γ₀ τ s‖ := A.adjoint.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 2 * ‖u τ‖) * adjointPBoundU Ω h γ₀ u :=
          mul_le_mul (norm_velJacobian_adjoint_le hΩ hb (u τ) hcl)
            (norm_adjointP_le hΩ hb hT hε u hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
              (norm_nonneg _))
      _ = Real.sqrt N * basisConst Ω h 2 * adjointPBoundU Ω h γ₀ u * ‖u τ‖ := by ring
  have hB : ‖B.adjoint‖ ≤ Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u :=
    (norm_velThirdOrder_adjoint_le hΩ hb (u τ) hcl _).trans
      (mul_le_mul_of_nonneg_left (norm_stateTan_le hΩ hb hT u hγ hτ hs)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3)) (norm_nonneg _)))
  have h2 : ‖B.adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)‖ ≤
      Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u * ‖u τ‖ := by
    calc ‖B.adjoint (adjointQ hΩ hb hT ε u γ₀ τ s)‖
      _ ≤ ‖B.adjoint‖ * ‖adjointQ hΩ hb hT ε u γ₀ τ s‖ := B.adjoint.le_opNorm _
      _ ≤ (Real.sqrt N * basisConst Ω h 3 * ‖u τ‖ * tangentBoundU Ω h γ₀ u) *
            adjointQBoundU Ω h u :=
          mul_le_mul hB (norm_adjointQ_le hΩ hb hT hε u hγ hτ hs) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 3))
              (norm_nonneg _)) hMa_nn)
      _ = Real.sqrt N * basisConst Ω h 3 * tangentBoundU Ω h γ₀ u * adjointQBoundU Ω h u *
            ‖u τ‖ := by ring
  refine (norm_add_le (A.adjoint (adjointP hΩ hb hT ε u γ₀ τ s))
    (B.adjoint (adjointQ hΩ hb hT ε u γ₀ τ s))).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  dsimp only [Cp]; ring

/-- Spatial Lipschitz regularity of `adjointQ` and `adjointP` in $s \in [0, 1]$. -/
theorem exists_adjoint_space_lipschitz {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ∃ (Lq Lp : ℝ), 0 ≤ Lq ∧ 0 ≤ Lp ∧
      (∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
        ‖adjointQ hΩ hb hT ε u γ₀ t s₁ - adjointQ hΩ hb hT ε u γ₀ t s₂‖ ≤ Lq * |s₁ - s₂|) ∧
      (∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
        ‖adjointP hΩ hb hT ε u γ₀ t s₁ - adjointP hΩ hb hT ε u γ₀ t s₂‖ ≤ Lp * |s₁ - s₂|) := by
  obtain ⟨C₃, hC₃_nn, hC₃_le⟩ := exists_velJacobian_extBasis_lip hΩ hb
  obtain ⟨M₃, L₃, hM₃_nn, hL₃_nn, hM₃_le, hL₃_le⟩ :=
    exists_fderiv_velJacobian_extBasis_bound_lip hΩ hb
  let Ma := tangentBoundU Ω h γ₀ u
  let Map := tangentDerivBoundU Ω h γ₀ u
  let Mq := adjointQBoundU Ω h u
  let Mp := adjointPBoundU Ω h γ₀ u
  let IU := ∫ τ in (0 : ℝ)..T, ‖u τ‖
  have hIU_nn : 0 ≤ IU := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hMa_nn : 0 ≤ Ma := by
    dsimp only [Ma]; rw [tangentBoundU_def]
    exact mul_nonneg hγ.exists_deriv_lipschitz.2.2.1 (Real.exp_nonneg _)
  have hMap_nn : 0 ≤ Map := by
    have h0 := norm_stateTan_sub_space_le hΩ hb hT u hγ ⟨le_rfl, hT⟩
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    have h1 : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [h1, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hMq_nn : 0 ≤ Mq := by dsimp only [Mq]; rw [adjointQBoundU_def]; exact Real.exp_nonneg _
  have hMp_nn : 0 ≤ Mp := by
    dsimp only [Mp]; rw [adjointPBoundU_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (basisConst_nonneg Ω h 3)) hMa_nn) hMq_nn) hIU_nn) hMq_nn
  let Lq := ((2 / ε) * Map + C₃ * Ma * Mq * IU) * Mq
  have hLq_nn : 0 ≤ Lq := mul_nonneg
    (add_nonneg (mul_nonneg (div_nonneg zero_le_two hε.le) hMap_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMq_nn) hIU_nn)) hMq_nn
  have hq_lip : ∀ t ∈ Icc 0 T, ∀ s₁ ∈ Icc 0 1, ∀ s₂ ∈ Icc 0 1,
      ‖adjointQ hΩ hb hT ε u γ₀ t s₁ - adjointQ hΩ hb hT ε u γ₀ t s₂‖ ≤ Lq * |s₁ - s₂| := by
    intro t ht s₁ hs₁ s₂ hs₂
    rw [adjointQ_def, adjointQ_def]
    have hbd := norm_backwardSol_sub_backwardSol_le hΩ hb hT u hγ hs₁
      (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s₁))
      (-regNormGrad ε (stateTan hΩ hb hT u γ₀ T s₂))
      ((2 / ε) * Map * |s₁ - s₂|) (C₃ * Ma * Mq * |s₁ - s₂|)
      (mul_nonneg (mul_nonneg (div_nonneg zero_le_two hε.le) hMap_nn) (abs_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMq_nn) (abs_nonneg _))
      (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s₁)
      (isCaratheodoryLipschitzOn_adjointQ hΩ hb hT u γ₀ s₂)
      (by
        rw [neg_sub_neg, norm_sub_rev]
        exact ((norm_regNormGrad_sub_le hε _ _).trans
          (mul_le_mul_of_nonneg_left
            (norm_stateTan_sub_space_le hΩ hb hT u hγ ⟨hT, le_rfl⟩ hs₁ hs₂)
            (div_nonneg zero_le_two hε.le))).trans (le_of_eq (by ring)))
      (fun τ hτ ↦ by
        rw [← adjointQ_def]
        let A₁ := velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₁)
        let A₂ := velJacobian (extBasis hΩ hb) (u τ) (statePos hΩ hb hT u γ₀ τ s₂)
        let q₂ := adjointQ hΩ hb hT ε u γ₀ τ s₂
        change ‖(-A₁.adjoint q₂ - 0) - (-A₂.adjoint q₂ - 0)‖ ≤ _
        rw [neg_sub_neg_sub_eq, sub_self, add_zero, norm_neg, ← sub_apply, ← map_sub]
        have hA : ‖A₁ - A₂‖ ≤ C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) :=
          (hC₃_le (u τ) _ _).trans (mul_le_mul_of_nonneg_left
            (norm_statePos_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂)
            (mul_nonneg hC₃_nn (norm_nonneg _)))
        calc ‖(A₁ - A₂).adjoint q₂‖
          _ ≤ ‖(A₁ - A₂).adjoint‖ * ‖q₂‖ := (A₁ - A₂).adjoint.le_opNorm q₂
          _ = ‖A₁ - A₂‖ * ‖q₂‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ (C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|)) * Mq :=
              mul_le_mul hA (norm_adjointQ_le hΩ hb hT hε u hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                  (mul_nonneg hMa_nn (abs_nonneg _)))
          _ = C₃ * Ma * Mq * |s₁ - s₂| * ‖u τ‖ := by ring)
      ht
    exact hbd.trans (le_of_eq (by dsimp only [Lq, Mq, IU]; ring))
  let Kp := C₃ * Ma * Mp + M₃ * Ma * Lq + M₃ * Map * Mq + L₃ * Ma ^ 2 * Mq
  have hKp_nn : 0 ≤ Kp := add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hC₃_nn hMa_nn) hMp_nn)
    (mul_nonneg (mul_nonneg hM₃_nn hMa_nn) hLq_nn))
    (mul_nonneg (mul_nonneg hM₃_nn hMap_nn) hMq_nn))
    (mul_nonneg (mul_nonneg hL₃_nn (sq_nonneg Ma)) hMq_nn)
  let Lp := Kp * IU * Mq
  have hLp_nn : 0 ≤ Lp := mul_nonneg (mul_nonneg hKp_nn hIU_nn) hMq_nn
  refine ⟨Lq, Lp, hLq_nn, hLp_nn, hq_lip, fun t ht s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  rw [adjointP_def, adjointP_def]
  have hbd := norm_backwardSol_sub_backwardSol_le hΩ hb hT u hγ hs₁ 0 0 0 (Kp * |s₁ - s₂|)
    le_rfl (mul_nonneg hKp_nn (abs_nonneg _))
    (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s₁)
    (isCaratheodoryLipschitzOn_adjointP hΩ hb hT ε u γ₀ s₂)
    (by simp)
    (fun τ hτ ↦ by
      rw [← adjointP_def]
      let X₁ := statePos hΩ hb hT u γ₀ τ s₁
      let X₂ := statePos hΩ hb hT u γ₀ τ s₂
      let a₁ := stateTan hΩ hb hT u γ₀ τ s₁
      let a₂ := stateTan hΩ hb hT u γ₀ τ s₂
      let q₁ := adjointQ hΩ hb hT ε u γ₀ τ s₁
      let q₂ := adjointQ hΩ hb hT ε u γ₀ τ s₂
      let p₂ := adjointP hΩ hb hT ε u γ₀ τ s₂
      let A₁ := velJacobian (extBasis hΩ hb) (u τ) X₁
      let A₂ := velJacobian (extBasis hΩ hb) (u τ) X₂
      let B₁ := velThirdOrder (extBasis hΩ hb) (u τ) X₁ a₁
      let B₂ := velThirdOrder (extBasis hΩ hb) (u τ) X₂ a₂
      change ‖(-A₁.adjoint p₂ - B₁.adjoint q₁) - (-A₂.adjoint p₂ - B₂.adjoint q₂)‖ ≤ _
      rw [neg_sub_neg_sub_eq, norm_neg, ← sub_apply, ← map_sub,
        clm_apply_sub_split B₁.adjoint B₂.adjoint q₁ q₂, ← map_sub]
      have hX_lip : ‖X₁ - X₂‖ ≤ Ma * |s₁ - s₂| :=
        norm_statePos_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂
      have ha_lip : ‖a₁ - a₂‖ ≤ Map * |s₁ - s₂| :=
        norm_stateTan_sub_space_le hΩ hb hT u hγ hτ hs₁ hs₂
      have ht1 : ‖(A₁ - A₂).adjoint p₂‖ ≤ C₃ * Ma * Mp * |s₁ - s₂| * ‖u τ‖ := by
        have hA : ‖A₁ - A₂‖ ≤ C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) :=
          (hC₃_le (u τ) X₁ X₂).trans
            (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hC₃_nn (norm_nonneg _)))
        calc ‖(A₁ - A₂).adjoint p₂‖
          _ ≤ ‖(A₁ - A₂).adjoint‖ * ‖p₂‖ := (A₁ - A₂).adjoint.le_opNorm p₂
          _ = ‖A₁ - A₂‖ * ‖p₂‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ (C₃ * ‖u τ‖ * (Ma * |s₁ - s₂|)) * Mp :=
              mul_le_mul hA (norm_adjointP_le hΩ hb hT hε u hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hC₃_nn (norm_nonneg _))
                  (mul_nonneg hMa_nn (abs_nonneg _)))
          _ = C₃ * Ma * Mp * |s₁ - s₂| * ‖u τ‖ := by ring
      have hB₁_norm : ‖B₁‖ ≤ M₃ * ‖u τ‖ * Ma := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) hMa_nn) fun w ↦ ?_
        dsimp only [B₁]; rw [velThirdOrder_apply]
        calc ‖fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁ w a₁‖
          _ ≤ (‖fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁‖ * ‖w‖) * ‖a₁‖ :=
              ((fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁ w).le_opNorm a₁).trans
                (mul_le_mul_of_nonneg_right
                  ((fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁).le_opNorm w)
                  (norm_nonneg a₁))
          _ ≤ (M₃ * ‖u τ‖ * ‖w‖) * Ma :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hM₃_le (u τ) X₁) (norm_nonneg w))
                (norm_stateTan_le hΩ hb hT u hγ hτ hs₁) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) (norm_nonneg w))
          _ = (M₃ * ‖u τ‖ * Ma) * ‖w‖ := by ring
      have ht2 : ‖B₁.adjoint (q₁ - q₂)‖ ≤ M₃ * Ma * Lq * |s₁ - s₂| * ‖u τ‖ := by
        calc ‖B₁.adjoint (q₁ - q₂)‖
          _ ≤ ‖B₁.adjoint‖ * ‖q₁ - q₂‖ := B₁.adjoint.le_opNorm _
          _ = ‖B₁‖ * ‖q₁ - q₂‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ (M₃ * ‖u τ‖ * Ma) * (Lq * |s₁ - s₂|) :=
              mul_le_mul hB₁_norm (hq_lip τ hτ s₁ hs₁ s₂ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) hMa_nn)
          _ = M₃ * Ma * Lq * |s₁ - s₂| * ‖u τ‖ := by ring
      have hB_diff : ‖B₁ - B₂‖ ≤ (M₃ * Map + L₃ * Ma ^ 2) * |s₁ - s₂| * ‖u τ‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hM₃_nn hMap_nn)
            (mul_nonneg hL₃_nn (sq_nonneg Ma))) (abs_nonneg _)) (norm_nonneg _)) fun w ↦ ?_
        dsimp only [B₁, B₂]
        rw [sub_apply, velThirdOrder_apply, velThirdOrder_apply]
        let D₁ := fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₁
        let D₂ := fderiv ℝ (velJacobian (extBasis hΩ hb) (u τ)) X₂
        change ‖(D₁ w) a₁ - (D₂ w) a₂‖ ≤ _
        rw [clm_apply_sub_split (D₁ w) (D₂ w) a₁ a₂, ← sub_apply]
        have hp1 : ‖D₁ w (a₁ - a₂)‖ ≤ M₃ * Map * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by
          calc ‖D₁ w (a₁ - a₂)‖
            _ ≤ (‖D₁‖ * ‖w‖) * ‖a₁ - a₂‖ :=
                ((D₁ w).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (D₁.le_opNorm w) (norm_nonneg _))
            _ ≤ (M₃ * ‖u τ‖ * ‖w‖) * (Map * |s₁ - s₂|) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hM₃_le (u τ) X₁) (norm_nonneg w))
                  ha_lip (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hM₃_nn (norm_nonneg _)) (norm_nonneg w))
            _ = M₃ * Map * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by ring
        have hp2 : ‖(D₁ - D₂) w a₂‖ ≤ L₃ * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by
          have hD_lip : ‖D₁ - D₂‖ ≤ L₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) :=
            (hL₃_le (u τ) X₁ X₂).trans
              (mul_le_mul_of_nonneg_left hX_lip (mul_nonneg hL₃_nn (norm_nonneg _)))
          calc ‖(D₁ - D₂) w a₂‖
            _ ≤ (‖D₁ - D₂‖ * ‖w‖) * ‖a₂‖ :=
                (((D₁ - D₂) w).le_opNorm a₂).trans
                  (mul_le_mul_of_nonneg_right ((D₁ - D₂).le_opNorm w) (norm_nonneg a₂))
            _ ≤ (L₃ * ‖u τ‖ * (Ma * |s₁ - s₂|) * ‖w‖) * Ma :=
                mul_le_mul (mul_le_mul_of_nonneg_right hD_lip (norm_nonneg w))
                  (norm_stateTan_le hΩ hb hT u hγ hτ hs₂) (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (mul_nonneg hL₃_nn (norm_nonneg _))
                    (mul_nonneg hMa_nn (abs_nonneg _))) (norm_nonneg w))
            _ = L₃ * Ma ^ 2 * |s₁ - s₂| * ‖u τ‖ * ‖w‖ := by ring
        refine (norm_add_le _ _).trans ((add_le_add hp1 hp2).trans (le_of_eq ?_))
        ring
      have ht3 : ‖(B₁ - B₂).adjoint q₂‖ ≤
          (M₃ * Map * Mq + L₃ * Ma ^ 2 * Mq) * |s₁ - s₂| * ‖u τ‖ := by
        calc ‖(B₁ - B₂).adjoint q₂‖
          _ ≤ ‖(B₁ - B₂).adjoint‖ * ‖q₂‖ := (B₁ - B₂).adjoint.le_opNorm q₂
          _ = ‖B₁ - B₂‖ * ‖q₂‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ ((M₃ * Map + L₃ * Ma ^ 2) * |s₁ - s₂| * ‖u τ‖) * Mq :=
              mul_le_mul hB_diff (norm_adjointQ_le hΩ hb hT hε u hγ hτ hs₂) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hM₃_nn hMap_nn)
                  (mul_nonneg hL₃_nn (sq_nonneg Ma))) (abs_nonneg _)) (norm_nonneg _))
          _ = (M₃ * Map * Mq + L₃ * Ma ^ 2 * Mq) * |s₁ - s₂| * ‖u τ‖ := by ring
      refine (norm_add_le _ _).trans ((add_le_add ht1
        ((norm_add_le _ _).trans (add_le_add ht2 ht3))).trans (le_of_eq ?_))
      dsimp only [Kp]; ring)
    ht
  rw [zero_add] at hbd
  exact hbd.trans (le_of_eq (by dsimp only [Lp, Mq, IU]; ring))

private lemma continuousOn_of_holder_time_lip_space {T : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {At As : ℝ} (hAt : 0 ≤ At) (hAs : 0 ≤ As)
    (htime : ∀ {t t' s}, t ∈ Icc 0 T → t' ∈ Icc 0 T → s ∈ Icc 0 1 →
      ‖f t s - f t' s‖ ≤ At * Real.sqrt |t - t'|)
    (hspace : ∀ {t s₁ s₂}, t ∈ Icc 0 T → s₁ ∈ Icc 0 1 → s₂ ∈ Icc 0 1 →
      ‖f t s₁ - f t s₂‖ ≤ As * |s₁ - s₂|) :
    ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, s⟩ ⟨ht, hs⟩ δ hδ
  let Ct := At + 1
  let Cs := As + 1
  have hCt_pos : 0 < Ct := by dsimp only [Ct]; linarith
  have hCs_pos : 0 < Cs := by dsimp only [Cs]; linarith
  let η := min ((δ / (2 * Ct)) ^ 2) (δ / (2 * Cs))
  refine ⟨η, lt_min (sq_pos_of_pos (div_pos hδ (by positivity))) (div_pos hδ (by positivity)), ?_⟩
  rintro ⟨t', s'⟩ ⟨ht', hs'⟩ hdist
  have hdt : |t' - t| < η := by
    simpa [Real.dist_eq] using (le_max_left (dist t' t) (dist s' s)).trans_lt hdist
  have hds : |s' - s| < η := by
    simpa [Real.dist_eq] using (le_max_right (dist t' t) (dist s' s)).trans_lt hdist
  have hsq : Real.sqrt |t' - t| < δ / (2 * Ct) :=
    (Real.sqrt_lt' (div_pos hδ (by positivity))).mpr (hdt.trans_le (min_le_left _ _))
  have ht_lt : ‖f t' s' - f t s'‖ < δ / 2 :=
    ((htime ht' ht hs').trans (mul_le_mul_of_nonneg_right (by dsimp only [Ct]; linarith)
      (Real.sqrt_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hsq hCt_pos).trans_eq (by field_simp [hCt_pos.ne']))
  have hs_lt : ‖f t s' - f t s‖ < δ / 2 :=
    ((hspace ht hs' hs).trans (mul_le_mul_of_nonneg_right (by dsimp only [Cs]; linarith)
      (abs_nonneg _))).trans_lt ((mul_lt_mul_of_pos_left (hds.trans_le (min_le_right _ _))
      hCs_pos).trans_eq (by field_simp [hCs_pos.ne']))
  rw [dist_eq_norm, ← sub_add_sub_cancel (f t' s') (f t s') (f t s)]
  exact (norm_add_le _ _).trans_lt ((add_lt_add ht_lt hs_lt).trans_eq (add_halves δ))

/-- Joint continuity of $(t, s) \mapsto q(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_adjointQ {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun z : ℝ × ℝ ↦ adjointQ hΩ hb hT ε u γ₀ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  obtain ⟨Lq, _, hLq_nn, _, hq_lip, _⟩ := exists_adjoint_space_lipschitz hΩ hb hT hε u hγ
  exact continuousOn_of_holder_time_lip_space
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (basisConst_nonneg Ω h 2))
      (by rw [adjointQBoundU_def]; exact Real.exp_nonneg _)) (norm_nonneg u)) hLq_nn
    (fun ht ht' hs ↦ norm_adjointQ_sub_time_le hΩ hb hT hε u hγ ht ht' hs)
    (fun ht hs₁ hs₂ ↦ hq_lip _ ht _ hs₁ _ hs₂)

/-- Joint continuity of $(t, s) \mapsto p(t, s)$ on $[0, T] \times [0, 1]$. -/
theorem continuousOn_adjointP {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn (fun z : ℝ × ℝ ↦ adjointP hΩ hb hT ε u γ₀ z.1 z.2) (Icc 0 T ×ˢ Icc 0 1) := by
  obtain ⟨_, Lp, _, hLp_nn, _, hp_lip⟩ := exists_adjoint_space_lipschitz hΩ hb hT hε u hγ
  have hMa_nn : 0 ≤ tangentBoundU Ω h γ₀ u := by
    rw [tangentBoundU_def]; positivity [hγ.exists_deriv_lipschitz.2.2.1]
  have hMq_nn : 0 ≤ adjointQBoundU Ω h u := by rw [adjointQBoundU_def]; positivity
  have hMp_nn : 0 ≤ adjointPBoundU Ω h γ₀ u := by
    rw [adjointPBoundU_def]
    have hB3 := basisConst_nonneg Ω h 3
    have hint : 0 ≤ ∫ τ in (0 : ℝ)..T, ‖u τ‖ :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
    positivity
  have hB2 := basisConst_nonneg Ω h 2
  have hB3 := basisConst_nonneg Ω h 3
  exact continuousOn_of_holder_time_lip_space (by positivity) hLp_nn
    (fun ht ht' hs ↦ norm_adjointP_sub_time_le hΩ hb hT hε u hγ ht ht' hs)
    (fun ht hs₁ hs₂ ↦ hp_lip _ ht _ hs₁ _ hs₂)

/-- Joint continuity $(p, q) \in C([0, T] \times [0, 1]; \mathbb{R}^2 \times \mathbb{R}^2)$ of the
coupled adjoint trajectory. -/
theorem continuousOn_adjointPair {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦ (adjointP hΩ hb hT ε u γ₀ z.1 z.2, adjointQ hΩ hb hT ε u γ₀ z.1 z.2))
      (Icc 0 T ×ˢ Icc 0 1) :=
  (continuousOn_adjointP hΩ hb hT hε u hγ).prodMk (continuousOn_adjointQ hΩ hb hT hε u hγ)

/-- **Adjoint system well-posedness** (Lemma `lem:adjoint_wp`): for every control
$u \in L^2(0, T; \mathbb{R}^N)$ and regularization parameter $\varepsilon > 0$, the backward linear
system (`eq:adjoint_p`)--(`eq:adjoint_tc`) admits a unique solution
$(p, q) = (\mathrm{adjointP}, \mathrm{adjointQ}) \in C([0, T] \times [0, 1];
\mathbb{R}^2 \times \mathbb{R}^2)$, which is absolutely continuous in $t \in [0, T]$ for every
$s \in [0, 1]$ and satisfies both the backward integral equations and the almost-everywhere
differential equations. -/
theorem adjoint_wellPosed {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ} {γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    {ε : ℝ} (hε : 0 < ε) (u : ControlSpace N T) (hγ : IsW2InfCurve Ω γ₀) :
    ContinuousOn
      (fun z : ℝ × ℝ ↦ (adjointP hΩ hb hT ε u γ₀ z.1 z.2, adjointQ hΩ hb hT ε u γ₀ z.1 z.2))
      (Icc 0 T ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc 0 1,
      AbsolutelyContinuousOnInterval (fun t ↦ adjointP hΩ hb hT ε u γ₀ t s) 0 T ∧
      AbsolutelyContinuousOnInterval (fun t ↦ adjointQ hΩ hb hT ε u γ₀ t s) 0 T ∧
      adjointP hΩ hb hT ε u γ₀ T s = 0 ∧
      adjointQ hΩ hb hT ε u γ₀ T s = -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun τ ↦ adjointP hΩ hb hT ε u γ₀ τ s)
          (-(velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint
            (adjointP hΩ hb hT ε u γ₀ t s) -
          (velThirdOrder h (u t) (statePos hΩ hb hT u γ₀ t s)
            (stateTan hΩ hb hT u γ₀ t s)).adjoint (adjointQ hΩ hb hT ε u γ₀ t s)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun τ ↦ adjointQ hΩ hb hT ε u γ₀ τ s)
          (-(velJacobian h (u t) (statePos hΩ hb hT u γ₀ t s)).adjoint
            (adjointQ hΩ hb hT ε u γ₀ t s)) t)) ∧
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
      adjointP hΩ hb hT ε u γ₀ t s =
        ∫ τ in t..T,
          ((velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
            (adjointP hΩ hb hT ε u γ₀ τ s) +
          (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
            (stateTan hΩ hb hT u γ₀ τ s)).adjoint (adjointQ hΩ hb hT ε u γ₀ τ s))) ∧
    (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
      adjointQ hΩ hb hT ε u γ₀ t s =
        -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) + ∫ τ in t..T,
          (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint
            (adjointQ hΩ hb hT ε u γ₀ τ s)) ∧
    (∀ (p' q' : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ p' t s) (Icc 0 T)) →
      (∀ s ∈ Icc 0 1, ContinuousOn (fun t ↦ q' t s) (Icc 0 T)) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        p' t s = ∫ τ in t..T,
          ((velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (p' τ s) +
          (velThirdOrder h (u τ) (statePos hΩ hb hT u γ₀ τ s)
            (stateTan hΩ hb hT u γ₀ τ s)).adjoint (q' τ s))) →
      (∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        q' t s = -regNormGrad ε (stateTan hΩ hb hT u γ₀ T s) + ∫ τ in t..T,
          (velJacobian h (u τ) (statePos hΩ hb hT u γ₀ τ s)).adjoint (q' τ s)) →
      ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 1,
        p' t s = adjointP hΩ hb hT ε u γ₀ t s ∧ q' t s = adjointQ hΩ hb hT ε u γ₀ t s) := by
  refine ⟨continuousOn_adjointPair hΩ hb hT hε u hγ,
    fun s hs ↦ ⟨absolutelyContinuousOnInterval_adjointP hΩ hb hT ε u γ₀ s,
      absolutelyContinuousOnInterval_adjointQ hΩ hb hT ε u γ₀ s,
      adjointP_terminal hΩ hb hT ε u γ₀ s, adjointQ_terminal hΩ hb hT ε u γ₀ s,
      ae_hasDerivAt_adjointP hΩ hb hT ε u hγ hs, ae_hasDerivAt_adjointQ hΩ hb hT ε u hγ hs⟩,
    fun t ht s hs ↦ adjointP_eq_intervalIntegral hΩ hb hT ε u hγ ht hs,
    fun t ht s hs ↦ adjointQ_eq_add_intervalIntegral hΩ hb hT ε u hγ ht hs,
    fun p' q' hpc hqc hps hqs t ht s hs ↦ ?_⟩
  have huq := adjoint_unique hΩ hb hT ε u hγ hs (hpc s hs) (hqc s hs)
    (fun r hr ↦ hps r hr s hs) (fun r hr ↦ hqs r hr s hs)
  exact ⟨huq.1 ht, huq.2 ht⟩

end AdjointRegularityAndWellPosedness

end Papers.arxiv_2605_04688
