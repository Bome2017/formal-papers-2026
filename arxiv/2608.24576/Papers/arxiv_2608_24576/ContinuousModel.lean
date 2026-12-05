module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxi Miao, Changjian Xie, "Efficient
   Hermitian and skew-Hermitian splitting methods for linear systems in micromagnetic
   simulations", arXiv:2608.24576 (v1), https://arxiv.org/abs/2608.24576v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2608_24576.Defs
public import Papers.arxiv_2608_24576.FiniteDifference
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous LLG Conservation, Domain Witnesses, and Spatial Bridges

Formalizes the continuous Landau–Lifshitz–Gilbert (LLG) trajectory norm conservation, non-vacuity
and 1D/3D homogeneous Neumann domain witnesses, and spatial finite-difference consistency bridges
to Mathlib's canonical `InnerProductSpace.laplacian` (`Δ`) from Section 2.1 of
`arXiv:2608.24576v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Results
- `norm_sq_eq_of_forall_hasDerivAt_llgDoubleCross` and
  `norm_eq_of_forall_hasDerivAt_llgDoubleCross`: pointwise conservation of `‖m(t, x)‖²` and
  unit length `‖m(t, x)‖ = 1` along global trajectories of `\label{c1-large}` / `\label{eq-5}`.
- `llg_formulation_equivalence_nonvacuous`, `llg_domain_nonvacuous`, and
  `llg_domain_3D_nonvacuous`: non-vacuity witnesses on `ℝ` and on the 1D/3D unit cubes
  `Ω = (0, 1)^d` with explicit boundary outward unit normal `ν` and homogeneous Neumann boundary
  condition `\label{boundary-large}`.
- `laplacian_eq_sum_iteratedDeriv_two` and `fourthOrderSpatialLaplacianCont_sub_laplacian_isBigO`:
  identification of `Δ m x` with the sum of directional second derivatives and fourth-order
  `O(h^4)` spatial consistency of `fourthOrderSpatialLaplacianCont`.
- `neumannGhostExtend_cellCentered_left_isBigO` and
  `neumannGhostExtend_cellCentered_right_isBigO`: third-order `O(h^3)` cell-centered ghost-cell
  extrapolation accuracy at both boundaries under homogeneous Neumann conditions.
-/

public section
namespace Papers.arxiv_2608_24576
open Laplacian
open scoped Matrix Topology

/-! ### Pointwise Norm Conservation Along LLG Trajectories -/

/-- **Pointwise conservation of squared magnetization norm** `‖m(t, x)‖² = ‖m(0, x)‖²` along any
global trajectory of the double-cross-product LLG equation (`\label{c1-large}`,
`arXiv:2608.24576v1`, Section 2.1). -/
theorem norm_sq_eq_of_forall_hasDerivAt_llgDoubleCross {d : ℕ} {α ε : ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    {lapM f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ s : ℝ, HasDerivAt (fun τ ↦ m τ x) (llgDoubleCrossVec α ε (m s x) (lapM s) (f s)) s) :
    ∀ t : ℝ, ‖m t x‖ ^ 2 = ‖m 0 x‖ ^ 2 := by
  have hderiv : ∀ s : ℝ, deriv (fun τ ↦ ‖m τ x‖ ^ 2) s = 0 :=
    fun s ↦ (hasDerivAt_norm_sq_along_llgDoubleCross (hm s)).deriv
  have hdiff : Differentiable ℝ (fun τ ↦ ‖m τ x‖ ^ 2) :=
    fun s ↦ (hasDerivAt_norm_sq_along_llgDoubleCross (hm s)).differentiableAt
  exact fun t ↦ is_const_of_deriv_eq_zero hdiff hderiv t 0
/-- **Pointwise unit-sphere conservation** `‖m(t, x)‖ = 1` along any global trajectory of the
double-cross-product LLG equation starting on the unit sphere (`\label{c1-large}`,
`arXiv:2608.24576v1`, Section 2.1). -/
theorem norm_eq_of_forall_hasDerivAt_llgDoubleCross {d : ℕ} {α ε : ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    {lapM f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hm : ∀ s : ℝ, HasDerivAt (fun τ ↦ m τ x) (llgDoubleCrossVec α ε (m s x) (lapM s) (f s)) s)
    (h0 : ‖m 0 x‖ = 1) : ∀ t : ℝ, ‖m t x‖ = 1 := fun t ↦ by
  have hsq : ‖m t x‖ ^ 2 = 1 := by
    rw [norm_sq_eq_of_forall_hasDerivAt_llgDoubleCross hm t, h0, one_pow]
  nlinarith [norm_nonneg (m t x)]
/-- **Pointwise unit-sphere conservation for the PDE right-hand side** `llgDoubleCrossRHS`
(`\label{eq-5}`, `arXiv:2608.24576v1`, Section 2.1). -/
theorem norm_eq_of_forall_hasDerivAt_llgDoubleCrossRHS {d : ℕ} {α ε : ℝ}
    {f m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hm : ∀ s : ℝ, HasDerivAt (fun τ ↦ m τ x) (llgDoubleCrossRHS α ε (f s) (m s) x) s)
    (h0 : ‖m 0 x‖ = 1) : ∀ t : ℝ, ‖m t x‖ = 1 :=
  norm_eq_of_forall_hasDerivAt_llgDoubleCross
    (fun s ↦ by simpa only [llgDoubleCrossRHS_apply] using hm s) h0

/-! ### Non-Vacuity Witnesses for Unit-Sphere LLG Equivalence & 1D/3D Neumann Domains -/

private lemma norm_toLp_cos_sin (θ : ℝ) :
    ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq :
      ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3))]
private lemma contDiff_toLp_cos_sin {d : ℕ} {θ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : ContDiff ℝ 2 θ) : ContDiff ℝ 2 (fun x ↦
      (WithLp.toLp 2 ![Real.cos (θ x), Real.sin (θ x), 0] : EuclideanSpace ℝ (Fin 3))) := by
  rw [contDiff_euclidean]
  intro i; fin_cases i
  · exact Real.contDiff_cos.comp hθ
  · exact Real.contDiff_sin.comp hθ
  · exact contDiff_const
private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
/-- Non-vacuity witness: there exists a smooth non-constant unit-sphere magnetization field on
`ℝ` satisfying all hypotheses of `llg_formulation_equivalence_of_contDiff` (`arXiv:2608.24576v1`,
Section 2.1). -/
theorem llg_formulation_equivalence_nonvacuous :
    ∃ m : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 m ∧ (∀ x, ‖m x‖ = 1) ∧ m (WithLp.toLp 2 ![0]) ≠ m (WithLp.toLp 2 ![1]) ∧
        ∀ (α ε : ℝ) (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
          (x : EuclideanSpace ℝ (Fin 1)),
          llgDoubleCrossRHS α ε f m x = llgExpandedRHS α ε f m x := by
  let m : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![Real.cos (x 0), Real.sin (x 0), 0]
  have hC2 := contDiff_toLp_cos_sin (d := 1) (contDiff_euclidean.mp contDiff_id 0)
  have hunit : ∀ x, ‖m x‖ = 1 := fun x ↦ norm_toLp_cos_sin (x 0)
  refine ⟨m, hC2, hunit, fun h ↦ ?_,
    fun α ε f x ↦ llg_formulation_equivalence_of_contDiff α ε f (m := m) hC2 hunit x⟩
  have h1 := congr_fun (congrArg WithLp.ofLp h) 1
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero] at h1
  linarith [sin_one_pos]

private def unitOpenCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ r, x r ∈ Set.Ioo 0 1}
private lemma isOpen_unitOpenCube (d : ℕ) : IsOpen (unitOpenCube d) := by
  have h : unitOpenCube d =
      ⋂ r : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) ⁻¹' Set.Ioo 0 1 := by
    ext x; simp only [unitOpenCube, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [h]
  exact isOpen_iInter_of_finite fun r ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ r)
private lemma isBounded_unitOpenCube (d : ℕ) : Bornology.IsBounded (unitOpenCube d) :=
  isBounded_iff_forall_norm_le.mpr ⟨(d : ℝ) + 1, fun x hx ↦ by
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := (EuclideanSpace.real_norm_sq_eq x).trans_le <|
      (Finset.sum_le_sum fun r _ ↦ by
        calc (x r) ^ 2 = x r * x r := sq (x r)
          _ ≤ 1 * 1 := mul_le_mul (hx r).2.le (hx r).2.le (hx r).1.le zero_le_one
          _ = 1 := one_mul 1).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one])
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith [norm_nonneg x]⟩
private lemma closure_unitOpenCube_subset (d : ℕ) :
    closure (unitOpenCube d) ⊆ {y : EuclideanSpace ℝ (Fin d) | ∀ r, y r ∈ Set.Icc 0 1} := by
  refine closure_minimal (fun _ hy r ↦ Set.Ioo_subset_Icc_self (hy r)) ?_
  have h : {y : EuclideanSpace ℝ (Fin d) | ∀ r, y r ∈ Set.Icc 0 1} =
      ⋂ r : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦ y r) ⁻¹' Set.Icc 0 1 := by
    ext y; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun r ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ r)
private lemma mem_frontier_unitOpenCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenCube d)) :
    (∀ r, 0 ≤ x r ∧ x r ≤ 1) ∧ ∃ r₀, x r₀ = 0 ∨ x r₀ = 1 := by
  have hx_cl := closure_unitOpenCube_subset d hx.1
  have hx_not : ¬ ∀ r, x r ∈ Set.Ioo (0 : ℝ) 1 :=
    fun h ↦ hx.2 (by rw [(isOpen_unitOpenCube d).interior_eq]; exact h)
  push Not at hx_not; obtain ⟨r₀, hr₀⟩ := hx_not; refine ⟨hx_cl, r₀, ?_⟩
  rcases hx_cl r₀ with ⟨h0, h1⟩; by_contra! hne
  exact hr₀ ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
private noncomputable def unitCubeOutwardRaw {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ if x r ≤ 0 then (-1 : ℝ) else if 1 ≤ x r then 1 else 0
private noncomputable def unitCubeOutwardNormal (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (‖unitCubeOutwardRaw x‖)⁻¹ • unitCubeOutwardRaw x
private lemma unitCubeOutwardNormal_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    unitCubeOutwardNormal d x r = (‖unitCubeOutwardRaw x‖)⁻¹ *
      (if x r ≤ 0 then (-1 : ℝ) else if 1 ≤ x r then 1 else 0) :=
  rfl
private lemma one_le_norm_unitCubeOutwardRaw {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenCube d)) : 1 ≤ ‖unitCubeOutwardRaw x‖ := by
  obtain ⟨_, r₀, hr₀⟩ := mem_frontier_unitOpenCube hx
  have hsq1 : (unitCubeOutwardRaw x r₀) ^ 2 = 1 := by
    rcases hr₀ with h | h <;> simp only [unitCubeOutwardRaw, WithLp.ofLp_toLp, h] <;> norm_num
  have hle : 1 ≤ ‖unitCubeOutwardRaw x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← hsq1]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
  nlinarith [norm_nonneg (unitCubeOutwardRaw x)]
private lemma sub_smul_unitCubeOutwardNormal_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenCube d)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    x - t • unitCubeOutwardNormal d x ∈ unitOpenCube d := by
  obtain ⟨hx_cl, _⟩ := mem_frontier_unitOpenCube hx
  have hN1 := one_le_norm_unitCubeOutwardRaw hx
  set N := ‖unitCubeOutwardRaw x‖
  have htN_pos : 0 < t * N⁻¹ := mul_pos ht.1 (inv_pos.mpr (by linarith))
  have htN_lt : t * N⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right ht.1.le (inv_le_one_of_one_le₀ hN1)) ht.2
  intro r
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitCubeOutwardNormal_apply]
  rcases hx_cl r with ⟨h0, h1⟩; split_ifs with hr0 hr1
  · rw [le_antisymm hr0 h0]; exact ⟨by linarith, by linarith⟩
  · rw [le_antisymm h1 hr1]; exact ⟨by linarith, by linarith⟩
  · simp only [mul_zero, sub_zero]; exact ⟨not_le.mp hr0, not_le.mp hr1⟩
private lemma add_smul_unitCubeOutwardNormal_notMem_closure {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (unitOpenCube d)) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    x + t • unitCubeOutwardNormal d x ∉ closure (unitOpenCube d) := by
  obtain ⟨_, r₀, hr₀⟩ := mem_frontier_unitOpenCube hx
  have hN1 := one_le_norm_unitCubeOutwardRaw hx
  have htN_pos : 0 < t * ‖unitCubeOutwardRaw x‖⁻¹ := mul_pos ht.1 (inv_pos.mpr (by linarith))
  intro hcl
  have hcl_r₀ := closure_unitOpenCube_subset d hcl r₀
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitCubeOutwardNormal_apply] at hcl_r₀
  rcases hr₀ with h0 | h1
  · rw [h0, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hcl_r₀; linarith [hcl_r₀.1]
  · rw [h1, ite_eq_right_iff.mpr (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h] at hcl_r₀
    linarith [hcl_r₀.2]
private lemma isBoundaryOutwardNormal_unitCubeOutwardNormal (d : ℕ) :
    TauCeti.PDE.IsBoundaryOutwardNormal (unitOpenCube d) (unitCubeOutwardNormal d) := by
  rw [TauCeti.PDE.isBoundaryOutwardNormal_iff]
  refine ⟨fun x hx ↦ ?_, fun _ hx ↦ ⟨1, zero_lt_one, fun _ ht ↦
    ⟨sub_smul_unitCubeOutwardNormal_mem hx ht,
      add_smul_unitCubeOutwardNormal_notMem_closure hx ht⟩⟩⟩
  have hN := lt_of_lt_of_le zero_lt_one (one_le_norm_unitCubeOutwardRaw hx)
  rw [unitCubeOutwardNormal, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le),
    inv_mul_cancel₀ hN.ne']
private lemma hasDerivAt_cos_pi_coord_eq_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : Fin d}
    (hr : x r = 0 ∨ x r = 1) : HasDerivAt (fun s : ℝ ↦
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) r)) 0 0 := by
  have hsin : Real.sin (Real.pi * (x.ofLp r : ℝ)) = 0 := by
    rcases hr with h | h <;> rw [h] <;> simp only [mul_zero, mul_one, Real.sin_zero, Real.sin_pi]
  have hlin : HasDerivAt (fun s : ℝ ↦ Real.pi * ((x.ofLp r : ℝ) + s)) Real.pi (0 : ℝ) := by
    simpa only [id_eq, add_zero, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_add (x.ofLp r : ℝ)).const_mul Real.pi
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.pi * ((x.ofLp r : ℝ) + s))) 0 (0 : ℝ) := by
    simpa only [Function.comp_def, add_zero, hsin, neg_zero, zero_mul] using
      (Real.hasDerivAt_cos (Real.pi * ((x.ofLp r : ℝ) + (0 : ℝ)))).comp (0 : ℝ) hlin
  exact hcos.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)
private lemma deriv_cos_pi_prod3_eq_zero {x : EuclideanSpace ℝ (Fin 3)} {r : Fin 3}
    (hr : x r = 0 ∨ x r = 1) :
    deriv (fun s : ℝ ↦
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 0) *
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 1) *
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 2)) 0 = 0 := by
  have hfac : ∀ j : Fin 3, HasDerivAt (fun s : ℝ ↦
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) j)) 0 (0 : ℝ) := fun j ↦ by
    by_cases hj : j = r
    · subst hj; exact hasDerivAt_cos_pi_coord_eq_zero hr
    · have hconst : (fun s : ℝ ↦
          Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) j)) =
          fun _ ↦ Real.cos (Real.pi * x j) := by ext s; simp [hj]
      rw [hconst]; exact hasDerivAt_const (0 : ℝ) _
  have hprod : HasDerivAt (fun s : ℝ ↦
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 0) *
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 1) *
      Real.cos (Real.pi * (x + s • EuclideanSpace.single r (1 : ℝ)) 2)) _ (0 : ℝ) :=
    ((hfac 0).mul (hfac 1)).mul (hfac 2)
  rw [hprod.deriv]; ring
private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ r : Fin d, v.ofLp r • EuclideanSpace.single r (1 : ℝ) := by
  ext j; simp [Pi.single_apply]
private lemma fderiv_cos_sin_eq_zero_of_coord_deriv_zero {d : ℕ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ : Differentiable ℝ θ) {x v : EuclideanSpace ℝ (Fin d)}
    (hv : ∀ r : Fin d, v r ≠ 0 →
      deriv (fun s : ℝ ↦ θ (x + s • EuclideanSpace.single r 1)) 0 = 0) :
    fderiv ℝ (fun y ↦ (WithLp.toLp 2 ![Real.cos (θ y), Real.sin (θ y), 0] :
      EuclideanSpace ℝ (Fin 3))) x v = 0 := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t, 0]
  have hφ : ContDiff ℝ 2 φ := by
    rw [contDiff_euclidean]; intro i; fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
    · exact contDiff_const
  have hcomp :=
    ((hφ.differentiable (by decide) (θ x)).hasFDerivAt.comp x (hθ x).hasFDerivAt).fderiv
  have hθv : fderiv ℝ θ x v = 0 := by
    rw [euclideanSpace_eq_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul]; by_cases hvr : v r = 0; · simp [hvr]
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single r (1 : ℝ))
        (EuclideanSpace.single r (1 : ℝ)) (0 : ℝ) := by
      simpa only [id_eq, zero_smul, add_zero, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single r (1 : ℝ))).const_add x
    have hθx : HasFDerivAt θ (fderiv ℝ θ x) (x + (0 : ℝ) • EuclideanSpace.single r (1 : ℝ)) := by
      simpa only [zero_smul, add_zero] using (hθ x).hasFDerivAt
    rw [(hθx.comp_hasDerivAt (0 : ℝ) hline).deriv.symm]; exact mul_eq_zero_of_right _ (hv r hvr)
  change fderiv ℝ (φ ∘ θ) x v = 0; rw [hcomp, ContinuousLinearMap.comp_apply, hθv, map_zero]

/-- One-dimensional domain non-vacuity witness (`arXiv:2608.24576v1`, Section 2.1): on
`Ω = (0, 1)`, `m(x) = (cos(cos(π x)), sin(cos(π x)), 0)` is open, bounded, smooth, unit-length,
non-constant across `∂Ω`, admits a boundary outward unit normal `ν`, and satisfies the homogeneous
Neumann boundary condition `\label{boundary-large}` for every vector field `ν`. -/
theorem llg_domain_nonvacuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo 0 1}
    let m : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      WithLp.toLp 2 ![Real.cos (Real.cos (Real.pi * x 0)), Real.sin (Real.cos (Real.pi * x 0)), 0]
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContDiff ℝ 2 m ∧ (∀ x, ‖m x‖ = 1) ∧
      m (WithLp.toLp 2 ![0]) ≠ m (WithLp.toLp 2 ![1]) ∧
      (∃ ν : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
        TauCeti.PDE.IsBoundaryOutwardNormal Ω ν ∧ IsHomogeneousNeumannBC Ω ν m) ∧
      ∀ ν, IsHomogeneousNeumannBC Ω ν m := by
  intro Ω m
  have hΩ_eq : Ω = unitOpenCube 1 := by
    ext x; simp only [Ω, unitOpenCube, Fin.forall_fin_one, Set.mem_ofPred_eq]
  rw [hΩ_eq]
  let θ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (Real.pi * x 0)
  have hθ : ContDiff ℝ 2 θ :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_euclidean.mp contDiff_id 0))
  have hbc : ∀ (ν : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x,
      x ∈ frontier (unitOpenCube 1) → fderiv ℝ m x (ν x) = 0 :=
    fun ν x hx ↦ fderiv_cos_sin_eq_zero_of_coord_deriv_zero (θ := θ)
      (hθ.differentiable (by decide)) fun r _ ↦ by
        obtain ⟨_, r₀, hr₀⟩ := mem_frontier_unitOpenCube hx
        obtain rfl : r = 0 := Fin.eq_zero r; obtain rfl : r₀ = 0 := Fin.eq_zero r₀
        exact (hasDerivAt_cos_pi_coord_eq_zero hr₀).deriv
  refine ⟨isOpen_unitOpenCube 1, isBounded_unitOpenCube 1, contDiff_toLp_cos_sin hθ,
    fun x ↦ norm_toLp_cos_sin _, fun h ↦ ?_,
    ⟨unitCubeOutwardNormal 1, isBoundaryOutwardNormal_unitCubeOutwardNormal 1,
      isHomogeneousNeumannBC_iff.mpr fun x hx ↦ hbc (unitCubeOutwardNormal 1) x hx⟩,
    fun ν ↦ isHomogeneousNeumannBC_iff.mpr fun x hx ↦ hbc ν x hx⟩
  have h1 := congr_fun (congrArg WithLp.ofLp h) 1
  simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    Real.cos_zero, mul_one, Real.cos_pi, Real.sin_neg] at h1
  linarith [sin_one_pos]

/-- Three-dimensional domain non-vacuity witness (`arXiv:2608.24576v1`, Section 2.1): on the unit
cube `Ω = (0, 1)³`, `m(x) = (cos(cos(π x₀) cos(π x₁) cos(π x₂)), sin(...), 0)` is open, bounded,
smooth, unit-length, non-constant across `∂Ω`, satisfies `\label{boundary-large}` along an outward
unit normal `ν`, and satisfies the equivalence between `\label{c1-large}` and `\label{eq-model}`. -/
theorem llg_domain_3D_nonvacuous :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ r, x r ∈ Set.Ioo 0 1}
    let m : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      WithLp.toLp 2
        ![Real.cos (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)),
          Real.sin (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)),
          0]
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContDiff ℝ 2 m ∧ (∀ x, ‖m x‖ = 1) ∧
      m (WithLp.toLp 2 ![0, 0, 0]) ≠ m (WithLp.toLp 2 ![1, 0, 0]) ∧
      (∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        TauCeti.PDE.IsBoundaryOutwardNormal Ω ν ∧ IsHomogeneousNeumannBC Ω ν m) ∧
      ∀ α ε q he x, llgEffectiveFieldRHS α (m x) (effectiveField ε q Ω he m x) =
        llgExpandedRHS α ε (fun y ↦ compositeSource q (strayField Ω m y) (he y) (m y)) m x := by
  intro Ω m
  have hc : ∀ r : Fin 3,
      ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (Real.pi * x r)) :=
    fun r ↦ Real.contDiff_cos.comp (contDiff_const.mul (contDiff_euclidean.mp contDiff_id r))
  let θ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)
  have hθ : ContDiff ℝ 2 θ := ((hc 0).mul (hc 1)).mul (hc 2)
  have hC2 : ContDiff ℝ 2 m := contDiff_toLp_cos_sin hθ
  have hunit : ∀ x, ‖m x‖ = 1 := fun x ↦ norm_toLp_cos_sin _
  refine ⟨isOpen_unitOpenCube 3, isBounded_unitOpenCube 3, hC2, hunit, fun h ↦ ?_,
    ⟨unitCubeOutwardNormal 3, isBoundaryOutwardNormal_unitCubeOutwardNormal 3,
      isHomogeneousNeumannBC_iff.mpr fun x hx ↦ ?_⟩,
    fun α ε q he x ↦ llg_c1_large_eq_eq_model α ε q Ω he (m := m) hC2 hunit x⟩
  · have h1 := congr_fun (congrArg WithLp.ofLp h) 1
    simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, mul_zero, Real.cos_zero, mul_one, Real.cos_pi, Real.sin_neg] at h1
    linarith [sin_one_pos]
  · refine fderiv_cos_sin_eq_zero_of_coord_deriv_zero (θ := θ)
        (hθ.differentiable (by decide)) fun r hr ↦ ?_
    obtain ⟨hx_cl, _⟩ := mem_frontier_unitOpenCube hx
    have hr01 : x r = 0 ∨ x r = 1 := by
      by_contra! hne
      have hlt0 : ¬ x r ≤ 0 := not_le.mpr (lt_of_le_of_ne (hx_cl r).1 (Ne.symm hne.1))
      have hlt1 : ¬ 1 ≤ x r := not_le.mpr (lt_of_le_of_ne (hx_cl r).2 hne.2)
      rw [unitCubeOutwardNormal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlt0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt1, mul_zero] at hr
      exact hr rfl
    exact deriv_cos_pi_prod3_eq_zero hr01

/-! ### Bridges Between Spatial Finite-Difference Operators and Canonical `Δ` -/

private lemma fderiv_fderiv_single_eq_iteratedDeriv_two {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) (hdiff : DifferentiableAt ℝ (fderiv ℝ m) x) (r : Fin d) :
    fderiv ℝ (fun y ↦ fderiv ℝ m y (EuclideanSpace.single r (1 : ℝ))) x
      (EuclideanSpace.single r (1 : ℝ)) =
      iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 := by
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single r (1 : ℝ)
  let ℓ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x + s • v
  have hℓ : ∀ s : ℝ, HasDerivAt ℓ v s := fun s ↦ by
    simpa only [ℓ, id_eq, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
  have hℓ0 : ℓ 0 = x := by simp only [ℓ, zero_smul, add_zero]
  have hℓ_cont : ContinuousAt ℓ 0 := (hℓ 0).continuousAt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), deriv (m ∘ ℓ) s = fderiv ℝ m (ℓ s) v := by
    have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 m (ℓ s) := by
      rw [← hℓ0] at hm
      exact hℓ_cont.eventually (hm.eventually (by simp))
    filter_upwards [hnhds] with s hs
    exact ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s (hℓ s)).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    show (fun s : ℝ ↦ m (x + s • v)) = m ∘ ℓ from rfl, Filter.EventuallyEq.deriv_eq hev]
  have hclm : HasFDerivAt (fun y ↦ fderiv ℝ m y v)
      (fderiv ℝ (fun y ↦ fderiv ℝ m y v) x) (ℓ 0) :=
    hℓ0.symm ▸ (hdiff.clm_apply (differentiableAt_const v)).hasFDerivAt
  exact ((hclm.comp_hasDerivAt (0 : ℝ) (hℓ 0)).deriv).symm

/-- **Coordinate expansion of the canonical Laplacian** `Δ m x` as the sum of directional second
derivatives along the standard basis of `ℝ^d` (`arXiv:2608.24576v1`, Section 2.1). -/
theorem laplacian_eq_sum_iteratedDeriv_two {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin d)}
    (hm : ContDiffAt ℝ 2 m x) :
    Δ m x = ∑ r : Fin d, iteratedDeriv 2 (fun s : ℝ ↦ m (x + s • EuclideanSpace.single r 1)) 0 := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ m) x :=
    (hm.fderiv_right (m := 1) le_rfl).differentiableAt (by decide)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff]
  simp_rw [EuclideanSpace.basisFun_apply]
  exact Finset.sum_congr rfl fun r _ ↦ fderiv_fderiv_single_eq_iteratedDeriv_two hm hdiff r

/-- **Fourth-order `O(h^4)` spatial consistency** of `fourthOrderSpatialLaplacianCont` with
Mathlib's canonical `InnerProductSpace.laplacian` (`Δ`) for $C^6$ fields (`arXiv:2608.24576v1`,
Section 2.1). -/
theorem fourthOrderSpatialLaplacianCont_sub_laplacian_isBigO {d : ℕ}
    {m : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3)} (hm : ContDiff ℝ 6 m)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fun h : ℝ ↦ fourthOrderSpatialLaplacianCont h m x - Δ m x) =O[𝓝[≠] 0] (· ^ 4) := by
  have hC2 : ContDiffAt ℝ 2 m x := (hm.of_le (by decide)).contDiffAt
  exact (fourthOrderSpatialLaplacianCont_sub_isBigO hm x).congr_left fun h ↦ by
    rw [laplacian_eq_sum_iteratedDeriv_two hC2]

/-- **Third-order `O(h^3)` left-boundary ghost-cell extrapolation accuracy** for cell-centered
grids `x_{i+1/2} = (i + 1/2) h` when `u'(0) = 0` (`arXiv:2608.24576v1`, Section 2.1). -/
theorem neumannGhostExtend_cellCentered_left_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    (hderiv : deriv u 0 = 0) {N : ℕ} (hN : 2 ≤ N) :
    (fun h : ℝ ↦ neumannGhostExtend N (fun i ↦ u (((i.1 : ℝ) + 1 / 2) * h)) (-1) -
      u ((-1 / 2 : ℝ) * h)) =O[𝓝 0] (· ^ 3) ∧
    (fun h : ℝ ↦ neumannGhostExtend N (fun i ↦ u (((i.1 : ℝ) + 1 / 2) * h)) (-2) -
      u ((-3 / 2 : ℝ) * h)) =O[𝓝 0] (· ^ 3) := by
  refine ⟨?_, ?_⟩
  · exact (neumannGhostExtend_even_sub_isBigO hu hderiv (1 / 2 : ℝ)).congr_left fun h ↦ by
      rw [neumannGhostExtend_neg_one (by omega : 1 ≤ N)]; ring_nf
  · exact (neumannGhostExtend_even_sub_isBigO hu hderiv (3 / 2 : ℝ)).congr_left fun h ↦ by
      rw [neumannGhostExtend_neg_two hN]; ring_nf

/-- **Third-order `O(h^3)` right-boundary ghost-cell extrapolation accuracy** for cell-centered
grids when `u'(L) = 0` (`arXiv:2608.24576v1`, Section 2.1). -/
theorem neumannGhostExtend_cellCentered_right_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    {L : ℝ} (hderiv : deriv u L = 0) {N : ℕ} (hN : 2 ≤ N) :
    (fun h : ℝ ↦ neumannGhostExtend N
      (fun i ↦ u (L - (((N - 1 - i.1 : ℕ) : ℝ) + 1 / 2) * h)) (N : ℤ) -
      u (L + (1 / 2 : ℝ) * h)) =O[𝓝 0] (· ^ 3) ∧
    (fun h : ℝ ↦ neumannGhostExtend N
      (fun i ↦ u (L - (((N - 1 - i.1 : ℕ) : ℝ) + 1 / 2) * h)) ((N : ℤ) + 1) -
      u (L + (3 / 2 : ℝ) * h)) =O[𝓝 0] (· ^ 3) := by
  refine ⟨?_, ?_⟩
  · exact (neumannGhostExtend_right_even_sub_isBigO hu hderiv (1 / 2 : ℝ)).neg_left.congr_left
      fun h ↦ by rw [neumannGhostExtend_natCast (by omega : 1 ≤ N), Nat.sub_self]; ring_nf
  · have hidx : N - 1 - (N - 2) = 1 := by omega
    exact (neumannGhostExtend_right_even_sub_isBigO hu hderiv (3 / 2 : ℝ)).neg_left.congr_left
      fun h ↦ by rw [neumannGhostExtend_natCast_add_one hN]; dsimp only; rw [hidx]; ring_nf

end Papers.arxiv_2608_24576
