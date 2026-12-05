module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs

import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Inner Trajectory Recursion, Implicit-Function Hypergradient, and Simplex Optimum Distance

Inner minimizers, Hessian Loewner bounds, Neumann series, inner GD contraction, sensitivity
recursion, IFT hypergradient, and simplex optimum distance bound for `arXiv:2602.19510v1`.

## Main declarations
* `Papers.arxiv_2602_19510.simplexOpenNhds`, `isMinOn_domainOpt`, `gradient_trainLoss`,
  `isMinOn_thetaStar`, `smul_one_le_exactOptHessian`, `norm_one_sub_smul_le`,
  `norm_pow_sub_pow_le_of_bounds`, `hasSum_neumann_exactOptHessian`.
* `Papers.arxiv_2602_19510.norm_innerTraj_sub_thetaStar_le`, `fderiv_innerTraj_succ`,
  `unrolledHypergrad_eq_inner`, `coordGrad_outerObj`, `coordGrad_outerObj_eq_neg_mul_tsum`,
  `outerObj_sub_le_sum_coordGrad`, `norm_thetaStar_sub_thetaStar_le`.

## Source correspondence
* Eq. `(3)`, Prop. 4.1, Prop. B.1, Neumann series, Lemma C.3, contraction, power bound, and
  Lemma C.6.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter InnerProductSpace
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal

/-- Open neighborhood of $\Delta^m$ where `trainLoss ℓ w` is `(μ / 2)`-strongly convex. -/
def simplexOpenNhds (m : ℕ) (μ L : ℝ) : Set (Fin m → ℝ) :=
  {w | 3 / 4 < ∑ i : Fin m, w i ∧ ∀ i : Fin m, -(μ / (4 * (m : ℝ) * L)) < w i}
@[simp]
theorem mem_simplexOpenNhds_iff {m : ℕ} {μ L : ℝ} {w : Fin m → ℝ} :
    w ∈ simplexOpenNhds m μ L ↔
      3 / 4 < ∑ i : Fin m, w i ∧ ∀ i : Fin m, -(μ / (4 * (m : ℝ) * L)) < w i := by rfl
/-- `simplexOpenNhds m μ L` is open in `Fin m → ℝ`. -/
theorem isOpen_simplexOpenNhds (m : ℕ) (μ L : ℝ) : IsOpen (simplexOpenNhds m μ L) := by
  have heq : simplexOpenNhds m μ L = {w : Fin m → ℝ | 3 / 4 < ∑ i : Fin m, w i} ∩
      ⋂ i : Fin m, {w : Fin m → ℝ | -(μ / (4 * (m : ℝ) * L)) < w i} := by
    ext w; simp [mem_simplexOpenNhds_iff]
  exact heq ▸ (isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i))
/-- `simplexSet m` is contained in `simplexOpenNhds m μ L` when `0 < μ` and `0 < L`. -/
theorem simplexSet_subset_simplexOpenNhds {m : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    simplexSet m ⊆ simplexOpenNhds m μ L := fun w hw ↦ by
  rw [mem_simplexSet_iff] at hw; rw [mem_simplexOpenNhds_iff, hw.2]
  refine ⟨by norm_num, fun i ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr i.pos
  exact (neg_neg_of_pos (by positivity)).trans_le (hw.1 i)
private lemma pos_of_mem_simplexOpenNhds {m : ℕ} {μ L : ℝ} {w : Fin m → ℝ}
    (hw : w ∈ simplexOpenNhds m μ L) : 0 < m := by
  by_contra! hm0; obtain rfl := Nat.le_zero.mp hm0
  exact absurd (mem_simplexOpenNhds_iff.mp hw).1 (by norm_num)

section PreHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_smulRight_proj_single {m : ℕ} (v : Fin m → E) (j : Fin m) :
    (∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).smulRight (v i))
      (Pi.single j 1) = v j := by
  rw [sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
private lemma convexOn_univ_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) : ConvexOn ℝ univ (fun x ↦ ∑ i ∈ s, f i x) :=
  ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ (Finset.sum_le_sum fun i hi ↦
    (hf i hi).2 hx hy ha hb hab).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum])⟩
private lemma convexOn_half_mul_norm_sq_sub_of_hasLipschitzGrad {M : ℝ} {f : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad M f g) :
    ConvexOn ℝ univ (fun x ↦ M / 2 * ‖x‖ ^ 2 - f x) := by
  set ψ : E → ℝ := fun x ↦ M / 2 * ‖x‖ ^ 2 - f x
  have hsupp : ∀ u v : E, ψ u + ⟪M • u - g u, v - u⟫_ℝ ≤ ψ v := fun u v ↦ by
    have hnsq := norm_add_sq_real u (v - u); rw [add_sub_cancel] at hnsq
    dsimp only [ψ]; rw [hnsq, inner_sub_left, real_inner_smul_left]
    linarith [hsmooth.apply_le_add_inner_add_div_norm_sq u v]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz0 : a • (x - z) + b • (y - z) = 0 := by
    dsimp only [z]; rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hlin : a * ⟪M • z - g z, x - z⟫_ℝ + b * ⟪M • z - g z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hz0, inner_zero_right]
  have hle : (a + b) * ψ z + 0 ≤ a * ψ x + b * ψ y := by
    rw [← hlin]; linarith [mul_le_mul_of_nonneg_left (hsupp z x) ha,
      mul_le_mul_of_nonneg_left (hsupp z y) hb]
  rw [hab, one_mul, add_zero] at hle; simpa only [smul_eq_mul] using hle
private lemma norm_clm_pow_le (A : E →L[ℝ] E) (n : ℕ) : ‖A ^ n‖ ≤ ‖A‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le (A ^ k) A).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg A))

/-- Telescoping operator-norm bound on `‖P ^ i - Q ^ i‖`. -/
theorem norm_pow_sub_pow_le_sum (P Q : E →L[ℝ] E) (i : ℕ) :
    ‖P ^ i - Q ^ i‖ ≤ ∑ l ∈ Finset.range i, ‖P‖ ^ (i - 1 - l) * ‖P - Q‖ * ‖Q‖ ^ l := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, tsub_self, pow_zero, one_mul,
      show P ^ (k + 1) - Q ^ (k + 1) = P * (P ^ k - Q ^ k) + (P - Q) * Q ^ k by
        rw [pow_succ', pow_succ', mul_sub, sub_mul]; abel]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_clm_pow_le Q k) (norm_nonneg _))))
    refine (mul_le_mul_of_nonneg_left ih (norm_nonneg P)).trans_eq ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have := Finset.mem_range.mp hl
    rw [show k - l = (k - 1 - l) + 1 by omega, pow_succ']; ring
/-- Operator power perturbation bound under contraction and difference bounds. -/
theorem norm_pow_sub_pow_le_of_bounds {P Q : E →L[ℝ] E} {η δ μ μ_hat : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hP : ‖P‖ ≤ 1 - η * μ_hat) (hQ : ‖Q‖ ≤ 1 - η * μ) (hPQ : ‖P - Q‖ ≤ η * δ) (i : ℕ) :
    ‖P ^ i - Q ^ i‖ ≤ η * δ * (i : ℝ) * (1 - η * min μ μ_hat) ^ (i - 1) := by
  set ρ := 1 - η * min μ μ_hat
  have hPρ : ‖P‖ ≤ ρ := hP.trans (by linarith [mul_le_mul_of_nonneg_left (min_le_right μ μ_hat) hη])
  have hQρ : ‖Q‖ ≤ ρ := hQ.trans (by linarith [mul_le_mul_of_nonneg_left (min_le_left μ μ_hat) hη])
  have hρ0 : 0 ≤ ρ := (norm_nonneg P).trans hPρ
  have hsum : ∑ l ∈ Finset.range i, ‖P‖ ^ (i - 1 - l) * ‖P - Q‖ * ‖Q‖ ^ l ≤
      ∑ _l ∈ Finset.range i, η * δ * ρ ^ (i - 1) := Finset.sum_le_sum fun l hl ↦ by
    have := Finset.mem_range.mp hl
    exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg P) hPρ _) hPQ (norm_nonneg _)
      (pow_nonneg hρ0 _)) (pow_le_pow_left₀ (norm_nonneg Q) hQρ l) (pow_nonneg (norm_nonneg Q) l)
      (mul_nonneg (pow_nonneg hρ0 _) (mul_nonneg hη hδ))).trans_eq (by
      rw [show ρ ^ (i - 1 - l) * (η * δ) * ρ ^ l = η * δ * (ρ ^ (i - 1 - l) * ρ ^ l) by ring,
        ← pow_add, show i - 1 - l + l = i - 1 by omega])
  exact (norm_pow_sub_pow_le_sum P Q i).trans (hsum.trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring))
end PreHilbert

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_of_hasFDerivAt_innerSL {f : E → ℝ} {v x : E}
    (h : HasFDerivAt f (innerSL ℝ v) x) : HasGradientAt f v x := by
  rwa [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E v = innerSL ℝ v by ext; rfl]
private lemma exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad {c M : ℝ} {f : E → ℝ} {g : E → E}
    (hc : 0 < c) (hM : 0 < M) (hf : StrongConvexOn univ c f)
    (hsmooth : TauCeti.HasLipschitzGrad M f g) :
    ∃ xStar : E, IsMinOn f univ xStar ∧ g xStar = 0 ∧
      (∀ x, IsMinOn f univ x → x = xStar) ∧ (∀ x, g x = 0 ↔ x = xStar) := by
  set α : ℝ := 1 / (c + M)
  have hsum_pos : 0 < c + M := add_pos hc hM
  have hα_pos : 0 < α := one_div_pos.mpr hsum_pos
  have hcα_lt : c * α < 1 := by dsimp only [α]; rw [mul_one_div, div_lt_one hsum_pos]; linarith
  have hK : Real.toNNReal (1 - c * α) < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by linarith)]
    linarith [mul_pos hc hα_pos]
  have hcontr : ContractingWith (Real.toNNReal (1 - c * α)) (fun x ↦ x - α • g x) :=
    ⟨hK, TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad hc hM hf hsmooth
      hα_pos.le (div_le_div_of_nonneg_right (by norm_num) hsum_pos.le) hcα_lt.le⟩
  set xStar : E := ContractingWith.fixedPoint (fun x ↦ x - α • g x) hcontr
  have hg0 : g xStar = 0 :=
    (smul_eq_zero.mp (sub_eq_self.mp hcontr.fixedPoint_isFixedPt)).resolve_left hα_pos.ne'
  have hmin : IsMinOn f univ xStar := isMinOn_univ_iff.mpr fun x ↦ by
    have hlow := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) x
    rw [hg0, inner_zero_left, add_zero] at hlow
    linarith [show 0 ≤ c / 2 * ‖x - xStar‖ ^ 2 by positivity]
  have hg_iff : ∀ x, g x = 0 ↔ x = xStar := fun x ↦ ⟨fun hx ↦ by
    have hco := TauCeti.mul_norm_le_norm_grad_sub_of_strongConvexOn hf hsmooth.hasFDerivAt x xStar
    rw [hx, hg0, sub_self, norm_zero] at hco
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hco hc)),
    fun hx ↦ hx ▸ hg0⟩
  exact ⟨xStar, hmin, hg0, fun x hx ↦ (hg_iff x).mp (hsmooth.grad_eq_zero_of_isMin hx), hg_iff⟩
private lemma isPositive_of_convexOn_hasFDerivAt {F : E → ℝ} {gF : E → E} {H' : E →L[ℝ] E} {θ : E}
    (hF : ConvexOn ℝ univ F) (hdF : ∀ z : E, HasFDerivAt F (innerSL ℝ (gF z)) z)
    (hgF : HasFDerivAt gF H' θ) : ContinuousLinearMap.IsPositive H' := by
  have hHF : HasFDerivAt (∇ F) H' θ :=
    (funext fun z ↦ (hasGradientAt_of_hasFDerivAt_innerSL (hdF z)).gradient : ∇ F = gF) ▸ hgF
  have hpos := hF.isPositive_of_hasFDerivAt_gradient univ_mem
    (Eventually.of_forall fun z ↦ (hdF z).differentiableAt) hHF
  rwa [← ContinuousLinearMap.isPositive_toLinearMap_iff]
private lemma smul_one_le_fderiv_gradient_of_strongConvexOn {c : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ c f) (hdf : ∀ z : E, HasFDerivAt f (innerSL ℝ (∇ f z)) z) {θ : E}
    (hdg : DifferentiableAt ℝ (∇ f) θ) : c • (1 : E →L[ℝ] E) ≤ fderiv ℝ (∇ f) θ :=
  ContinuousLinearMap.le_def.mpr <| isPositive_of_convexOn_hasFDerivAt
    (strongConvexOn_iff_convex.mp hf) (fun z ↦ TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hdf z))
    (hdg.hasFDerivAt.sub ((hasFDerivAt_id θ).const_smul c))
private lemma fderiv_gradient_le_smul_one_of_hasLipschitzGrad {M : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad M f (∇ f)) {θ : E} (hdg : DifferentiableAt ℝ (∇ f) θ) :
    fderiv ℝ (∇ f) θ ≤ M • (1 : E →L[ℝ] E) :=
  ContinuousLinearMap.le_def.mpr <| isPositive_of_convexOn_hasFDerivAt
    (convexOn_half_mul_norm_sq_sub_of_hasLipschitzGrad hsmooth)
    (fun z ↦ ((TauCeti.hasFDerivAt_sub_half_mul_norm_sq (m := M) (hsmooth.hasFDerivAt z)).neg
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp; ring))
      |>.congr_fderiv (by ext v; simp))
    (((hasFDerivAt_id θ).const_smul M).sub hdg.hasFDerivAt)

/-- Contraction bound `‖1 - η • H‖ ≤ 1 - η * a` for `a • 1 ≤ H ≤ b • 1` and `0 ≤ η ≤ 1 / b`. -/
theorem norm_one_sub_smul_le {a b η : ℝ} {H : E →L[ℝ] E} (ha : a • (1 : E →L[ℝ] E) ≤ H)
    (hb : H ≤ b • (1 : E →L[ℝ] E)) (hb0 : 0 < b) (hη0 : 0 ≤ η) (hηb : η ≤ 1 / b)
    (hηa : η * a ≤ 1) : ‖(1 : E →L[ℝ] E) - η • H‖ ≤ 1 - η * a := by
  have hηb1 : η * b ≤ 1 := by
    simpa only [one_div_mul_cancel hb0.ne'] using mul_le_mul_of_nonneg_right hηb hb0.le
  have h1 : η • H ≤ (η * b) • (1 : E →L[ℝ] E) := by
    simpa only [smul_smul] using smul_le_smul_of_nonneg_left hb hη0
  have h2 : (η * b) • (1 : E →L[ℝ] E) ≤ 1 := ContinuousLinearMap.le_def.mpr <| by
    simpa only [sub_smul, one_smul] using
      (ContinuousLinearMap.isPositive_one (E := E)).smul_of_nonneg (sub_nonneg.mpr hηb1)
  rw [ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg
    (sub_nonneg.mpr (h1.trans h2)) (sub_nonneg.mpr hηa)]
  have hlow : (η * a) • (1 : E →L[ℝ] E) ≤ η • H := by
    simpa only [smul_smul] using smul_le_smul_of_nonneg_left ha hη0
  simpa only [sub_smul, one_smul] using sub_le_sub_left hlow 1
/-- For nontrivial `E`, `a • 1 ≤ H ≤ b • 1` and `0 ≤ η ≤ 1 / b` imply `‖1 - η • H‖ ≤ 1 - η * a`. -/
theorem norm_one_sub_smul_le_of_nontrivial [Nontrivial E] {a b η : ℝ} {H : E →L[ℝ] E}
    (ha : a • (1 : E →L[ℝ] E) ≤ H) (hb : H ≤ b • (1 : E →L[ℝ] E)) (hb0 : 0 < b) (hη0 : 0 ≤ η)
    (hηb : η ≤ 1 / b) : ‖(1 : E →L[ℝ] E) - η • H‖ ≤ 1 - η * a := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hpos := (ContinuousLinearMap.le_def.mp (ha.trans hb)).inner_nonneg_left v
  rw [← sub_smul, smul_apply, one_apply_eq_self, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hpos
  have hab : a ≤ b :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_left hpos (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  exact norm_one_sub_smul_le ha hb hb0 hη0 hηb ((mul_le_mul_of_nonneg_left hab hη0).trans
    (by simpa only [one_div_mul_cancel hb0.ne'] using mul_le_mul_of_nonneg_right hηb hb0.le))
private lemma isUnit_of_pos_smul_one_le {c : ℝ} {H : E →L[ℝ] E} (hc : 0 < c)
    (hH : c • (1 : E →L[ℝ] E) ≤ H) : IsUnit H := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map H (c := ⟨c, hc.le⟩)
    (by exact_mod_cast hc) fun x ↦ ?_
  have hx := (ContinuousLinearMap.le_def.mp hH).inner_nonneg_left x
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hx
  exact (by linarith : ‖x‖ ^ 2 * c ≤ ⟪H x, x⟫_ℝ).trans
    ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
/-- Initial condition $\frac{\partial \theta_{k,0}}{\partial w^{(j)}} = 0$ for sensitivity. -/
theorem fderiv_innerTraj_zero {m : ℕ} (ℓ : Fin m → E → ℝ) (η : ℝ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) : fderiv ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' 0) w (Pi.single j 1) = 0 := by
  rw [(funext fun w' ↦ innerTraj_zero ℓ η θ₀ w' : (fun w' ↦ innerTraj ℓ η θ₀ w' 0) = fun _ ↦ θ₀),
    fderiv_const_apply]; rfl

section Curvature
variable {m : ℕ} {μ L : ℝ} {ℓ : Fin m → E → ℝ}
private lemma domainOpt_spec (hcurv : HasDomainCurvature μ L ℓ) (j : Fin m) :
    IsMinOn (ℓ j) univ (domainOpt ℓ j) ∧ ∇ (ℓ j) (domainOpt ℓ j) = 0 := by
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨θs, hmin, hg0, huniq, _⟩ := exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    hμ hL (hdom j).2.1 (hdom j).2.2
  have heq := domainOpt_eq_of_isMinOn_of_unique hmin huniq
  exact ⟨heq ▸ hmin, heq ▸ hg0⟩
/-- Under `HasDomainCurvature μ L ℓ`, `domainOpt ℓ j` globally minimizes `ℓ j`. -/
theorem isMinOn_domainOpt (hcurv : HasDomainCurvature μ L ℓ) (j : Fin m) :
    IsMinOn (ℓ j) univ (domainOpt ℓ j) := (domainOpt_spec hcurv j).1
/-- Under `HasDomainCurvature μ L ℓ`, `∇ (ℓ j) (domainOpt ℓ j) = 0`. -/
theorem gradient_domainOpt_eq_zero (hcurv : HasDomainCurvature μ L ℓ) (j : Fin m) :
    ∇ (ℓ j) (domainOpt ℓ j) = 0 := (domainOpt_spec hcurv j).2
private lemma mem_simplexOpenNhds_of_mem_simplexSet (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) : w ∈ simplexOpenNhds m μ L :=
  simplexSet_subset_simplexOpenNhds (hasDomainCurvature_iff.mp hcurv).1
    (hasDomainCurvature_iff.mp hcurv).2.1 hw
private lemma hasFDerivAt_trainLoss (hcurv : HasDomainCurvature μ L ℓ) (w : Fin m → ℝ) (θ : E) :
    HasFDerivAt (trainLoss ℓ w) (innerSL ℝ (∑ i : Fin m, w i • ∇ (ℓ i) θ)) θ := by
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (((hasDomainCurvature_iff.mp hcurv).2.2 i).2.2.hasFDerivAt θ).const_mul (w i)
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by simp [trainLoss_apply]))
    |>.congr_fderiv (by ext v; simp)
/-- Weighted gradient expansion `∇ (trainLoss ℓ w) θ = ∑ i, w i • ∇ (ℓ i) θ`. -/
theorem gradient_trainLoss (hcurv : HasDomainCurvature μ L ℓ) (w : Fin m → ℝ) (θ : E) :
    ∇ (trainLoss ℓ w) θ = ∑ i : Fin m, w i • ∇ (ℓ i) θ :=
  (hasGradientAt_of_hasFDerivAt_innerSL (hasFDerivAt_trainLoss hcurv w θ)).gradient
/-- For any `w`, `trainLoss ℓ w` has `((∑ i, |w i|) * L)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_trainLoss (hcurv : HasDomainCurvature μ L ℓ) (w : Fin m → ℝ) :
    TauCeti.HasLipschitzGrad ((∑ i : Fin m, |w i|) * L) (trainLoss ℓ w) (∇ (trainLoss ℓ w)) := by
  obtain ⟨_, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  refine ⟨mul_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hL.le,
    fun θ ↦ gradient_trainLoss hcurv w θ ▸ hasFDerivAt_trainLoss hcurv w θ, fun x y ↦ ?_⟩
  rw [gradient_trainLoss hcurv w x, gradient_trainLoss hcurv w y, ← Finset.sum_sub_distrib]
  have hns : ‖∑ i : Fin m, (w i • ∇ (ℓ i) x - w i • ∇ (ℓ i) y)‖ ≤
      ∑ i : Fin m, ‖w i • (∇ (ℓ i) x - ∇ (ℓ i) y)‖ := by
    simpa only [smul_sub] using norm_sum_le Finset.univ (fun i ↦ w i • (∇ (ℓ i) x - ∇ (ℓ i) y))
  refine hns.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, mul_assoc]))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hdom i).2.2.lipschitz x y) (abs_nonneg _)
/-- On `simplexOpenNhds m μ L`, `trainLoss ℓ w` is `(μ / 2)`-strongly convex. -/
theorem strongConvexOn_trainLoss_of_mem_simplexOpenNhds (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexOpenNhds m μ L) :
    StrongConvexOn univ (μ / 2) (trainLoss ℓ w) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (pos_of_mem_simplexOpenNhds hw)
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hw_sum, hw_low⟩ := mem_simplexOpenNhds_iff.mp hw
  set c : Fin m → ℝ := fun i ↦ if 0 ≤ w i then w i * μ else w i * L
  have hconv_sum : ConvexOn ℝ univ (fun θ ↦ trainLoss ℓ w θ - (∑ i : Fin m, c i) / 2 * ‖θ‖ ^ 2) :=
    (convexOn_univ_sum Finset.univ (f := fun i θ ↦ w i * ℓ i θ - c i / 2 * ‖θ‖ ^ 2) fun i _ ↦ by
      dsimp only [c]; split_ifs with hwi
      · exact ((strongConvexOn_iff_convex.mp (hdom i).2.1).smul hwi).congr
          fun θ _ ↦ by simp only [smul_eq_mul]; ring
      · exact ((convexOn_half_mul_norm_sq_sub_of_hasLipschitzGrad (hdom i).2.2).smul
          (by linarith : 0 ≤ -w i)).congr fun θ _ ↦ by simp only [smul_eq_mul]; ring).congr
      fun θ _ ↦ by
        simp only [Finset.sum_sub_distrib, trainLoss_apply, ← Finset.sum_mul, ← Finset.sum_div]
  have hc_ge : ∀ i : Fin m, w i * μ - μ / (4 * (m : ℝ)) ≤ c i := fun i ↦ by
    dsimp only [c]; split_ifs with hwi
    · linarith [show 0 ≤ μ / (4 * (m : ℝ)) by positivity]
    · have : -(μ / (4 * (m : ℝ) * L)) * L = -(μ / (4 * (m : ℝ))) := by have := hL.ne'; field_simp
      linarith [mul_lt_mul_of_pos_right (hw_low i) hL, mul_neg_of_neg_of_pos (lt_of_not_ge hwi) hμ]
  have hsum_ge : μ / 2 ≤ ∑ i : Fin m, c i := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hc_ge i
    have h2 : ∑ i : Fin m, (w i * μ - μ / (4 * (m : ℝ))) = (∑ i : Fin m, w i) * μ - μ / 4 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; have := hm_pos.ne'; field_simp
    linarith [mul_lt_mul_of_pos_right hw_sum hμ]
  have hsc := strongConvexOn_iff_convex.mpr hconv_sum
  have hhalf : μ / 2 / 2 ≤ (∑ i : Fin m, c i) / 2 := by linarith
  exact ⟨hsc.1, fun x hx y hy a b ha hb hab ↦ by
    linarith [hsc.2 hx hy ha hb hab,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖x - y‖))
        (mul_nonneg ha hb)]⟩
/-- For `w ∈ simplexSet m`, `trainLoss ℓ w` is `μ`-strongly convex. -/
theorem strongConvexOn_trainLoss (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : StrongConvexOn univ μ (trainLoss ℓ w) := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  rw [strongConvexOn_iff_convex]
  refine (convexOn_univ_sum Finset.univ fun i _ ↦ (strongConvexOn_iff_convex.mp
    ((hasDomainCurvature_iff.mp hcurv).2.2 i).2.1).smul (hw_nn i)).congr fun θ _ ↦ ?_
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, trainLoss_apply, ← Finset.sum_mul,
    hw_sum, one_mul]
/-- For `w ∈ simplexSet m`, `trainLoss ℓ w` has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_trainLoss_of_mem_simplexSet (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) :
    TauCeti.HasLipschitzGrad L (trainLoss ℓ w) (∇ (trainLoss ℓ w)) := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  have habs : (∑ i : Fin m, |w i|) * L = L := by
    rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hw_nn i), hw_sum, one_mul]
  simpa only [habs] using hasLipschitzGrad_trainLoss hcurv w
private lemma thetaStar_spec_of_mem_simplexOpenNhds (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexOpenNhds m μ L) :
    IsMinOn (trainLoss ℓ w) univ (thetaStar ℓ w) ∧ ∇ (trainLoss ℓ w) (thetaStar ℓ w) = 0 ∧
      ∀ θ : E, thetaStar ℓ w = θ ↔ ∇ (trainLoss ℓ w) θ = 0 := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨θs, hmin, hg0, huniq, hg_iff⟩ := exists_isMinOn_of_strongConvexOn_of_hasLipschitzGrad
    (half_pos hμ) (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (∑ i, |w i|))) hL)
    (strongConvexOn_trainLoss_of_mem_simplexOpenNhds hcurv hw)
    ((hasLipschitzGrad_trainLoss hcurv w).mono
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) _) hL.le))
  have heq := thetaStar_eq_of_isMinOn_of_unique hmin huniq
  exact ⟨heq ▸ hmin, heq ▸ hg0, fun θ ↦ by rw [heq, hg_iff, eq_comm]⟩
/-- For `w ∈ simplexSet m`, `thetaStar ℓ w` globally minimizes `trainLoss ℓ w`. -/
theorem isMinOn_thetaStar (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : IsMinOn (trainLoss ℓ w) univ (thetaStar ℓ w) :=
  (thetaStar_spec_of_mem_simplexOpenNhds hcurv (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)).1
/-- For `w ∈ simplexSet m`, `∇ (trainLoss ℓ w) (thetaStar ℓ w) = 0`. -/
theorem gradient_trainLoss_thetaStar (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : ∇ (trainLoss ℓ w) (thetaStar ℓ w) = 0 :=
  (thetaStar_spec_of_mem_simplexOpenNhds hcurv (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)).2.1
/-- For `w ∈ simplexSet m`, `thetaStar ℓ w = θ` iff `∇ (trainLoss ℓ w) θ = 0`. -/
theorem thetaStar_eq_iff_gradient_eq_zero (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (θ : E) : thetaStar ℓ w = θ ↔ ∇ (trainLoss ℓ w) θ = 0 :=
  (thetaStar_spec_of_mem_simplexOpenNhds hcurv
    (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)).2.2 θ
private lemma contDiff_one_gradient_domain (hcurv : HasDomainCurvature μ L ℓ) (i : Fin m) :
    ContDiff ℝ 1 (∇ (ℓ i)) :=
  ((hasDomainCurvature_iff.mp hcurv).2.2 i).1.gradient_right (by norm_num)
private lemma hasFDerivAt_gradient_trainLoss (hcurv : HasDomainCurvature μ L ℓ) (w : Fin m → ℝ)
    (θ : E) : HasFDerivAt (∇ (trainLoss ℓ w)) (∑ i : Fin m, w i • fderiv ℝ (∇ (ℓ i)) θ) θ :=
  (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ (((contDiff_one_gradient_domain hcurv i)
    |>.differentiable one_ne_zero).differentiableAt.hasFDerivAt).const_smul (w i))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by simp [gradient_trainLoss hcurv w θ'])
/-- Weighted Hessian formula for `fderiv ℝ (∇ (trainLoss ℓ w)) θ`. -/
theorem fderiv_gradient_trainLoss (hcurv : HasDomainCurvature μ L ℓ) (w : Fin m → ℝ) (θ : E) :
    fderiv ℝ (∇ (trainLoss ℓ w)) θ = ∑ i : Fin m, w i • fderiv ℝ (∇ (ℓ i)) θ :=
  (hasFDerivAt_gradient_trainLoss hcurv w θ).fderiv
/-- Lower Loewner bound `(μ / 2) • 1 ≤ fderiv ℝ (∇ (trainLoss ℓ w)) θ` on `simplexOpenNhds`. -/
theorem half_smul_one_le_fderiv_gradient_trainLoss (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexOpenNhds m μ L) (θ : E) :
    (μ / 2) • (1 : E →L[ℝ] E) ≤ fderiv ℝ (∇ (trainLoss ℓ w)) θ :=
  smul_one_le_fderiv_gradient_of_strongConvexOn
    (strongConvexOn_trainLoss_of_mem_simplexOpenNhds hcurv hw)
    (fun z ↦ gradient_trainLoss hcurv w z ▸ hasFDerivAt_trainLoss hcurv w z)
    (hasFDerivAt_gradient_trainLoss hcurv w θ).differentiableAt
/-- Lower Loewner bound `μ • 1 ≤ fderiv ℝ (∇ (trainLoss ℓ w)) θ` for `w ∈ simplexSet m`. -/
theorem smul_one_le_fderiv_gradient_trainLoss (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (θ : E) : μ • (1 : E →L[ℝ] E) ≤ fderiv ℝ (∇ (trainLoss ℓ w)) θ :=
  smul_one_le_fderiv_gradient_of_strongConvexOn (strongConvexOn_trainLoss hcurv hw)
    (fun z ↦ gradient_trainLoss hcurv w z ▸ hasFDerivAt_trainLoss hcurv w z)
    (hasFDerivAt_gradient_trainLoss hcurv w θ).differentiableAt
/-- Upper Loewner bound `fderiv ℝ (∇ (trainLoss ℓ w)) θ ≤ L • 1` for `w ∈ simplexSet m`. -/
theorem fderiv_gradient_trainLoss_le_smul_one (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (θ : E) : fderiv ℝ (∇ (trainLoss ℓ w)) θ ≤ L • (1 : E →L[ℝ] E) :=
  fderiv_gradient_le_smul_one_of_hasLipschitzGrad
    (hasLipschitzGrad_trainLoss_of_mem_simplexSet hcurv hw)
    (hasFDerivAt_gradient_trainLoss hcurv w θ).differentiableAt
/-- Lower Loewner bound $\mu I \preceq H^*(w)$ for $w \in \Delta^m$. -/
theorem smul_one_le_exactOptHessian (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : μ • (1 : E →L[ℝ] E) ≤ exactOptHessian ℓ w :=
  exactOptHessian_def ℓ w ▸ smul_one_le_fderiv_gradient_trainLoss hcurv hw (thetaStar ℓ w)
/-- Upper Loewner bound $H^*(w) \preceq L I$ for $w \in \Delta^m$. -/
theorem exactOptHessian_le_smul_one (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : exactOptHessian ℓ w ≤ L • (1 : E →L[ℝ] E) :=
  exactOptHessian_def ℓ w ▸ fderiv_gradient_trainLoss_le_smul_one hcurv hw (thetaStar ℓ w)
/-- For `w ∈ simplexSet m`, `exactOptHessian ℓ w` is a unit in `E →L[ℝ] E`. -/
theorem isUnit_exactOptHessian (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : IsUnit (exactOptHessian ℓ w) :=
  isUnit_of_pos_smul_one_le (hasDomainCurvature_iff.mp hcurv).1
    (smul_one_le_exactOptHessian hcurv hw)
/-- Neumann series for `Ring.inverse (exactOptHessian ℓ w)` when `0 < η` and `η < 1 / L`. -/
theorem hasSum_neumann_exactOptHessian (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 < η) (hηL : η < 1 / L) :
    HasSum (fun i : ℕ ↦ η • ((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i)
      (Ring.inverse (exactOptHessian ℓ w)) := by
  by_cases hsub : Subsingleton E
  · have : Subsingleton (E →L[ℝ] E) := inferInstance
    convert hasSum_zero (α := E →L[ℝ] E) (β := ℕ)
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
    set H := exactOptHessian ℓ w
    have hnorm : ‖(1 : E →L[ℝ] E) - η • H‖ < 1 :=
      (norm_one_sub_smul_le_of_nontrivial (smul_one_le_exactOptHessian hcurv hw)
        (exactOptHessian_le_smul_one hcurv hw) hL hη0.le hηL.le).trans_lt
        (by linarith [mul_pos hη0 hμ])
    have hgeom := hasSum_geom_series_inverse ((1 : E →L[ℝ] E) - η • H) hnorm
    rw [sub_sub_cancel 1 (η • H)] at hgeom
    obtain ⟨u, hu⟩ := isUnit_exactOptHessian hcurv hw
    let uη : (E →L[ℝ] E)ˣ := ⟨η • (u : E →L[ℝ] E), η⁻¹ • (↑u⁻¹ : E →L[ℝ] E),
      by simp [smul_smul, inv_mul_cancel₀ hη0.ne'], by simp [smul_smul, mul_inv_cancel₀ hη0.ne']⟩
    have hinv_smul : η • (η • H)⁻¹ʳ = H⁻¹ʳ := by
      dsimp only [H]; rw [← hu, show (η • (u : E →L[ℝ] E))⁻¹ʳ = η⁻¹ • (↑u⁻¹ : E →L[ℝ] E) from
        Ring.inverse_unit uη, Ring.inverse_unit, smul_smul, mul_inv_cancel₀ hη0.ne', one_smul]
    simpa only [hinv_smul] using hgeom.const_smul η
/-- One-step squared contraction of inner GD for $w \in \Delta^m$ and $0 \le \eta \le \mu / L^2$. -/
theorem norm_gradStep_trainLoss_sub_thetaStar_sq_le (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) (θ : E) :
    ‖(θ - η • ∇ (trainLoss ℓ w) θ) - thetaStar ℓ w‖ ^ 2 ≤
      (1 - η * μ) * ‖θ - thetaStar ℓ w‖ ^ 2 := by
  obtain ⟨_, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hsm := hasLipschitzGrad_trainLoss_of_mem_simplexSet hcurv hw
  have hg0 := gradient_trainLoss_thetaStar hcurv hw
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
    (strongConvexOn_trainLoss hcurv hw) hsm.hasFDerivAt θ (thetaStar ℓ w)
  have hl := hsm.lipschitz θ (thetaStar ℓ w); rw [hg0, sub_zero] at hmono hl
  have hlip : ‖∇ (trainLoss ℓ w) θ‖ ^ 2 ≤ L ^ 2 * ‖θ - thetaStar ℓ w‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans_eq (mul_pow L _ 2)
  have hηL : η ^ 2 * L ^ 2 ≤ η * μ := by
    linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hL)).mp hη) hη0,
      show η * (η * L ^ 2) = η ^ 2 * L ^ 2 by ring]
  rw [show (θ - η • ∇ (trainLoss ℓ w) θ) - thetaStar ℓ w =
      (θ - thetaStar ℓ w) - η • ∇ (trainLoss ℓ w) θ by abel,
    norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0, real_inner_smul_right, real_inner_comm,
    mul_pow]
  linarith [mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2 * η),
    (mul_le_mul_of_nonneg_left hlip (sq_nonneg η)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hηL (sq_nonneg _))]
/-- Weakened squared factor $(1 - \eta \mu / 2)^2$ for one inner gradient-descent step. -/
theorem norm_gradStep_trainLoss_sub_thetaStar_sq_le_half_sq (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) (θ : E) :
    ‖(θ - η • ∇ (trainLoss ℓ w) θ) - thetaStar ℓ w‖ ^ 2 ≤
      (1 - η * μ / 2) ^ 2 * ‖θ - thetaStar ℓ w‖ ^ 2 :=
  (norm_gradStep_trainLoss_sub_thetaStar_sq_le hcurv hw hη0 hη θ).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (η * μ / 2)]) (sq_nonneg _))
/-- Multi-step linear contraction of `innerTraj` toward `thetaStar ℓ w` on `simplexSet m`. -/
theorem norm_innerTraj_sub_thetaStar_le (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) (θ₀ : E) (t : ℕ) :
    ‖innerTraj ℓ η θ₀ w t - thetaStar ℓ w‖ ≤ (1 - η * μ / 2) ^ t * ‖θ₀ - thetaStar ℓ w‖ := by
  rcases eq_or_ne θ₀ (thetaStar ℓ w) with rfl | hne
  · induction t with
    | zero => simp [innerTraj_zero]
    | succ s ih =>
      rw [innerTraj_succ, sub_eq_zero.mp (norm_le_zero_iff.mp (ih.trans_eq (by simp))),
        gradient_trainLoss_thetaStar hcurv hw, smul_zero, sub_zero]; simp
  · have h0 := (sq_nonneg _).trans (norm_gradStep_trainLoss_sub_thetaStar_sq_le hcurv hw hη0 hη θ₀)
    have hfac_nn : 0 ≤ 1 - η * μ / 2 := by
      linarith [nonneg_of_mul_nonneg_left h0 (sq_pos_of_pos (norm_sub_pos_iff.mpr hne)),
        mul_nonneg hη0 (hasDomainCurvature_iff.mp hcurv).1.le]
    induction t with
    | zero => rw [innerTraj_zero, pow_zero, one_mul]
    | succ s ih =>
      rw [innerTraj_succ]
      have hstep := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfac_nn (norm_nonneg _))).mp (by
        simpa only [mul_pow] using norm_gradStep_trainLoss_sub_thetaStar_sq_le_half_sq
          hcurv hw hη0 hη (innerTraj ℓ η θ₀ w s))
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hfac_nn).trans_eq (by rw [pow_succ']; ring))
/-- Squared multi-step contraction of `innerTraj` toward `thetaStar ℓ w` on `simplexSet m`. -/
theorem norm_innerTraj_sub_thetaStar_sq_le (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) (θ₀ : E) (t : ℕ) :
    ‖innerTraj ℓ η θ₀ w t - thetaStar ℓ w‖ ^ 2 ≤
      (1 - η * μ / 2) ^ (2 * t) * ‖θ₀ - thetaStar ℓ w‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_innerTraj_sub_thetaStar_le hcurv hw hη0 hη θ₀ t) 2
  rwa [mul_pow, ← pow_mul, mul_comm t 2] at h
/-- Under `HasDomainCurvature μ L ℓ`, `w' ↦ innerTraj ℓ η θ₀ w' t` is Fréchet differentiable. -/
theorem differentiableAt_innerTraj (hcurv : HasDomainCurvature μ L ℓ) (η : ℝ) (θ₀ : E)
    (w : Fin m → ℝ) (t : ℕ) : DifferentiableAt ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' t) w := by
  induction t with
  | zero =>
    exact (differentiableAt_const θ₀).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ innerTraj_zero ℓ η θ₀ w')
  | succ s ih =>
    exact (ih.sub ((DifferentiableAt.sum (u := Finset.univ) fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) i).differentiableAt).smul
        (((contDiff_one_gradient_domain hcurv i).differentiable one_ne_zero
          |>.differentiableAt).comp w ih)).const_smul η)).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ by simp [innerTraj_succ, gradient_trainLoss hcurv w'])
/-- Exact coordinate sensitivity recursion for `innerTraj`. -/
theorem fderiv_innerTraj_succ (hcurv : HasDomainCurvature μ L ℓ) (η : ℝ) (θ₀ : E)
    (w : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    fderiv ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' (t + 1)) w (Pi.single j 1) =
      (ContinuousLinearMap.id ℝ E - η • fderiv ℝ (∇ (trainLoss ℓ w)) (innerTraj ℓ η θ₀ w t))
        (fderiv ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' t) w (Pi.single j 1)) -
        η • ∇ (ℓ j) (innerTraj ℓ η θ₀ w t) := by
  set φ : (Fin m → ℝ) → E := fun w' ↦ innerTraj ℓ η θ₀ w' t
  set Dφ := fderiv ℝ φ w
  have hdφ : HasFDerivAt φ Dφ w := (differentiableAt_innerTraj hcurv η θ₀ w t).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
    (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.smul
      ((((contDiff_one_gradient_domain hcurv i).differentiable one_ne_zero
        |>.differentiableAt).hasFDerivAt).comp w hdφ)
  have hsucc : HasFDerivAt (fun w' ↦ innerTraj ℓ η θ₀ w' (t + 1))
      (Dφ - η • ∑ i : Fin m, (w i • ((fderiv ℝ (∇ (ℓ i)) (φ w)).comp Dφ) +
        (ContinuousLinearMap.proj (R := ℝ) i).smulRight (∇ (ℓ i) (φ w)))) w :=
    (hdφ.sub (hsum.const_smul η)).congr_of_eventuallyEq (Eventually.of_forall fun w' ↦ by
      dsimp only [φ]; simp [innerTraj_succ, gradient_trainLoss hcurv w'])
  rw [hsucc.fderiv, sub_apply, smul_apply, Finset.sum_add_distrib, add_apply,
    sum_smulRight_proj_single (fun i ↦ ∇ (ℓ i) (φ w)) j, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  rw [show ∑ i : Fin m, w i • fderiv ℝ (∇ (ℓ i)) (φ w) (Dφ (Pi.single j 1)) =
      fderiv ℝ (∇ (trainLoss ℓ w)) (φ w) (Dφ (Pi.single j 1)) by
        rw [fderiv_gradient_trainLoss hcurv w (φ w), sum_apply]; simp only [smul_apply],
    smul_add, sub_apply, ContinuousLinearMap.id_apply, smul_apply]; abel
/-- Chain-rule formula for `unrolledHypergrad ℓ valLoss η T θ₀ w j`. -/
theorem unrolledHypergrad_eq_inner {L_V : ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) (η : ℝ) (T : ℕ) (θ₀ : E) (w : Fin m → ℝ)
    (j : Fin m) : unrolledHypergrad ℓ valLoss η T θ₀ w j =
      ⟪∇ valLoss (innerTraj ℓ η θ₀ w T),
        fderiv ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' T) w (Pi.single j 1)⟫_ℝ := by
  have hcomp : HasFDerivAt (fun w' ↦ valLoss (innerTraj ℓ η θ₀ w' T))
      ((innerSL ℝ (∇ valLoss (innerTraj ℓ η θ₀ w T))).comp
        (fderiv ℝ (fun w' ↦ innerTraj ℓ η θ₀ w' T) w)) w :=
    ((hasValLossSmoothness_iff.mp hval).2.2.hasFDerivAt _).comp w
      (differentiableAt_innerTraj hcurv η θ₀ w T).hasFDerivAt
  rw [unrolledHypergrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
private lemma hasFDerivAt_thetaStar_of_mem_simplexOpenNhds (hcurv : HasDomainCurvature μ L ℓ)
    {w : Fin m → ℝ} (hw : w ∈ simplexOpenNhds m μ L) :
    HasFDerivAt (thetaStar ℓ) (- (Ring.inverse (exactOptHessian ℓ w)) ∘L (∑ i : Fin m,
      (ContinuousLinearMap.proj (R := ℝ) i).smulRight (∇ (ℓ i) (thetaStar ℓ w)))) w := by
  set θs := thetaStar ℓ w
  set Φ : (Fin m → ℝ) × E → E := fun p ↦ ∑ i : Fin m, p.1 i • ∇ (ℓ i) p.2
  set Φ' : (Fin m → ℝ) × E →L[ℝ] E := ∑ i : Fin m, (w i • ((fderiv ℝ (∇ (ℓ i)) θs).comp
    (.snd ℝ (Fin m → ℝ) E)) + ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (.fst ℝ (Fin m → ℝ) E)).smulRight (∇ (ℓ i) θs))
  have hstrict : HasStrictFDerivAt Φ Φ' (w, θs) :=
    (HasStrictFDerivAt.sum (u := Finset.univ) fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) i).comp (.fst ℝ (Fin m → ℝ) E)).hasStrictFDerivAt
        (x := (w, θs))).smul (((contDiff_one_gradient_domain hcurv i).hasStrictFDerivAt
          (x := θs) one_ne_zero).comp (w, θs) hasStrictFDerivAt_snd)).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by simp [Φ])
  have hinr : Φ' ∘L .inr ℝ (Fin m → ℝ) E = fderiv ℝ (∇ (trainLoss ℓ w)) θs := by
    ext v; simp [Φ', fderiv_gradient_trainLoss hcurv w θs]
  have hinl : Φ' ∘L .inl ℝ (Fin m → ℝ) E =
      ∑ i : Fin m, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (∇ (ℓ i) θs) := by ext; simp [Φ']
  have huH : IsUnit (fderiv ℝ (∇ (trainLoss ℓ w)) θs) := isUnit_of_pos_smul_one_le
    (half_pos (hasDomainCurvature_iff.mp hcurv).1)
    (half_smul_one_le_fderiv_gradient_trainLoss hcurv hw θs)
  have hinv2 : (Φ' ∘L .inr ℝ (Fin m → ℝ) E).IsInvertible :=
    hinr ▸ .of_inverse (Ring.mul_inverse_cancel _ huH) (Ring.inverse_mul_cancel _ huH)
  have hΦ0 : Φ (w, θs) = 0 := by
    dsimp only [Φ]; rw [← gradient_trainLoss hcurv w θs]
    exact (thetaStar_spec_of_mem_simplexOpenNhds hcurv hw).2.1
  have hev_eq : thetaStar ℓ =ᶠ[𝓝 w] hstrict.implicitFunctionOfProdDomain hinv2 := by
    filter_upwards [hstrict.eventually_apply_implicitFunctionOfProdDomain hinv2,
      (isOpen_simplexOpenNhds m μ L).mem_nhds hw] with w' hw'Eq hw'Mem
    rw [(thetaStar_spec_of_mem_simplexOpenNhds hcurv hw'Mem).2.2, gradient_trainLoss hcurv w']
    exact hw'Eq.trans hΦ0
  exact ((hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv2).hasFDerivAt
    |>.congr_of_eventuallyEq hev_eq).congr_fderiv (by
      rw [hinr, hinl, ← ContinuousLinearMap.ringInverse_eq_inverse]
      dsimp only [θs]; rw [← exactOptHessian_def])
/-- For `w ∈ simplexSet m`, `thetaStar ℓ` is Fréchet differentiable at `w`. -/
theorem differentiableAt_thetaStar (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) : DifferentiableAt ℝ (thetaStar ℓ) w :=
  (hasFDerivAt_thetaStar_of_mem_simplexOpenNhds hcurv
    (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)).differentiableAt
/-- Implicit Function Theorem derivative `fderiv ℝ (thetaStar ℓ) w (Pi.single j 1)` on `Δ^m`. -/
theorem fderiv_thetaStar_single (hcurv : HasDomainCurvature μ L ℓ) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (j : Fin m) : fderiv ℝ (thetaStar ℓ) w (Pi.single j 1) =
      - (Ring.inverse (exactOptHessian ℓ w)) (∇ (ℓ j) (thetaStar ℓ w)) := by
  rw [(hasFDerivAt_thetaStar_of_mem_simplexOpenNhds hcurv
    (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, neg_apply,
    sum_smulRight_proj_single (fun i ↦ ∇ (ℓ i) (thetaStar ℓ w)) j]
private lemma hasFDerivAt_outerObj {L_V : ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ} (hw : w ∈ simplexSet m) :
    HasFDerivAt (outerObj ℓ valLoss)
      ((innerSL ℝ (∇ valLoss (thetaStar ℓ w))).comp (fderiv ℝ (thetaStar ℓ) w)) w :=
  (((hasValLossSmoothness_iff.mp hval).2.2.hasFDerivAt (thetaStar ℓ w)).comp w
    (differentiableAt_thetaStar hcurv hw).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w' ↦ outerObj_apply ℓ valLoss w')
/-- For `w ∈ simplexSet m`, `outerObj ℓ valLoss` is Fréchet differentiable at `w`. -/
theorem differentiableAt_outerObj {L_V : ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ} (hw : w ∈ simplexSet m) :
    DifferentiableAt ℝ (outerObj ℓ valLoss) w :=
  (hasFDerivAt_outerObj hcurv hval hw).differentiableAt
/-- `outerObj ℓ valLoss` is continuous on `simplexSet m`. -/
theorem continuousOn_outerObj {L_V : ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) : ContinuousOn (outerObj ℓ valLoss) (simplexSet m) :=
  fun w hw ↦ (differentiableAt_outerObj (w := w) hcurv hval hw).continuousAt.continuousWithinAt
/-- For `0 < m`, `outerObj ℓ valLoss` attains `outerOptVal ℓ valLoss` on `simplexSet m`. -/
theorem exists_outerObj_eq_outerOptVal {L_V : ℝ} {valLoss : E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss) (hm : 0 < m) :
    ∃ wStar ∈ simplexSet m, outerObj ℓ valLoss wStar = outerOptVal ℓ valLoss := by
  obtain ⟨wStar, hwStar, hmin⟩ := (isCompact_simplexSet m).exists_isMinOn
    ⟨uniformWeights m, uniformWeights_mem_simplexSet hm⟩ (continuousOn_outerObj hcurv hval)
  have hleast : IsLeast (outerObj ℓ valLoss '' simplexSet m) (outerObj ℓ valLoss wStar) :=
    ⟨mem_image_of_mem _ hwStar, by rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩
  rw [outerOptVal_def, hleast.csInf_eq]; exact ⟨wStar, hwStar, rfl⟩
/-- Exact hypergradient formula for `coordGrad (outerObj ℓ valLoss) w j` on `simplexSet m`. -/
theorem coordGrad_outerObj {L_V : ℝ} {valLoss : E → ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (j : Fin m) :
    coordGrad (outerObj ℓ valLoss) w j = - ⟪∇ valLoss (thetaStar ℓ w),
      (Ring.inverse (exactOptHessian ℓ w)) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ := by
  rw [coordGrad_apply, (hasFDerivAt_outerObj hcurv hval hw).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_thetaStar_single hcurv hw j, innerSL_apply_apply, inner_neg_right]
/-- Neumann-series `HasSum` expansion of `coordGrad (outerObj ℓ valLoss) w j`. -/
theorem hasSum_neumann_coordGrad_outerObj {L_V η : ℝ} {valLoss : E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (hη0 : 0 < η) (hηL : η < 1 / L) (j : Fin m) :
    HasSum (fun i : ℕ ↦ -η * ⟪∇ valLoss (thetaStar ℓ w),
        (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ)
      (coordGrad (outerObj ℓ valLoss) w j) := by
  set ev : (E →L[ℝ] E) →L[ℝ] ℝ := -(innerSL ℝ (∇ valLoss (thetaStar ℓ w))).comp
    (ContinuousLinearMap.apply ℝ E (∇ (ℓ j) (thetaStar ℓ w)))
  rw [coordGrad_outerObj hcurv hval hw j]
  refine (ev.hasSum (hasSum_neumann_exactOptHessian hcurv hw hη0 hηL)).congr_fun fun i ↦ ?_
  simp only [ev, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    smul_apply, innerSL_apply_apply, real_inner_smul_right]; ring
/-- `tsum` Neumann-series expansion of `coordGrad (outerObj ℓ valLoss) w j`. -/
theorem coordGrad_outerObj_eq_neg_mul_tsum {L_V η : ℝ} {valLoss : E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (hη0 : 0 < η) (hηL : η < 1 / L) (j : Fin m) :
    coordGrad (outerObj ℓ valLoss) w j = -η * ∑' i : ℕ, ⟪∇ valLoss (thetaStar ℓ w),
      (((1 : E →L[ℝ] E) - η • exactOptHessian ℓ w) ^ i) (∇ (ℓ j) (thetaStar ℓ w))⟫_ℝ := by
  rw [← (hasSum_neumann_coordGrad_outerObj hcurv hval hw hη0 hηL j).tsum_eq, tsum_mul_left]
/-- First-order convexity inequality for `outerObj ℓ valLoss` on `simplexSet m`. -/
theorem outerObj_sub_le_sum_coordGrad {L_V : ℝ} {valLoss : E → ℝ}
    (hcurv : HasDomainCurvature μ L ℓ) (hval : HasValLossSmoothness L_V valLoss)
    (hconv : ConvexOn ℝ (simplexSet m) (outerObj ℓ valLoss)) {w w' : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (hw' : w' ∈ simplexSet m) :
    outerObj ℓ valLoss w - outerObj ℓ valLoss w' ≤
      ∑ j : Fin m, coordGrad (outerObj ℓ valLoss) w j * (w j - w' j) := by
  set F := outerObj ℓ valLoss
  have hsc : StrongConvexOn (simplexSet m) 0 F :=
    ⟨hconv.1, fun x hx y hy a b ha hb hab ↦ by simpa using hconv.2 hx hy ha hb hab⟩
  have hdir := hsc.add_add_le_of_hasFDerivWithinAt hw hw'
    (differentiableAt_outerObj hcurv hval hw).hasFDerivAt.hasFDerivWithinAt
  have hexp : fderiv ℝ F w (w - w') = ∑ j : Fin m, coordGrad F w j * (w j - w' j) := by
    conv_lhs => rw [show w - w' = ∑ j : Fin m, (w j - w' j) • Pi.single j 1 by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, coordGrad_apply]
  linarith [show fderiv ℝ F w (w - w') = -fderiv ℝ F w (w' - w) by
    rw [← ContinuousLinearMap.map_neg, neg_sub], show 0 / 2 * ‖w' - w‖ ^ 2 = (0 : ℝ) by ring]
/-- Weighted squared distance bound between `thetaStar ℓ w` and `domainOpt ℓ j` on `Δ^m`. -/
theorem sum_mul_norm_thetaStar_sub_domainOpt_sq_le {D : ℝ} (hcurv : HasDomainCurvature μ L ℓ)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) {w : Fin m → ℝ}
    (hw : w ∈ simplexSet m) :
    ∑ j : Fin m, w j * ‖thetaStar ℓ w - domainOpt ℓ j‖ ^ 2 ≤ (L / μ * D) ^ 2 := by
  let i₀ : Fin m := ⟨0, pos_of_mem_simplexOpenNhds (mem_simplexOpenNhds_of_mem_simplexSet hcurv hw)⟩
  obtain ⟨hμ, hL, hdom⟩ := hasDomainCurvature_iff.mp hcurv
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  set θs := thetaStar ℓ w
  have h0 : ∑ j : Fin m, w j * ⟪∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ = 0 := by
    have hz : ⟪∑ j : Fin m, w j • ∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ = 0 := by
      rw [← gradient_trainLoss hcurv w θs, gradient_trainLoss_thetaStar hcurv hw, inner_zero_left]
    rwa [sum_inner, Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _] at hz
  have hterm : ∑ j : Fin m, w j * (2 * μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2) ≤
      ∑ j : Fin m, (2 * μ * (w j * ⟪∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ) +
        w j * (μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2) + w j * (L * D) ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ by
      have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
        (hdom j).2.1 (hdom j).2.2.hasFDerivAt θs (domainOpt ℓ j)
      rw [gradient_domainOpt_eq_zero hcurv j, sub_zero] at hmono
      have hgn : ‖∇ (ℓ j) θs‖ ≤ L * ‖θs - domainOpt ℓ j‖ := by
        simpa only [gradient_domainOpt_eq_zero hcurv j, sub_zero] using
          (hdom j).2.2.lipschitz θs (domainOpt ℓ j)
      have hcs := (real_inner_le_norm _ (domainOpt ℓ i₀ - domainOpt ℓ j)).trans
        (mul_le_mul hgn (hdist i₀ j) (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _)))
      have hsp : ⟪∇ (ℓ j) θs, θs - domainOpt ℓ j⟫_ℝ -
          ⟪∇ (ℓ j) θs, domainOpt ℓ i₀ - domainOpt ℓ j⟫_ℝ =
          ⟪∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ := by rw [← inner_sub_right]; congr 1; abel
      have hj : 2 * μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2 ≤
          2 * μ * ⟪∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ +
            μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2 + (L * D) ^ 2 := by
        nlinarith [hμ, sq_nonneg (μ * ‖θs - domainOpt ℓ j‖ - L * D)]
      linarith [mul_le_mul_of_nonneg_left hj (hw_nn j)]
  have hlhs : ∑ j : Fin m, w j * (2 * μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2) =
      2 * μ ^ 2 * ∑ j : Fin m, w j * ‖θs - domainOpt ℓ j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : ∑ j : Fin m, (2 * μ * (w j * ⟪∇ (ℓ j) θs, θs - domainOpt ℓ i₀⟫_ℝ) +
        w j * (μ ^ 2 * ‖θs - domainOpt ℓ j‖ ^ 2) + w j * (L * D) ^ 2) =
      μ ^ 2 * (∑ j : Fin m, w j * ‖θs - domainOpt ℓ j‖ ^ 2) + (L * D) ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h0, mul_zero, zero_add,
      hw_sum, one_mul]
    rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [div_mul_eq_mul_div, div_pow]; exact (le_div_iff₀ (sq_pos_of_pos hμ)).mpr (by linarith)
/-- Uniform bound $\|\theta^*(w) - \theta^*(w')\| \le (2 L / \mu + 1) D$ on $\Delta^m$. -/
theorem norm_thetaStar_sub_thetaStar_le {D : ℝ} (hcurv : HasDomainCurvature μ L ℓ) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D) {w w' : Fin m → ℝ}
    (hw : w ∈ simplexSet m) (hw' : w' ∈ simplexSet m) :
    ‖thetaStar ℓ w - thetaStar ℓ w'‖ ≤ (2 * L / μ + 1) * D := by
  obtain ⟨hμ, hL, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hex : ∀ u ∈ simplexSet m, ∃ j : Fin m, ‖thetaStar ℓ u - domainOpt ℓ j‖ ≤ L / μ * D :=
    fun u hu ↦ by
      have hm := pos_of_mem_simplexOpenNhds (mem_simplexOpenNhds_of_mem_simplexSet hcurv hu)
      obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin m ↦ ‖thetaStar ℓ u - domainOpt ℓ i‖) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      obtain ⟨hu_nn, hu_sum⟩ := mem_simplexSet_iff.mp hu
      have hmin_sq : ‖thetaStar ℓ u - domainOpt ℓ j‖ ^ 2 ≤
          ∑ i : Fin m, u i * ‖thetaStar ℓ u - domainOpt ℓ i‖ ^ 2 := by
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hj i (Finset.mem_univ i)) 2) (hu_nn i)
        rwa [← Finset.sum_mul, hu_sum, one_mul] at this
      exact ⟨j, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (hmin_sq.trans (sum_mul_norm_thetaStar_sub_domainOpt_sq_le hcurv hdist hu))⟩
  obtain ⟨j, hj⟩ := hex w hw
  obtain ⟨j', hj'⟩ := hex w' hw'
  have htri : ‖thetaStar ℓ w - thetaStar ℓ w'‖ ≤ ‖thetaStar ℓ w - domainOpt ℓ j‖ +
      ‖domainOpt ℓ j - domainOpt ℓ j'‖ + ‖thetaStar ℓ w' - domainOpt ℓ j'‖ := by
    rw [show thetaStar ℓ w - thetaStar ℓ w' = (thetaStar ℓ w - domainOpt ℓ j) +
      ((domainOpt ℓ j - domainOpt ℓ j') + (domainOpt ℓ j' - thetaStar ℓ w')) by abel]
    exact (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans
      (by rw [norm_sub_rev (domainOpt ℓ j'), add_assoc]))
  linarith [hdist j j', show L / μ * D + D + L / μ * D = (2 * L / μ + 1) * D by ring]
end Curvature
end Hilbert
end Papers.arxiv_2602_19510
