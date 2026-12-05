module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
/-!
# Implicit Bias of Lion-K, AdamW, and Muon (`arXiv:2605.09991v1`)

Canonical dual norms, block-separable joint seminorms and subdifferentials, exact characterization
of the Lion-`K` limit-point set under Clarke subdifferentials, and KKT implicit-bias properties of
convergent iterates of decoupled AdamW, blockwise Lion-`K`, and Muon for Fangzhao Zhang, Sungyoon
Kim, Erica Zhang, Yiqi Jiang, and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to
Muon* (`arXiv:2605.09991v1`), formalized under standard Lean axioms.

## Main declarations

- **Dual norms and optimizer regularizers**: `dualSeminorm`, `jointSeminorm`,
  `dualSeminorm_joint_eq_max`, `subdifferential_jointSeminorm_iff`, `nuclearSeminorm`,
  `dualSeminorm_nuclearSeminorm_eq_matOpNorm`, `l2Seminorm`, `dualSeminorm_l2_eq_l2`,
  `frobSeminorm`, `dualSeminorm_frobSeminorm_eq_matFrobNorm`, `l1MatSeminorm`, `l1VecSeminorm`,
  `dualSeminorm_l1Mat_eq_matMaxNorm`, `dualSeminorm_l1Vec_eq_vecInfNorm`,
  `opRegNorm_eq_max_dualSeminorm`, `frobRegNorm_eq_max_dualSeminorm`,
  `maxRegNorm_eq_max_dualSeminorm_l1`.
- **Exact Lion-`K` limit set**: `IsLionKTrajectory`, `lionKLimitSet`, `prop_exact`.
- **Decoupled weight-decay KKT stationarity**: `adamWBoxNLP`, `appxprop2_adamW_norm_le_inv_lambda`,
  `appxprop2_adamW_eps_fixedPoint`, `appxprop2_adamW_kkt_of_eps_zero`,
  `appxprop2_adamW_kkt_contDiff`, `IsSubdiffKKT`, `appxprop2_lionK_kkt`,
  `appxprop2_lionK_kkt_contDiff`, `appxprop2_muon_kkt`, `appxprop2_muon_kkt_contDiff`.

## Source correspondence

- `neurips_2026.tex`, `\label{sec:imbias}` (lines 301–325),
  `\label{sec:framework}` (lines 347–375), `\label{prop:exact}` (lines 883–932), and
  `\label{appxprop2:decoupleweights}` (lines 965–1151).

## Formalization Notes

- In `\label{appxprop2:decoupleweights}` (lines 977–1012), KKT stationarity for decoupled AdamW
  holds at `ε = 0` (matching Xie and Li 2024, Theorem 1.1) whereas for `ε > 0` the norm bound
  `‖θ^*‖_∞ ≤ 1 / λ` holds (`appxprop2_adamW_norm_le_inv_lambda`) while interior fixed points need
  not satisfy KKT (`appxprop2_adamW_eps_fixedPoint`, `erratum_appxprop2_adamW_eps_pos`); see
  `README.md#formalization-notes`.
-/
@[expose] public section
namespace Papers.arxiv_2605_09991
open Filter Set
open scoped Topology Pointwise InnerProductSpace Matrix
/-! ### 1. Canonical Dual Norm and Block-Separable Dual Norm -/
/-- Canonical inner-product bilinear pairing `E →ₗ[ℝ] E →ₗ[ℝ] ℝ`. -/
noncomputable def innerBilin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, y⟫_ℝ) inner_add_left
  (fun c x y ↦ real_inner_smul_left x y c) inner_add_right (fun c x y ↦ real_inner_smul_right x y c)
@[simp, grind =] theorem innerBilin_apply (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : innerBilin E x y = ⟪x, y⟫_ℝ := rfl
private theorem continuous_of_subadd_neg_bound {E : Type*} [NormedAddCommGroup E] (F : E → ℝ)
    (hadd : ∀ x y, F (x + y) ≤ F x + F y) (hneg : ∀ x, F (-x) = F x) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ x, F x ≤ C * ‖x‖) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨C, hC⟩) fun y x ↦ ?_).continuous
  have h1 := hadd (y - x) x; have h2 := hadd (x - y) y; rw [sub_add_cancel] at h1
  rw [sub_add_cancel, ← neg_sub y x, hneg] at h2; rw [Real.dist_eq, abs_sub_le_iff, dist_eq_norm]
  exact ⟨(sub_le_iff_le_add.mpr h1).trans (hbd _), (sub_le_iff_le_add.mpr h2).trans (hbd _)⟩
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
private theorem continuous_of_seminorm_finDim (K : Seminorm ℝ E) : Continuous K := by
  let b := Module.finBasis ℝ E; let L : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ⟨b.equivFun.toLinearMap, b.equivFun.toLinearMap.continuous_of_finiteDimensional⟩
  refine continuous_of_subadd_neg_bound K (map_add_le_add K) (map_neg_eq_map K)
    ((∑ i, K (b i)) * ‖L‖) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ apply_nonneg K _)
    (norm_nonneg L)) fun x ↦ ((congrArg K (b.sum_repr x).symm).trans_le
      (Finset.le_sum_of_subadditive K (map_zero K).le (map_add_le_add K) _ _)).trans
      ((Finset.sum_le_sum fun i _ ↦ ?_ : ∑ i, K (b.repr x i • b i) ≤
        ∑ i, (‖L‖ * ‖x‖) * K (b i)).trans_eq (by rw [← Finset.mul_sum]; ring))
  rw [map_smul_eq_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
    ((norm_le_pi_norm (L x) i).trans (L.le_opNorm x)) (apply_nonneg K _)
/-- Every definite seminorm on a finite-dimensional real space dominates `c * ‖x‖`. -/
theorem exists_pos_mul_norm_le_seminorm (K : Seminorm ℝ E) (hK : ∀ x, K x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ K x := by
  by_cases hE : Subsingleton E; · exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  have := not_subsingleton_iff_nontrivial.mp hE
  obtain ⟨u, hum, humin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (continuous_of_seminorm_finDim K).continuousOn
  refine ⟨K u, lt_of_le_of_ne (apply_nonneg K u) (Ne.symm fun h0 ↦ (fun h ↦ by
    simp [h] at hum) (hK u h0)), fun x ↦ ?_⟩
  by_cases hx : x = 0; · simp [hx]
  have hxn := norm_pos_iff.mpr hx
  have hle := isMinOn_iff.mp humin (‖x‖⁻¹ • x) (by simp [norm_smul, hxn.ne'])
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le)] at hle
  exact (mul_le_mul_of_nonneg_right hle hxn.le).trans_eq (by field_simp [hxn.ne'])
end
section InnerDual
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Canonical dual norm `K_d(v) = sup { ⟪v, w⟫ | K w ≤ 1 }` for a seminorm `K`. -/
noncomputable def dualSeminorm (K : Seminorm ℝ E) (v : E) : ℝ :=
  sSup { t : ℝ | ∃ w : E, K w ≤ 1 ∧ t = ⟪v, w⟫_ℝ }
theorem dualSeminorm_def (K : Seminorm ℝ E) (v : E) : dualSeminorm K v =
    sSup { t : ℝ | ∃ w : E, K w ≤ 1 ∧ t = ⟪v, w⟫_ℝ } := rfl
theorem dualSeminorm_nonneg (K : Seminorm ℝ E) (v : E) : 0 ≤ dualSeminorm K v := by
  rw [dualSeminorm_def]; by_cases h : BddAbove { t : ℝ | ∃ w : E, K w ≤ 1 ∧ t = ⟪v, w⟫_ℝ }
  exacts [le_csSup h ⟨0, by simp, by simp⟩, by rw [Real.sSup_of_not_bddAbove h]]
@[simp, grind =] theorem dualSeminorm_zero (K : Seminorm ℝ E) : dualSeminorm K 0 = 0 :=
  le_antisymm (dualSeminorm_def K 0 ▸ Real.sSup_le (by rintro _ ⟨w, _, rfl⟩; simp) le_rfl)
    (dualSeminorm_nonneg K 0)
theorem dualSeminorm_neg (K : Seminorm ℝ E) (v : E) : dualSeminorm K (-v) = dualSeminorm K v := by
  simp only [dualSeminorm_def]; congr 1; ext t; constructor <;> rintro ⟨w, hw, ht⟩ <;>
    exact ⟨-w, by simpa using hw, by simpa using ht⟩
theorem norm_mem_subdiff_eq_and_inner (K : Seminorm ℝ E) {z v : E}
    (hv : v ∈ TauCeti.subdifferential (innerBilin E) (fun w ↦ (K w : EReal)) z) :
    dualSeminorm K v ≤ 1 ∧ ⟪v, z⟫_ℝ = K z := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hv; have h0 := hv 0; have h2 := hv ((2 : ℝ) • z)
  simp only [innerBilin_apply, zero_sub, inner_neg_left, map_zero, show (2 : ℝ) • z - z = z by
    module, map_smul_eq_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h0 h2
  refine ⟨dualSeminorm_def K v ▸ Real.sSup_le (fun _ ⟨w, hw, ht⟩ ↦ ht ▸ ?_) zero_le_one,
    by rw [real_inner_comm]; linarith⟩
  have hw' := hv w; rw [innerBilin_apply, inner_sub_left] at hw'
  linarith [real_inner_comm v w, real_inner_comm v z]
theorem dualSeminorm_le_one_of_mem_subdiff (K : Seminorm ℝ E) {z v : E}
    (hv : v ∈ TauCeti.subdifferential (innerBilin E) (fun w ↦ (K w : EReal)) z) :
    dualSeminorm K v ≤ 1 := (norm_mem_subdiff_eq_and_inner K hv).1
private theorem dualSeminorm_mem_le {K : Seminorm ℝ E} {c : ℝ} (hc : 0 < c)
    (hb : ∀ x : E, c * ‖x‖ ≤ K x) (v : E) :
    ∀ t ∈ { t : ℝ | ∃ w : E, K w ≤ 1 ∧ t = ⟪v, w⟫_ℝ }, t ≤ c⁻¹ * ‖v‖ := fun _ ⟨w, hw, ht⟩ ↦ by
  have hwn : ‖w‖ ≤ c⁻¹ := by rw [← one_div]; exact (le_div_iff₀' hc).mpr ((hb w).trans hw)
  exact ht ▸ ((le_abs_self _).trans (abs_real_inner_le_norm v w)).trans
    ((mul_le_mul_of_nonneg_left hwn (norm_nonneg v)).trans_eq (mul_comm _ _))
section FinDim
variable [FiniteDimensional ℝ E]
theorem bddAbove_dualSeminorm {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) (v : E) :
    BddAbove { t : ℝ | ∃ w : E, K w ≤ 1 ∧ t = ⟪v, w⟫_ℝ } :=
  let ⟨_, hc, hb⟩ := exists_pos_mul_norm_le_seminorm K hK; ⟨_⁻¹ * ‖v‖, dualSeminorm_mem_le hc hb v⟩
theorem dualSeminorm_le_mul_norm {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E, dualSeminorm K v ≤ C * ‖v‖ :=
  let ⟨c, hc, hb⟩ := exists_pos_mul_norm_le_seminorm K hK
  ⟨c⁻¹, inv_pos.mpr hc, fun v ↦ Real.sSup_le (dualSeminorm_mem_le hc hb v) (by positivity)⟩
theorem abs_real_inner_le_dualSeminorm_mul {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0)
    (v w : E) : |⟪v, w⟫_ℝ| ≤ dualSeminorm K v * K w := by
  have hpos : ∀ x : E, ⟪v, x⟫_ℝ ≤ dualSeminorm K v * K x := fun x ↦ by
    by_cases hx : K x = 0; · rw [hK x hx]; simp
    have hKx : 0 < K x := lt_of_le_of_ne (apply_nonneg K x) (Ne.symm hx)
    have hsup := le_csSup (bddAbove_dualSeminorm hK v) ⟨(K x)⁻¹ • x, by simp [map_smul_eq_mul,
      abs_of_pos hKx, hKx.ne'], rfl⟩
    rw [real_inner_smul_right] at hsup; exact (mul_inv_cancel_left₀ hKx.ne' _).symm.trans_le
      ((mul_le_mul_of_nonneg_left hsup hKx.le).trans_eq (mul_comm _ _))
  refine abs_le.mpr ⟨?_, hpos w⟩; have h := hpos (-w); rw [inner_neg_right, map_neg_eq_map] at h
  linarith
theorem dualSeminorm_add_le {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) (u v : E) :
    dualSeminorm K (u + v) ≤ dualSeminorm K u + dualSeminorm K v := by
  refine dualSeminorm_def K _ ▸ Real.sSup_le (fun _ ⟨w, hw, ht⟩ ↦ ht ▸ ?_)
    (add_nonneg (dualSeminorm_nonneg K u) (dualSeminorm_nonneg K v))
  rw [inner_add_left]; exact add_le_add (le_csSup (bddAbove_dualSeminorm hK u) ⟨w, hw, rfl⟩)
    (le_csSup (bddAbove_dualSeminorm hK v) ⟨w, hw, rfl⟩)
theorem dualSeminorm_smul {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) (r : ℝ) (v : E) :
    dualSeminorm K (r • v) = |r| * dualSeminorm K v := by
  have hle : ∀ {a : ℝ}, 0 ≤ a → ∀ u : E, dualSeminorm K (a • u) ≤ a * dualSeminorm K u :=
    fun {a} ha u ↦ dualSeminorm_def K (a • u) ▸ Real.sSup_le (fun _ ⟨w, hw, ht⟩ ↦ ht ▸ by
      rw [real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (le_csSup
        (bddAbove_dualSeminorm hK u) ⟨w, hw, rfl⟩) ha) (mul_nonneg ha (dualSeminorm_nonneg K u))
  have hpos : ∀ {a : ℝ}, 0 < a → ∀ u : E, dualSeminorm K (a • u) = a * dualSeminorm K u :=
    fun {a} ha u ↦ le_antisymm (hle ha.le u) ((inv_smul_smul₀ ha.ne' u ▸ mul_le_mul_of_nonneg_left
      (hle (inv_nonneg.mpr ha.le) (a • u)) ha.le).trans_eq (mul_inv_cancel_left₀ ha.ne' _))
  rcases lt_trichotomy r 0 with hr | rfl | hr <;> [rw [abs_of_neg hr,
    show r • v = (-r) • (-v) by module, hpos (neg_pos.mpr hr) (-v), dualSeminorm_neg]; simp;
    rw [abs_of_pos hr, hpos hr v]]
theorem dualSeminorm_eq_zero_iff {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) {v : E} :
    dualSeminorm K v = 0 ↔ v = 0 := ⟨fun h ↦ norm_eq_zero.mp (by
  nlinarith [norm_nonneg v, show ‖v‖ ^ 2 ≤ 0 from real_inner_self_eq_norm_sq v ▸
    ((le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hK v v)).trans_eq
      (by simp [h])]), fun h ↦ by simp [h]⟩
theorem continuous_dualSeminorm {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) :
    Continuous (dualSeminorm K) :=
  let ⟨_, hC, hbd⟩ := dualSeminorm_le_mul_norm hK
  continuous_of_subadd_neg_bound _ (dualSeminorm_add_le hK) (dualSeminorm_neg K) _ hC.le hbd
theorem mem_subdiff_zero_iff_dualSeminorm_le_one {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0)
    {v : E} : v ∈ TauCeti.subdifferential (innerBilin E) (fun z ↦ (K z : EReal)) 0 ↔
      dualSeminorm K v ≤ 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff]; simp only [map_zero, sub_zero, zero_add,
    innerBilin_apply]
  refine ⟨fun h ↦ dualSeminorm_def K v ▸ Real.sSup_le (fun _ ⟨w, hw, ht⟩ ↦ ht ▸ by
    rw [real_inner_comm]; exact (h w).trans hw) zero_le_one, fun h w ↦ by
    rw [real_inner_comm]; exact ((le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hK v
      w)).trans ((mul_le_mul_of_nonneg_right h (apply_nonneg K w)).trans_eq (one_mul _))⟩
theorem nonempty_subdiff_dualSeminorm {K : Seminorm ℝ E} (hK : ∀ x, K x = 0 → x = 0) (θ : E) :
    (TauCeti.subdifferential (innerBilin E) (fun z ↦ (dualSeminorm K z : EReal)) θ).Nonempty := by
  obtain ⟨c, hc, hbd⟩ := exists_pos_mul_norm_le_seminorm K hK
  obtain ⟨w, hwm, hwmax⟩ := ((isCompact_closedBall (0 : E) c⁻¹).of_isClosed_subset
    (isClosed_le (continuous_of_seminorm_finDim K) continuous_const) fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← one_div]
      exact (le_div_iff₀' hc).mpr ((hbd w).trans hw)).exists_isMaxOn ⟨0, by simp⟩
    (continuous_const.inner continuous_id : Continuous fun w : E ↦ ⟪θ, w⟫_ℝ).continuousOn
  have hReq : dualSeminorm K θ = ⟪θ, w⟫_ℝ := dualSeminorm_def K θ ▸ IsGreatest.csSup_eq
    ⟨⟨w, hwm, rfl⟩, fun _ ⟨u, hu, ht⟩ ↦ ht ▸ isMaxOn_iff.mp hwmax u hu⟩
  refine ⟨w, ?_⟩; rw [TauCeti.mem_subdifferential_coe_iff]; intro z
  rw [innerBilin_apply, inner_sub_left, real_inner_comm w z, ← hReq]
  linarith [real_inner_comm z w ▸ ((le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hK z
    w)).trans ((mul_le_mul_of_nonneg_left hwm (dualSeminorm_nonneg K z)).trans_eq (mul_one _))]
end FinDim
end InnerDual
section JointSpace
variable {ιD : Type*} {m : ℕ}
/-- Canonical vectorized Euclidean joint parameter space for `(W, α)`. -/
abbrev JointEuc (ιD : Type*) (m : ℕ) := EuclideanSpace ℝ ((ιD × Fin m) ⊕ Fin m)
/-- Packs `W` and `α` into `JointEuc ιD m`. -/
noncomputable def packJoint (W : EuclideanSpace ℝ (ιD × Fin m)) (α : EuclideanSpace ℝ (Fin m)) :
    JointEuc ιD m := WithLp.toLp 2 (Sum.elim (fun p ↦ W p) (fun j ↦ α j))
/-- Extracts the first-layer block `W` from `JointEuc ιD m`. -/
noncomputable def unpackJointW : JointEuc ιD m →ₗ[ℝ] EuclideanSpace ℝ (ιD × Fin m) where
  toFun θ := WithLp.toLp 2 fun p ↦ θ (Sum.inl p); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Extracts the second-layer block `α` from `JointEuc ιD m`. -/
noncomputable def unpackJointAlpha : JointEuc ιD m →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun θ := WithLp.toLp 2 fun j ↦ θ (Sum.inr j); map_add' _ _ := rfl; map_smul' _ _ := rfl
section
variable (W : EuclideanSpace ℝ (ιD × Fin m)) (α : EuclideanSpace ℝ (Fin m))
@[simp] theorem packJoint_apply_inl (p : ιD × Fin m) : packJoint W α (Sum.inl p) = W p := rfl
@[simp] theorem packJoint_apply_inr (j : Fin m) : packJoint W α (Sum.inr j) = α j := rfl
@[simp] theorem unpackJointW_packJoint : unpackJointW (packJoint W α) = W := by ext p; rfl
@[simp] theorem unpackJointAlpha_packJoint : unpackJointAlpha (packJoint W α) = α := by ext j; rfl
end
@[simp] theorem unpackJointW_apply (θ : JointEuc ιD m) (p : ιD × Fin m) :
    unpackJointW θ p = θ (Sum.inl p) := rfl
@[simp] theorem unpackJointAlpha_apply (θ : JointEuc ιD m) (j : Fin m) :
    unpackJointAlpha θ j = θ (Sum.inr j) := rfl
@[simp] theorem packJoint_unpackJoint (θ : JointEuc ιD m) :
    packJoint (unpackJointW θ) (unpackJointAlpha θ) = θ := by ext (p | j) <;> rfl
theorem packJoint_zero : packJoint (0 : EuclideanSpace ℝ (ιD × Fin m))
    (0 : EuclideanSpace ℝ (Fin m)) = 0 := by ext (p | j) <;> rfl
/-- Block-separable joint seminorm `K_W(W) + K_α(α)` on `JointEuc ιD m`. -/
noncomputable def jointSeminorm (K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)))
    (K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))) : Seminorm ℝ (JointEuc ιD m) :=
  K_W.comp unpackJointW + K_α.comp unpackJointAlpha
@[simp, grind =] theorem jointSeminorm_apply (K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)))
    (K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))) (θ : JointEuc ιD m) :
    jointSeminorm K_W K_α θ = K_W (unpackJointW θ) + K_α (unpackJointAlpha θ) := rfl
theorem jointSeminorm_eq_zero_iff {K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m))}
    {K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))} (hKW : ∀ x, K_W x = 0 → x = 0)
    (hKα : ∀ x, K_α x = 0 → x = 0) (θ : JointEuc ιD m) :
    jointSeminorm K_W K_α θ = 0 → θ = 0 := fun h ↦ by
  have hs := (add_eq_zero_iff_of_nonneg (apply_nonneg K_W _) (apply_nonneg K_α _)).mp h
  rw [← packJoint_unpackJoint θ, hKW _ hs.1, hKα _ hs.2, packJoint_zero]
section
variable [Fintype ιD]
theorem inner_joint_eq_add (θ η : JointEuc ιD m) : ⟪θ, η⟫_ℝ =
    ⟪unpackJointW θ, unpackJointW η⟫_ℝ + ⟪unpackJointAlpha θ, unpackJointAlpha η⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    unpackJointW_apply, unpackJointAlpha_apply]
/-- Dual norm of `K_W W + K_α α` equals `max (K_{W,d} U) (K_{α,d} β)`. -/
theorem dualSeminorm_joint_eq_max {K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m))}
    {K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))} (hKW : ∀ x, K_W x = 0 → x = 0)
    (hKα : ∀ x, K_α x = 0 → x = 0) (θ : JointEuc ιD m) :
    dualSeminorm (jointSeminorm K_W K_α) θ =
      max (dualSeminorm K_W (unpackJointW θ)) (dualSeminorm K_α (unpackJointAlpha θ)) := by
  have hJ := jointSeminorm_eq_zero_iff hKW hKα; refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [dualSeminorm_def]; refine Real.sSup_le ?_ (le_max_of_le_left (dualSeminorm_nonneg K_W _))
    rintro _ ⟨η, hη, rfl⟩; rw [inner_joint_eq_add]
    let dW := dualSeminorm K_W (unpackJointW θ); let dα := dualSeminorm K_α (unpackJointAlpha θ)
    let w := unpackJointW η; let a := unpackJointAlpha η
    have := (le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hKW (unpackJointW θ) w)
    have := (le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hKα (unpackJointAlpha θ) a)
    nlinarith [le_max_left dW dα, le_max_right dW dα, apply_nonneg K_W w, apply_nonneg K_α a,
      jointSeminorm_apply K_W K_α η, dualSeminorm_nonneg K_W (unpackJointW θ)]
  all_goals rw [dualSeminorm_def]; refine Real.sSup_le ?_ (dualSeminorm_nonneg _ _)
  · rintro _ ⟨w, hw, rfl⟩; exact dualSeminorm_def (jointSeminorm K_W K_α) θ ▸ le_csSup
      (bddAbove_dualSeminorm hJ θ) ⟨packJoint w 0, by simp [hw], by simp [inner_joint_eq_add]⟩
  · rintro _ ⟨a, ha, rfl⟩; exact dualSeminorm_def (jointSeminorm K_W K_α) θ ▸ le_csSup
      (bddAbove_dualSeminorm hJ θ) ⟨packJoint 0 a, by simp [ha], by simp [inner_joint_eq_add]⟩
/-- Subdifferential of `K_W(W) + K_α(α)` splits as `∂K_W(M_W) × ∂K_α(M_α)`. -/
theorem subdifferential_jointSeminorm_iff (K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)))
    (K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))) (M_W V_W : EuclideanSpace ℝ (ιD × Fin m))
    (M_α V_α : EuclideanSpace ℝ (Fin m)) : packJoint V_W V_α ∈ TauCeti.subdifferential
      (innerBilin (JointEuc ιD m)) (fun z ↦ (jointSeminorm K_W K_α z : EReal)) (packJoint M_W M_α)
    ↔ V_W ∈ TauCeti.subdifferential (innerBilin (EuclideanSpace ℝ (ιD × Fin m)))
      (fun z ↦ (K_W z : EReal)) M_W ∧ V_α ∈ TauCeti.subdifferential
      (innerBilin (EuclideanSpace ℝ (Fin m))) (fun z ↦ (K_α z : EReal)) M_α := by
  simp only [TauCeti.mem_subdifferential_coe_iff, innerBilin_apply, jointSeminorm_apply,
    unpackJointW_packJoint, unpackJointAlpha_packJoint]
  refine ⟨fun h ↦ ⟨fun z_W ↦ ?_, fun z_α ↦ ?_⟩, fun ⟨hW, hα⟩ z ↦ ?_⟩
  · have hz := h (packJoint z_W M_α); simp [inner_joint_eq_add] at hz; linarith
  · have hz := h (packJoint M_W z_α); simp [inner_joint_eq_add] at hz; linarith
  · have := hW (unpackJointW z); have := hα (unpackJointAlpha z); simp only [inner_joint_eq_add,
      map_sub, unpackJointW_packJoint, unpackJointAlpha_packJoint]; linarith
end
end JointSpace
/-- Canonical linear equivalence `EuclideanSpace ℝ (ιD × Fin m) ≃ₗ[ℝ] Matrix ιD (Fin m) ℝ`. -/
noncomputable def eucToMat {ιD : Type*} {m : ℕ} :
    EuclideanSpace ℝ (ιD × Fin m) ≃ₗ[ℝ] Matrix ιD (Fin m) ℝ where
  toFun W := Matrix.of fun i j ↦ W (i, j); invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  left_inv _ := (by ext ⟨_, _⟩; rfl); right_inv _ := by ext _ _; rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem eucToMat_apply {ιD : Type*} {m : ℕ} (W : EuclideanSpace ℝ (ιD × Fin m)) (i : ιD)
    (j : Fin m) : eucToMat W i j = W (i, j) := rfl
@[simp] theorem eucToMat_symm_apply {ιD : Type*} {m : ℕ} (M : Matrix ιD (Fin m) ℝ)
    (p : ιD × Fin m) : eucToMat.symm M p = M p.1 p.2 := rfl
theorem inner_eucToMat_eq_trace {ιD : Type*} [Fintype ιD] {m : ℕ}
    (U W : EuclideanSpace ℝ (ιD × Fin m)) : ⟪U, W⟫_ℝ = ((eucToMat U)ᵀ * eucToMat W).trace := by
  rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply,
    PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
/-- Matrix nuclear norm packaged as a `Seminorm` on `EuclideanSpace ℝ (ιD × Fin m)`. -/
noncomputable def nuclearSeminorm (ιD : Type*) [Fintype ιD] (m : ℕ) :
    Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)) where
  toFun W := matNuclearNorm (eucToMat W)
  map_zero' := by rw [map_zero]; exact Matrix.nuclearNorm_zero
  add_le' A B := by rw [map_add]; exact Matrix.nuclearNorm_add_le (eucToMat A) (eucToMat B)
  neg' A := by rw [map_neg]; exact Matrix.nuclearNorm_neg (eucToMat A)
  smul' c A := by rw [map_smul, Real.norm_eq_abs]; exact Matrix.nuclearNorm_smul c (eucToMat A)
theorem nuclearSeminorm_eq_zero_iff (ιD : Type*) [Fintype ιD] (m : ℕ)
    (W : EuclideanSpace ℝ (ιD × Fin m)) : nuclearSeminorm ιD m W = 0 → W = 0 := fun h ↦
  eucToMat.injective (by simpa using (Matrix.nuclearNorm_eq_zero_iff).mp h)
section L2OpHelper
open scoped Matrix.Norms.L2Operator
private theorem abs_trace_transpose_mul_le_matOp {ιD : Type*} [Fintype ιD] {m : ℕ}
    (U W : Matrix ιD (Fin m) ℝ) : |(Uᵀ * W).trace| ≤ matOpNorm U * matNuclearNorm W :=
  matOpNorm_def U ▸ Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm U W
end L2OpHelper
/-- Dual norm of the matrix nuclear norm is `matOpNorm`. -/
theorem dualSeminorm_nuclearSeminorm_eq_matOpNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (U : EuclideanSpace ℝ (ιD × Fin m)) :
    dualSeminorm (nuclearSeminorm ιD m) U = matOpNorm (eucToMat U) := by
  rw [dualSeminorm_def]; refine le_antisymm (Real.sSup_le ?_ (matOpNorm_nonneg _))
    (matOpNorm_le_of_mulVec_bound (dualSeminorm_nonneg _ U) fun x ↦ ?_)
  · rintro _ ⟨W, hW, rfl⟩; rw [inner_eucToMat_eq_trace]
    exact (le_abs_self _).trans ((abs_trace_transpose_mul_le_matOp _ _).trans
      (mul_le_of_le_one_right (matOpNorm_nonneg _) (hW : matNuclearNorm (eucToMat W) ≤ 1)))
  · set y : ιD → ℝ := (eucToMat U) *ᵥ x
    by_cases hx : vecTwoNorm x = 0; · simp [y, vecTwoNorm_eq_zero_iff.mp hx]
    by_cases hy : vecTwoNorm y = 0
    · rw [hy]; exact mul_nonneg (dualSeminorm_nonneg _ U) (vecTwoNorm_nonneg x)
    have hx_pos := lt_of_le_of_ne (vecTwoNorm_nonneg x) (Ne.symm hx)
    have hy_pos := lt_of_le_of_ne (vecTwoNorm_nonneg y) (Ne.symm hy)
    let Wmat := Matrix.vecMulVec ((vecTwoNorm y)⁻¹ • y) ((vecTwoNorm x)⁻¹ • x)
    have hW : nuclearSeminorm ιD m (eucToMat.symm Wmat) ≤ 1 := by
      change Matrix.nuclearNorm (eucToMat (eucToMat.symm Wmat)) ≤ 1
      simp [Wmat, Matrix.nuclearNorm_vecMulVec, ← vecTwoNorm_def, abs_of_pos hy_pos,
        abs_of_pos hx_pos, hy, hx]
    have htr : ⟪U, eucToMat.symm Wmat⟫_ℝ = vecTwoNorm y / vecTwoNorm x := by
      rw [inner_eucToMat_eq_trace, eucToMat.apply_symm_apply,
        ← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
      have hsum : ∀ i, ∑ j : Fin m, eucToMat U i j * Wmat i j =
          (vecTwoNorm y)⁻¹ * (vecTwoNorm x)⁻¹ * (y i ^ 2) := fun i ↦ by
        rw [sq, show y i * y i = y i * ∑ j : Fin m, eucToMat U i j * x j from rfl,
          Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Wmat, Matrix.vecMulVec_apply]; ring
      simp_rw [hsum, ← Finset.mul_sum, ← vecTwoNorm_sq_eq_sum]; field_simp [hy, hx]
    exact (div_le_iff₀ hx_pos).mp (htr ▸ le_csSup (bddAbove_dualSeminorm
      (nuclearSeminorm_eq_zero_iff ιD m) U) ⟨eucToMat.symm Wmat, hW, rfl⟩)
/-- Euclidean $\ell_2$ norm packaged as a `Seminorm` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def l2Seminorm (m : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) :=
  normSeminorm ℝ (EuclideanSpace ℝ (Fin m))
theorem l2Seminorm_eq_zero_iff (m : ℕ) (α : EuclideanSpace ℝ (Fin m)) :
    l2Seminorm m α = 0 → α = 0 := fun h ↦ norm_eq_zero.mp h
/-- The Euclidean $\ell_2$ norm is self-dual. -/
theorem dualSeminorm_l2_eq_l2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : dualSeminorm (normSeminorm ℝ E) v = ‖v‖ := by
  have hle : ∀ t ∈ { t : ℝ | ∃ w : E, normSeminorm ℝ E w ≤ 1 ∧ t = ⟪v, w⟫_ℝ }, t ≤ ‖v‖ :=
    fun _ ⟨w, hw, ht⟩ ↦ ht ▸ (le_abs_self _).trans ((abs_real_inner_le_norm v w).trans
      (by simpa using mul_le_mul_of_nonneg_left hw (norm_nonneg v)))
  refine le_antisymm (dualSeminorm_def _ v ▸ Real.sSup_le hle (norm_nonneg v)) ?_
  by_cases hv : v = 0; · rw [hv, norm_zero]; exact dualSeminorm_nonneg _ _
  have hvn := norm_pos_iff.mpr hv; rw [dualSeminorm_def]
  exact le_csSup ⟨‖v‖, hle⟩ ⟨‖v‖⁻¹ • v, by simp [norm_smul, hvn.ne'],
    by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hvn.ne']⟩
theorem opRegNorm_eq_max_dualSeminorm {ιD : Type*} [Fintype ιD] {m : ℕ} (θ : JointEuc ιD m) :
    opRegNorm (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp) =
      max (dualSeminorm (nuclearSeminorm ιD m) (unpackJointW θ))
        (dualSeminorm (l2Seminorm m) (unpackJointAlpha θ)) := by
  rw [opRegNorm_apply, dualSeminorm_nuclearSeminorm_eq_matOpNorm, l2Seminorm,
    dualSeminorm_l2_eq_l2, vecTwoNorm_def, WithLp.toLp_ofLp]
theorem maxRegNorm_eq_vecInfNorm {ιD : Type*} [Fintype ιD] {m : ℕ} (θ : JointEuc ιD m) :
    maxRegNorm (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp) = vecInfNorm θ.ofLp := by
  rw [maxRegNorm_apply]; refine le_antisymm (max_le ((matMaxNorm_le_iff (vecInfNorm_nonneg _)).mpr
    fun i j ↦ abs_apply_le_vecInfNorm θ.ofLp (Sum.inl (i, j))) ((vecInfNorm_le_iff
    (vecInfNorm_nonneg _)).mpr fun j ↦ abs_apply_le_vecInfNorm θ.ofLp (Sum.inr j)))
    ((vecInfNorm_le_iff (le_max_of_le_left (matMaxNorm_nonneg _))).mpr ?_)
  rintro (p | j)
  exacts [(abs_apply_le_matMaxNorm (eucToMat (unpackJointW θ)) p.1 p.2).trans (le_max_left _ _),
    (abs_apply_le_vecInfNorm (unpackJointAlpha θ).ofLp j).trans (le_max_right _ _)]
/-- Matrix Frobenius norm packaged as a `Seminorm` on `EuclideanSpace ℝ (ιD × Fin m)`. -/
noncomputable def frobSeminorm (ιD : Type*) [Fintype ιD] (m : ℕ) :
    Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)) :=
  normSeminorm ℝ (EuclideanSpace ℝ (ιD × Fin m))
theorem frobSeminorm_apply {ιD : Type*} [Fintype ιD] {m : ℕ}
    (W : EuclideanSpace ℝ (ιD × Fin m)) : frobSeminorm ιD m W = matFrobNorm (eucToMat W) := by
  change ‖W‖ = matFrobNorm (eucToMat W)
  refine (sq_eq_sq₀ (norm_nonneg W) (matFrobNorm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, matFrobNorm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Real.norm_eq_abs, sq_abs, eucToMat_apply]
/-- Dual norm of `frobSeminorm` is `matFrobNorm` (Normalized GD with Momentum regularizer). -/
theorem dualSeminorm_frobSeminorm_eq_matFrobNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (U : EuclideanSpace ℝ (ιD × Fin m)) :
    dualSeminorm (frobSeminorm ιD m) U = matFrobNorm (eucToMat U) := by
  rw [frobSeminorm, dualSeminorm_l2_eq_l2, ← frobSeminorm_apply]; rfl
theorem frobRegNorm_eq_max_dualSeminorm {ιD : Type*} [Fintype ιD] {m : ℕ} (θ : JointEuc ιD m) :
    frobRegNorm (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp) =
      max (dualSeminorm (frobSeminorm ιD m) (unpackJointW θ))
        (dualSeminorm (l2Seminorm m) (unpackJointAlpha θ)) := by
  rw [frobRegNorm_apply, dualSeminorm_frobSeminorm_eq_matFrobNorm, l2Seminorm,
    dualSeminorm_l2_eq_l2, vecTwoNorm_def, WithLp.toLp_ofLp]
private noncomputable def l1EucSeminorm (ι : Type*) [Fintype ι] :
    Seminorm ℝ (EuclideanSpace ℝ ι) where
  toFun v := vecOneNorm v.ofLp
  map_zero' := vecOneNorm_zero
  add_le' u v := by
    simp only [vecOneNorm_def, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)
  neg' v := vecOneNorm_neg v.ofLp
  smul' c v := by rw [Real.norm_eq_abs]; exact vecOneNorm_smul c v.ofLp
private theorem l1EucSeminorm_eq_zero_iff {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    l1EucSeminorm ι v = 0 → v = 0 := fun h ↦ by
  change ∑ i : ι, |v i| = 0 at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (v i)).mp h
  ext i; exact abs_eq_zero.mp (hz i (Finset.mem_univ i))
private theorem dualSeminorm_l1EucSeminorm_eq_vecInfNorm {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℝ ι) : dualSeminorm (l1EucSeminorm ι) u = vecInfNorm u.ofLp := by
  classical
  refine le_antisymm ?_ ((vecInfNorm_le_iff (dualSeminorm_nonneg _ u)).mpr fun i ↦ ?_)
  · rw [dualSeminorm_def]; refine Real.sSup_le ?_ (vecInfNorm_nonneg u.ofLp)
    rintro _ ⟨w, hw, rfl⟩
    have hsum : ⟪u, w⟫_ℝ ≤ (∑ j : ι, |w j|) * vecInfNorm u.ofLp := by
      rw [PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      exact (le_abs_self _).trans ((abs_mul (w j) (u j)).trans_le
        (mul_le_mul_of_nonneg_left (abs_apply_le_vecInfNorm u.ofLp j) (abs_nonneg _)))
    exact hsum.trans (mul_le_of_le_one_left (vecInfNorm_nonneg u.ofLp) hw)
  · let s : ℝ := if 0 ≤ u i then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_mul : s * u i = |u i| := by
      dsimp [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    let w : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j ↦ if j = i then s else 0
    have hw : l1EucSeminorm ι w ≤ 1 := by
      change ∑ j : ι, |if j = i then s else 0| ≤ 1
      have hite : (∑ j : ι, |if j = i then s else 0|) = ∑ j : ι, if j = i then |s| else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hite, Finset.sum_ite_eq']; simp [hs_abs]
    have hin : ⟪u, w⟫_ℝ = |u i| := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hite : (∑ j : ι, w j * u j) = ∑ j : ι, if j = i then s * u j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          change (if j = i then s else 0) * u j = _; split_ifs <;> ring
      rw [hite, Finset.sum_ite_eq']; simp [hs_mul]
    exact hin ▸ le_csSup (bddAbove_dualSeminorm l1EucSeminorm_eq_zero_iff u) ⟨w, hw, rfl⟩
/-- Entrywise matrix $\ell_1$ norm `matEntryL1Norm` packaged as a `Seminorm` on
`EuclideanSpace ℝ (ιD × Fin m)`. -/
noncomputable def l1MatSeminorm (ιD : Type*) [Fintype ιD] (m : ℕ) :
    Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)) where
  toFun W := matEntryL1Norm (eucToMat W)
  map_zero' := by simp [matEntryL1Norm_def]
  add_le' A B := by
    simp only [matEntryL1Norm_def, map_add, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le _ _
  neg' A := by simp [matEntryL1Norm_def]
  smul' c A := by
    simp only [matEntryL1Norm_def, map_smul, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, Finset.mul_sum]
/-- Vector $\ell_1$ norm `vecOneNorm` packaged as a `Seminorm` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def l1VecSeminorm (m : ℕ) : Seminorm ℝ (EuclideanSpace ℝ (Fin m)) where
  toFun α := vecOneNorm α.ofLp
  map_zero' := vecOneNorm_zero
  add_le' u v := by
    simp only [vecOneNorm_def, WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)
  neg' v := vecOneNorm_neg v.ofLp
  smul' c v := by rw [Real.norm_eq_abs]; exact vecOneNorm_smul c v.ofLp
/-- Dual norm of the entrywise matrix $\ell_1$ norm is `matMaxNorm`. -/
theorem dualSeminorm_l1Mat_eq_matMaxNorm {ιD : Type*} [Fintype ιD] {m : ℕ}
    (U : EuclideanSpace ℝ (ιD × Fin m)) :
    dualSeminorm (l1MatSeminorm ιD m) U = matMaxNorm (eucToMat U) := by
  have heq : l1MatSeminorm ιD m = l1EucSeminorm (ιD × Fin m) := by
    ext W; change matEntryL1Norm (eucToMat W) = vecOneNorm W.ofLp
    rw [matEntryL1Norm_def, vecOneNorm_def, Fintype.sum_prod_type]; rfl
  rw [heq, dualSeminorm_l1EucSeminorm_eq_vecInfNorm]
  refine le_antisymm ((vecInfNorm_le_iff (matMaxNorm_nonneg _)).mpr fun p ↦
      abs_apply_le_matMaxNorm (eucToMat U) p.1 p.2)
    ((matMaxNorm_le_iff (vecInfNorm_nonneg _)).mpr fun i j ↦
      abs_apply_le_vecInfNorm U.ofLp (i, j))
/-- Dual norm of the vector $\ell_1$ norm is `vecInfNorm`. -/
theorem dualSeminorm_l1Vec_eq_vecInfNorm {m : ℕ} (α : EuclideanSpace ℝ (Fin m)) :
    dualSeminorm (l1VecSeminorm m) α = vecInfNorm α.ofLp :=
  dualSeminorm_l1EucSeminorm_eq_vecInfNorm α
/-- Joint Signum ($\ell_1$) dual regularizer equals `maxRegNorm`. -/
theorem maxRegNorm_eq_max_dualSeminorm_l1 {ιD : Type*} [Fintype ιD] {m : ℕ} (θ : JointEuc ιD m) :
    maxRegNorm (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp) =
      max (dualSeminorm (l1MatSeminorm ιD m) (unpackJointW θ))
        (dualSeminorm (l1VecSeminorm m) (unpackJointAlpha θ)) := by
  rw [maxRegNorm_apply, dualSeminorm_l1Mat_eq_matMaxNorm, dualSeminorm_l1Vec_eq_vecInfNorm]
/-! ### 2. Exact Lion-K Limit Set -/
/-- Valid Lion-`K` optimizer trajectory driven by Clarke subgradients of `f` and convex
subgradients of `K`. -/
def IsLionKTrajectory {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (K : Seminorm ℝ E) (mu lam : ℝ) (eta : ℕ → ℝ) (θ m : ℕ → E) : Prop :=
  ∀ t : ℕ, ∃ g v : E, InnerProductSpace.toDual ℝ E g ∈ VariationalAnalysis.clarkeSubdiff f (θ t) ∧
    m (t + 1) = mu • m t + g ∧ v ∈ TauCeti.subdifferential (innerBilin E) (fun z ↦ (K z : EReal))
      (m (t + 1)) ∧ θ (t + 1) = θ t - eta t • (v + lam • θ t)
/-- Limit-point set `O_{L_K}(λ)` of valid Lion-`K` trajectories minimizing `f`. -/
def lionKLimitSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (K : Seminorm ℝ E) (mu lam : ℝ) (eta : ℕ → ℝ) : Set E :=
  {θ | IsMinOn f Set.univ θ ∧ ∃ θs ms : ℕ → E,
    IsLionKTrajectory f K mu lam eta θs ms ∧ Tendsto θs atTop (𝓝 θ)}
private theorem dualSeminorm_limit_le_inv_of_updates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Seminorm ℝ E}
    (hK : ∀ x, K x = 0 → x = 0) {lam : ℝ} (hlam : 0 < lam) {eta : ℕ → ℝ}
    (hη_lo : ∃ η₀ > 0, ∀ t, η₀ ≤ eta t) (hη_hi : ∀ t, eta t < 1 / lam)
    {θs vs : ℕ → E} (hdual : ∀ t, dualSeminorm K (vs t) ≤ 1)
    (hstep : ∀ t, θs (t + 1) = θs t - eta t • (vs t + lam • θs t))
    {θ : E} (hlim : Tendsto θs atTop (𝓝 θ)) : dualSeminorm K θ ≤ 1 / lam := by
  obtain ⟨η₀, hη₀_pos, hη₀_le⟩ := hη_lo
  have h1_lt : ∀ t, 0 < 1 - lam * eta t := fun t ↦ sub_pos.mpr ((lt_div_iff₀' hlam).mp (hη_hi t))
  have hcontr : ∀ t, dualSeminorm K (θs (t + 1)) - 1 / lam ≤
      (1 - lam * eta t) * (dualSeminorm K (θs t) - 1 / lam) := fun t ↦ by
    have hη_pos := lt_of_lt_of_le hη₀_pos (hη₀_le t)
    have htri := ((show θs (t + 1) = (1 - lam * eta t) • θs t + (-eta t) • vs t by
      rw [hstep t]; module) ▸ dualSeminorm_add_le hK _ _).trans_eq (by rw [dualSeminorm_smul hK,
      dualSeminorm_smul hK, abs_of_pos (h1_lt t), abs_neg, abs_of_pos hη_pos])
    linarith [mul_le_mul_of_nonneg_left (hdual t) hη_pos.le,
      show (1 - lam * eta t) * (1 / lam) + eta t = 1 / lam by field_simp [hlam.ne']; ring]
  have hcont : Tendsto (fun t ↦ dualSeminorm K (θs t)) atTop (𝓝 (dualSeminorm K θ)) :=
    (continuous_dualSeminorm hK).continuousAt.tendsto.comp hlim
  let r : ℝ := 1 - lam * η₀
  have hr_nn : 0 ≤ r := by linarith [mul_le_mul_of_nonneg_left (hη₀_le 0) hlam.le, h1_lt 0]
  have hgeom : ∀ t : ℕ, max 0 (dualSeminorm K (θs t) - 1 / lam) ≤
      r ^ t * max 0 (dualSeminorm K (θs 0) - 1 / lam) := fun t ↦ by
    induction t with | zero => simp | succ t ih =>
      have h1 := (hcontr t).trans ((mul_le_mul_of_nonneg_left (le_max_right _ _)
        (h1_lt t).le).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (hη₀_le t) hlam.le) 1) (le_max_left _ _)))
      exact max_le (mul_nonneg (pow_nonneg hr_nn _) (le_max_left _ _))
        (h1.trans ((mul_le_mul_of_nonneg_left ih hr_nn).trans_eq (by ring)))
  linarith [le_of_tendsto_of_tendsto (hcont.sub_const (1 / lam))
    (zero_mul (max 0 (dualSeminorm K (θs 0) - 1 / lam)) ▸
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn (sub_lt_self 1
        (mul_pos hlam hη₀_pos))).mul_const _)
    (Eventually.of_forall fun t ↦ (le_max_right _ _).trans (hgeom t))]
/-- Under `0 < lam` and `0 < η₀ ≤ η_t < 1 / lam`, the Lion-`K` limit-point set
`lionKLimitSet f K mu lam eta` coincides with `regSolSet f (dualSeminorm K) lam`. -/
theorem prop_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (K : Seminorm ℝ E) (hK : ∀ x, K x = 0 → x = 0)
    (mu lam : ℝ) (hlam : 0 < lam) (eta : ℕ → ℝ) (hη_lo : ∃ η₀ > 0, ∀ t, η₀ ≤ eta t)
    (hη_hi : ∀ t, eta t < 1 / lam) :
    lionKLimitSet f K mu lam eta = regSolSet f (dualSeminorm K) lam := by
  ext θ; rw [mem_regSolSet_iff]
  refine and_congr_right fun hmin ↦ ⟨fun ⟨θs, ms, htraj, hlim⟩ ↦ ?_, fun hnorm ↦ ?_⟩
  · choose gs vs _ _ hv hstep using htraj
    exact dualSeminorm_limit_le_inv_of_updates hK hlam hη_lo hη_hi
      (fun t ↦ dualSeminorm_le_one_of_mem_subdiff K (hv t)) hstep hlim
  · have hv_mem : -(lam • θ) ∈ TauCeti.subdifferential (innerBilin E) (fun z ↦ (K z : EReal))
        0 := by
      rw [mem_subdiff_zero_iff_dualSeminorm_le_one hK, dualSeminorm_neg, dualSeminorm_smul hK,
        abs_of_pos hlam]
      exact (mul_le_mul_of_nonneg_left hnorm hlam.le).trans_eq (mul_one_div_cancel hlam.ne')
    exact ⟨fun _ ↦ θ, fun _ ↦ 0, fun _ ↦ ⟨0, -(lam • θ), (map_zero (InnerProductSpace.toDual ℝ
      E)).symm ▸ VariationalAnalysis.zero_mem_clarkeSubdiff_of_isLocalMin
      (hmin.isLocalMin Filter.univ_mem), by simp, hv_mem, by simp⟩, tendsto_const_nhds⟩
/-! ### 3. Decoupled Weight-Decay KKT Stationarity: AdamW, Lion-`K`, and Muon -/
private theorem tendsto_ema_of_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {a b : ℕ → E}
    (hrec : ∀ k, a (k + 1) = r • a k + (1 - r) • b k) {L : E} (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr₁; rw [Metric.tendsto_atTop] at hb ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hb (ε / 2) (half_pos hε); obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const ‖a N - L‖) (ε / 2)
    (half_pos hε)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N K) hn)
  have hbd : ∀ j : ℕ, ‖a (N + j) - L‖ ≤ r ^ j * ‖a N - L‖ + ε / 2 := fun j ↦ by
    induction j with | zero => simp; linarith | succ j ih =>
      rw [← Nat.add_assoc]; linarith [((show a (N + j + 1) - L = r • (a (N + j) - L) + (1 - r) •
        (b (N + j) - L) by rw [hrec (N + j)]; module) ▸ norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₀, Real.norm_of_nonneg h1r.le]),
        mul_le_mul_of_nonneg_left ih hr₀, mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm]
        using (hN (N + j) (Nat.le_add_right N j)).le) h1r.le,
        show r ^ (j + 1) * ‖a N - L‖ = r * (r ^ j * ‖a N - L‖) by ring]
  have hk_bd : r ^ k * ‖a N - L‖ < ε / 2 := by
    simpa [Real.dist_eq, abs_of_nonneg hr₀] using hK k (by omega)
  rw [dist_eq_norm]; exact (hbd k).trans_lt (by linarith)
private theorem adamW_quad_poly_nonneg {β₁ β₂ x : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂ : β₂ < 1) (hx_lo : β₁ ≤ x) (hx_hi : x ≤ 1) :
    x ^ 2 ≤ β₂ + (1 - β₂) * ((x - β₁) / (1 - β₁)) ^ 2 := by
  have h1β₁ : 0 < 1 - β₁ := by linarith
  have hident : (1 - β₁) ^ 3 * (β₂ + (1 - β₂) * ((x - β₁) / (1 - β₁)) ^ 2 - x ^ 2) =
      (1 - x) * (1 - β₁) * (2 * (β₂ - β₁) * (x - β₁) + (β₂ - β₁ ^ 2) * (1 - x)) := by
    field_simp [h1β₁.ne']; ring
  have hrhs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx_hi) h1β₁.le) (add_nonneg (mul_nonneg
    (mul_nonneg zero_le_two (sub_nonneg.mpr hβ₁₂)) (sub_nonneg.mpr hx_lo))
    (mul_nonneg (by nlinarith : 0 ≤ β₂ - β₁ ^ 2) (sub_nonneg.mpr hx_hi)))
  rw [← hident] at hrhs; linarith [nonneg_of_mul_nonneg_right hrhs (pow_pos h1β₁ 3)]
private theorem adamW_coord_limit_analysis {β₁ β₂ ε g0 L : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂)
    (hβ₂ : β₂ < 1) (hε : 0 ≤ ε) (m v g : ℕ → ℝ) (hv_nn : ∀ k, 0 ≤ v k)
    (hm : ∀ k, m (k + 1) = β₁ * m k + (1 - β₁) * g k)
    (hv : ∀ k, v (k + 1) = β₂ * v k + (1 - β₂) * g k ^ 2) (hg : Tendsto g atTop (𝓝 g0))
    (hu : Tendsto (fun k ↦ m (k + 1) / (Real.sqrt (v (k + 1)) + ε)) atTop (𝓝 L)) :
    |L| ≤ 1 ∧ ((g0 ≠ 0 ∨ 0 < ε) → L = g0 / (|g0| + ε)) := by
  have hβ₁_lt := lt_of_le_of_lt hβ₁₂ hβ₂; have hβ₂_nn := hβ₁.trans hβ₁₂
  have hm_lim := tendsto_ema_of_lt_one hβ₁ hβ₁_lt (fun k ↦ by simpa [smul_eq_mul] using hm k) hg
  have hv_lim := tendsto_ema_of_lt_one hβ₂_nn hβ₂
    (fun k ↦ by simpa [smul_eq_mul] using hv k) (hg.pow 2)
  by_cases hnz : g0 ≠ 0 ∨ 0 < ε
  · have hden : 0 < |g0| + ε := by rcases hnz with h | h <;> positivity
    have hL := tendsto_nhds_unique hu ((hm_lim.comp (tendsto_add_atTop_nat 1)).div (by
      simpa [Real.sqrt_sq_eq_abs] using ((hv_lim.comp (tendsto_add_atTop_nat 1)).sqrt).add_const ε)
      hden.ne')
    exact ⟨by rw [hL, abs_div, abs_of_pos hden, div_le_one hden]; linarith, fun _ ↦ hL⟩
  · push Not at hnz; obtain ⟨rfl, rfl⟩ : g0 = 0 ∧ ε = 0 := ⟨hnz.1, le_antisymm hnz.2 hε⟩
    simp only [ne_eq, not_true_eq_false, lt_self_iff_false, or_self, IsEmpty.forall_iff,
      add_zero, and_true] at hu ⊢
    rcases eq_or_lt_of_le hβ₂_nn with hβ₂0 | hβ₂_pos
    · refine le_of_tendsto hu.abs (Eventually.of_forall fun k ↦ ?_)
      rw [hm k, hv k, ← hβ₂0, show β₁ = 0 by linarith]; simp only [zero_mul, zero_add, sub_zero,
        one_mul, Real.sqrt_sq_eq_abs, abs_div, abs_abs]
      by_cases hgk : g k = 0 <;> [simp [hgk]; exact (div_self (abs_pos.mpr hgk).ne').le]
    · by_contra! hL_gt; let u : ℕ → ℝ := fun k ↦ m k / Real.sqrt (v k)
      have hu_lim : Tendsto u atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mp hu
      have hsqrt_gt : β₂ < Real.sqrt β₂ := (Real.lt_sqrt hβ₂_nn).mpr (by nlinarith)
      let δ : ℝ := (|L| - 1) * (Real.sqrt β₂ - β₂) / 4; have hδ_pos : 0 < δ :=
        div_pos (mul_pos (sub_pos.mpr hL_gt) (sub_pos.mpr hsqrt_gt)) (by norm_num)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hu_lim.abs.eventually (Ioi_mem_nhds hL_gt))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hu_lim δ hδ_pos; let K := max 1 (max N₁ N₂)
      have hv_pos : ∀ j ≥ N₁, 0 < v j := fun j hj ↦ lt_of_le_of_ne (hv_nn j)
        (Ne.symm fun h0 ↦ by have := hN₁ j hj; simp [u, h0] at this; linarith)
      have hmono : ∀ k ≥ K, v k < v (k + 1) := fun k hk ↦ by
        have hvk := hv_pos k (by omega); have hvk1 := hv_pos (k + 1) (by omega)
        by_contra! hle; let ρ : ℝ := Real.sqrt (v (k + 1)) / Real.sqrt (v k)
        have hsk := Real.sqrt_pos.mpr hvk; have hsk1 := Real.sqrt_pos.mpr hvk1
        have hρ_hi : ρ ≤ 1 := (div_le_one hsk).mpr (Real.sqrt_le_sqrt hle)
        have hρ_sq : ρ ^ 2 = v (k + 1) / v k := by
          rw [div_pow, Real.sq_sqrt (hv_nn _), Real.sq_sqrt (hv_nn _)]
        have hρ_lo : Real.sqrt β₂ ≤ ρ := Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [hρ_sq, le_div_iff₀ hvk]; linarith [hv k, mul_nonneg (sub_nonneg.mpr hβ₂.le)
            (sq_nonneg (g k))]⟩
        have hρ_β₁ : β₁ ≤ ρ := hβ₁₂.trans (hsqrt_gt.le.trans hρ_lo)
        have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁_lt
        have hgk : g k = ((u (k + 1) * ρ - β₁ * u k) / (1 - β₁)) * Real.sqrt (v k) := by
          have hmk : m k = u k * Real.sqrt (v k) := (div_mul_cancel₀ _ hsk.ne').symm
          have hmk1 : m (k + 1) = u (k + 1) * Real.sqrt (v (k + 1)) :=
            (div_mul_cancel₀ _ hsk1.ne').symm
          have hs1 : Real.sqrt (v (k + 1)) = ρ * Real.sqrt (v k) :=
            (div_mul_cancel₀ _ hsk.ne').symm
          have hm' := hm k; rw [hmk, hmk1, hs1] at hm'; field_simp [h1β₁.ne']; linarith
        have hρ_eq : ρ ^ 2 = β₂ + (1 - β₂) * ((u (k + 1) * ρ - β₁ * u k) / (1 - β₁)) ^ 2 := by
          rw [hρ_sq, hv k, hgk, mul_pow, Real.sq_sqrt (hv_nn k)]; field_simp [hvk.ne']
        have hs0 : |u k - L| ≤ δ := Real.dist_eq (u k) L ▸ (hN₂ k (by omega)).le
        have hs1 : |u (k + 1) - L| ≤ δ := Real.dist_eq _ L ▸ (hN₂ (k + 1) (by omega)).le
        have hprod_gt : ρ - β₁ < |u (k + 1) * ρ - β₁ * u k| := by
          have hρ0 : 0 ≤ ρ := div_nonneg hsk1.le hsk.le
          have h0 : |L| * (ρ - β₁) ≤ |u (k + 1) * ρ - β₁ * u k| +
              (β₁ * |u k - L| + |u (k + 1) - L| * ρ) := by
            rw [← abs_of_nonneg (sub_nonneg.mpr hρ_β₁), ← abs_mul, show L * (ρ - β₁) =
              (u (k + 1) * ρ - β₁ * u k) + (β₁ * (u k - L) - (u (k + 1) - L) * ρ) by ring]
            refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans_eq ?_))
            rw [abs_mul, abs_of_nonneg hβ₁, abs_mul, abs_of_nonneg hρ0]
          have h2 : 4 * δ ≤ |L| * (ρ - β₁) - (ρ - β₁) := calc
            4 * δ = (|L| - 1) * (Real.sqrt β₂ - β₂) := by dsimp [δ]; ring
            _ ≤ (|L| - 1) * (ρ - β₁) := mul_le_mul_of_nonneg_left
              (show Real.sqrt β₂ - β₂ ≤ ρ - β₁ by linarith) (sub_pos.mpr hL_gt).le
            _ = |L| * (ρ - β₁) - (ρ - β₁) := by ring
          linarith [mul_le_mul hβ₁_lt.le hs0 (abs_nonneg _) zero_le_one,
            mul_le_mul hs1 hρ_hi hρ0 hδ_pos.le]
        have hsq_lt := div_lt_div_of_pos_right (pow_lt_pow_left₀ hprod_gt (sub_nonneg.mpr hρ_β₁)
          two_ne_zero) (pow_pos h1β₁ 2); rw [sq_abs, ← div_pow, ← div_pow] at hsq_lt
        linarith [adamW_quad_poly_nonneg hβ₁ hβ₁₂ hβ₂ hρ_β₁ hρ_hi,
          add_lt_add_left (mul_lt_mul_of_pos_left hsq_lt (sub_pos.mpr hβ₂)) β₂]
      have hge_K : ∀ n : ℕ, v K ≤ v (n + K) := fun n ↦ by
        induction n with | zero => simp | succ n ih =>
          rw [show n + 1 + K = n + K + 1 by omega]; exact ih.trans (hmono (n + K) (by omega)).le
      have hle0 := ge_of_tendsto (hv_lim.comp (tendsto_add_atTop_nat K))
        (Eventually.of_forall hge_K); have := hv_pos K (by omega); norm_num at hle0; linarith
private theorem adamW_joint_coord_limit {ιD : Type*} {m : ℕ} {β₁ β₂ lam η ε : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 < η) (hε : 0 ≤ ε)
    {θ M V g : ℕ → JointEuc ιD m} (hv_nn : ∀ k j, 0 ≤ V k j)
    (hm : ∀ k j, M (k + 1) j = β₁ * M k j + (1 - β₁) * g k j)
    (hv : ∀ k j, V (k + 1) j = β₂ * V k j + (1 - β₂) * g k j ^ 2)
    (hθ : ∀ k j, θ (k + 1) j = θ k j - η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) +
      lam * θ k j)) {θ_star g_star : JointEuc ιD m} (hθ_lim : Tendsto θ atTop (𝓝 θ_star))
    (hg_lim : Tendsto g atTop (𝓝 g_star)) (j : (ιD × Fin m) ⊕ Fin m) : |-(lam * θ_star j)| ≤ 1 ∧
      ((g_star j ≠ 0 ∨ 0 < ε) → -(lam * θ_star j) = g_star j / (|g_star j| + ε)) := by
  have heq : (fun k ↦ M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε)) = fun k ↦
      (θ k j - θ (k + 1) j) / η - lam * θ k j := funext fun k ↦ by
    rw [show θ k j - θ (k + 1) j = η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) +
      lam * θ k j) by linarith [hθ k j], mul_div_cancel_left₀ _ hη.ne', add_sub_cancel_right]
  have hθj : Tendsto (fun k ↦ θ k j) atTop (𝓝 (θ_star j)) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).continuousAt.tendsto.comp hθ_lim
  refine adamW_coord_limit_analysis hβ₁ hβ₁₂ hβ₂ hε (fun k ↦ M k j) (fun k ↦ V k j)
    (fun k ↦ g k j) (fun k ↦ hv_nn k j) (fun k ↦ hm k j) (fun k ↦ hv k j)
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).continuousAt.tendsto.comp hg_lim)
    (by rw [heq]; simpa [sub_self, zero_div, zero_sub] using
      ((hθj.sub (hθj.comp (tendsto_add_atTop_nat 1))).div_const η).sub (hθj.const_mul lam))
/-- Smooth box-constrained NLP `min L(θ) s.t. 1/λ - θ_j ≥ 0, 1/λ + θ_j ≥ 0`. -/
noncomputable def adamWBoxNLP {ιD : Type*} {m : ℕ} (L : JointEuc ιD m → ℝ) (lam : ℝ) :
    Optimization.NonlinearProgram (JointEuc ιD m) Empty (((ιD × Fin m) ⊕ Fin m) × Bool) where
  obj := L; eqCon := Empty.elim
  ineqCon jb θ := if jb.2 then 1 / lam - θ jb.1 else 1 / lam + θ jb.1
theorem adamWBoxNLP_isFeasible_iff {ιD : Type*} {m : ℕ} (L : JointEuc ιD m → ℝ) (lam : ℝ)
    (θ : JointEuc ιD m) : (adamWBoxNLP L lam).IsFeasible θ ↔ ∀ j, |θ j| ≤ 1 / lam := by
  rw [(adamWBoxNLP L lam).isFeasible_iff]; simp only [adamWBoxNLP, IsEmpty.forall_iff, true_and,
    Prod.forall, Bool.forall_bool, ite_true, Bool.false_eq_true, ite_false, sub_nonneg]
  exact ⟨fun h j ↦ abs_le.mpr ⟨by linarith [(h j).1], (h j).2⟩,
    fun h j ↦ ⟨by linarith [(abs_le.mp (h j)).1], (abs_le.mp (h j)).2⟩⟩
/-- Convergent decoupled AdamW iterates (`ε ≥ 0`) satisfy `maxRegNorm (W^*, α^*) ≤ 1 / lam`. -/
theorem appxprop2_adamW_norm_le_inv_lambda {ιD : Type*} [Fintype ιD] {m : ℕ} (β₁ β₂ lam η ε : ℝ)
    (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hlam : 0 < lam) (hη : 0 < η) (hε : 0 ≤ ε)
    (θ M V g : ℕ → JointEuc ιD m) (hv_nn : ∀ k j, 0 ≤ V k j) (hm : ∀ k j, M (k + 1) j = β₁ * M k j
    + (1 - β₁) * g k j) (hv : ∀ k j, V (k + 1) j = β₂ * V k j + (1 - β₂) * g k j ^ 2)
    (hθ : ∀ k j, θ (k + 1) j = θ k j - η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) +
    lam * θ k j)) {θ_star g_star : JointEuc ιD m} (hθ_lim : Tendsto θ atTop (𝓝 θ_star))
    (hg_lim : Tendsto g atTop (𝓝 g_star)) :
    maxRegNorm (eucToMat (unpackJointW θ_star), (unpackJointAlpha θ_star).ofLp) ≤ 1 / lam := by
  rw [maxRegNorm_eq_vecInfNorm, vecInfNorm_le_iff (div_nonneg zero_le_one hlam.le)]; intro j
  have hc := (adamW_joint_coord_limit hβ₁ hβ₁₂ hβ₂ hη hε hv_nn hm hv hθ hθ_lim hg_lim j).1
  rw [abs_neg, abs_mul, abs_of_pos hlam] at hc; exact (le_div_iff₀' hlam).mpr hc
/-- For `ε > 0`, convergent decoupled AdamW iterates satisfy the coordinate fixed-point equation
`lam * θ_star j + g_star j / (|g_star j| + ε) = 0`. -/
theorem appxprop2_adamW_eps_fixedPoint {ιD : Type*} {m : ℕ} (β₁ β₂ lam η ε : ℝ) (hβ₁ : 0 ≤ β₁)
    (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hη : 0 < η) (hε : 0 < ε) (θ M V g : ℕ → JointEuc ιD m)
    (hv_nn : ∀ k j, 0 ≤ V k j) (hm : ∀ k j, M (k + 1) j = β₁ * M k j + (1 - β₁) * g k j)
    (hv : ∀ k j, V (k + 1) j = β₂ * V k j + (1 - β₂) * g k j ^ 2)
    (hθ : ∀ k j, θ (k + 1) j = θ k j - η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) +
      lam * θ k j)) {θ_star g_star : JointEuc ιD m} (hθ_lim : Tendsto θ atTop (𝓝 θ_star))
    (hg_lim : Tendsto g atTop (𝓝 g_star)) (j : (ιD × Fin m) ⊕ Fin m) :
    lam * θ_star j + g_star j / (|g_star j| + ε) = 0 := by
  linarith [(adamW_joint_coord_limit hβ₁ hβ₁₂ hβ₂ hη hε.le hv_nn hm hv hθ hθ_lim hg_lim j).2
    (Or.inr hε)]
/-- Convergent iterates of decoupled AdamW (`ε = 0`) satisfy KKT stationarity for
`adamWBoxNLP L lam` (`‖θ‖_∞ ≤ 1 / lam`). -/
theorem appxprop2_adamW_kkt_of_eps_zero {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ)
    (β₁ β₂ lam η ε : ℝ) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1) (hlam : 0 < lam)
    (hη : 0 < η) (hε : ε = 0) (θ M V g : ℕ → JointEuc ιD m) (hv_nn : ∀ k j, 0 ≤ V k j)
    (hm : ∀ k j, M (k + 1) j = β₁ * M k j + (1 - β₁) * g k j) (hv : ∀ k j, V (k + 1) j = β₂ *
    V k j + (1 - β₂) * g k j ^ 2) (hθ : ∀ k j, θ (k + 1) j = θ k j - η * (M (k + 1) j /
    (Real.sqrt (V (k + 1) j) + ε) + lam * θ k j)) {θ_star : JointEuc ιD m}
    {g_star : StrongDual ℝ (JointEuc ιD m)} (hθ_lim : Tendsto θ atTop (𝓝 θ_star))
    (hL : HasFDerivAt L g_star θ_star) (hg_lim : Tendsto g atTop
    (𝓝 ((InnerProductSpace.toDual ℝ (JointEuc ιD m)).symm g_star))) : ∃ lamMult :
    (((ιD × Fin m) ⊕ Fin m) × Bool) → ℝ, (adamWBoxNLP L lam).IsKKTPoint θ_star Empty.elim
      lamMult := by
  subst hε; let gVec := (InnerProductSpace.toDual ℝ (JointEuc ιD m)).symm g_star
  have hcoord : ∀ j, |-(lam * θ_star j)| ≤ 1 ∧ (gVec j ≠ 0 → -(lam * θ_star j) = gVec j /
      |gVec j|) := fun j ↦ by
    let hc := adamW_joint_coord_limit hβ₁ hβ₁₂ hβ₂ hη le_rfl hv_nn hm hv hθ hθ_lim hg_lim j
    exact ⟨hc.1, fun hne ↦ by simpa using hc.2 (Or.inl hne)⟩
  let lamMult : (((ιD × Fin m) ⊕ Fin m) × Bool) → ℝ := fun jb ↦
    if jb.2 then if gVec jb.1 < 0 then -gVec jb.1 else 0 else if 0 < gVec jb.1 then gVec jb.1 else 0
  refine ⟨lamMult, ((adamWBoxNLP L lam).isKKTPoint_iff _ _ _).mpr
    ⟨(adamWBoxNLP_isFeasible_iff L lam θ_star).mpr fun j ↦ (le_div_iff₀' hlam).mpr (by
      have hc := (hcoord j).1; rwa [abs_neg, abs_mul, abs_of_pos hlam] at hc), ?_, ?_, ?_⟩⟩
  · rintro ⟨j, (_ | _)⟩ <;> dsimp [lamMult] <;> split_ifs <;> linarith
  · rintro ⟨j, (_ | _)⟩ <;> dsimp [adamWBoxNLP, lamMult]
    · split_ifs with hp; swap; · ring
      have h := (hcoord j).2 hp.ne'; rw [abs_of_pos hp, div_self hp.ne'] at h
      rw [show 1 / lam + θ_star j = 0 by field_simp [hlam.ne']; linarith, mul_zero]
    · split_ifs with hn; swap; · ring
      have h := (hcoord j).2 hn.ne; rw [abs_of_neg hn, div_neg_self hn.ne] at h
      rw [show 1 / lam - θ_star j = 0 by field_simp [hlam.ne']; linarith, mul_zero]
  · have hfd : ∀ jb : ((ιD × Fin m) ⊕ Fin m) × Bool, fderiv ℝ ((adamWBoxNLP L lam).ineqCon jb)
        θ_star = if jb.2 then -(EuclideanSpace.proj (𝕜 := ℝ) jb.1) else
        EuclideanSpace.proj (𝕜 := ℝ) jb.1 := fun ⟨j, b⟩ ↦ b.casesOn
      (((hasFDerivAt_const (1 / lam) θ_star).fun_add
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv.trans (zero_add _))
      (((hasFDerivAt_const (1 / lam) θ_star).fun_sub
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).fderiv.trans (zero_sub _))
    rw [show (adamWBoxNLP L lam).obj = L from rfl, hL.fderiv]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; ext v
    simp only [zero_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      hfd]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false, neg_apply, PiLp.proj_apply, lamMult]
    have hg_sum : g_star v = ∑ j, gVec j * v j := by
      rw [← (InnerProductSpace.toDual ℝ (JointEuc ιD m)).apply_symm_apply g_star]
      change ⟪gVec, v⟫_ℝ = _; simp [PiLp.inner_apply, mul_comm]
    rw [hg_sum]; refine sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
    rcases lt_trichotomy (gVec j) 0 with h | h | h <;> [simp [h, h.not_gt]; simp [h];
      simp [h, h.not_gt]]
private theorem continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : E → ℝ} (hL : ContDiff ℝ 1 L) :
    Continuous (gradient L) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hL.continuous_fderiv one_ne_zero)
/-- Direct `C¹`-objective formulation of `appxprop2_adamW_kkt_of_eps_zero` driven by
`gradient L (θ k)` with initial condition `0 ≤ V 0 j` (`ε = 0`). -/
theorem appxprop2_adamW_kkt_contDiff {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ)
    (hL : ContDiff ℝ 1 L) (β₁ β₂ lam η ε : ℝ) (hβ₁ : 0 ≤ β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : β₂ < 1)
    (hlam : 0 < lam) (hη : 0 < η) (hε : ε = 0) (θ M V : ℕ → JointEuc ιD m)
    (hv0 : ∀ j, 0 ≤ V 0 j)
    (hm : ∀ k j, M (k + 1) j = β₁ * M k j + (1 - β₁) * gradient L (θ k) j)
    (hv : ∀ k j, V (k + 1) j = β₂ * V k j + (1 - β₂) * gradient L (θ k) j ^ 2)
    (hθ : ∀ k j, θ (k + 1) j = θ k j - η * (M (k + 1) j / (Real.sqrt (V (k + 1) j) + ε) +
      lam * θ k j)) {θ_star : JointEuc ιD m} (hθ_lim : Tendsto θ atTop (𝓝 θ_star)) :
    ∃ lamMult : (((ιD × Fin m) ⊕ Fin m) × Bool) → ℝ,
      (adamWBoxNLP L lam).IsKKTPoint θ_star Empty.elim lamMult := by
  have hv_nn : ∀ k j, 0 ≤ V k j := fun k ↦ by
    induction k with
    | zero => exact hv0
    | succ k ih =>
      intro j; rw [hv k j]
      exact add_nonneg (mul_nonneg (hβ₁.trans hβ₁₂) (ih j))
        (mul_nonneg (sub_nonneg.mpr hβ₂.le) (sq_nonneg _))
  have hgrad := ((hL.differentiable one_ne_zero).differentiableAt (x := θ_star)).hasGradientAt
  refine appxprop2_adamW_kkt_of_eps_zero L β₁ β₂ lam η ε hβ₁ hβ₁₂ hβ₂ hlam hη hε θ M V
    (fun k ↦ gradient L (θ k)) hv_nn hm hv hθ hθ_lim (hasGradientAt_iff_hasFDerivAt.mp hgrad) ?_
  rw [(InnerProductSpace.toDual ℝ (JointEuc ιD m)).symm_apply_apply]
  exact (continuous_gradient_of_contDiff hL).continuousAt.tendsto.comp hθ_lim
/-- Subdifferential KKT condition for `min L(θ) s.t. R(θ) ≤ 1 / λ`. -/
def IsSubdiffKKT {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L R : E → ℝ) (lam : ℝ) (θ : E) : Prop :=
  R θ ≤ 1 / lam ∧ ∃ ν ≥ 0, ν * (R θ - 1 / lam) = 0 ∧ ∀ g : E, HasGradientAt L g θ →
    (-g) ∈ (ν • TauCeti.subdifferential (innerBilin E) (fun z ↦ (R z : EReal)) θ)
private theorem lionK_kkt_of_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E → ℝ) (K : Seminorm ℝ E) (hK : ∀ x, K x = 0 → x = 0)
    (mu lam η : ℝ) (hmu₀ : 0 ≤ mu) (hmu₁ : mu < 1) (hlam : 0 < lam) (hη₀ : 0 < η)
    (hη₁ : η < 1 / lam) (θ V M g : ℕ → E) (hm : ∀ k, M (k + 1) = mu • M k + g k)
    (hv : ∀ k, V (k + 1) ∈ TauCeti.subdifferential (innerBilin E) (fun z ↦ (K z : EReal))
      (M (k + 1))) (hθ : ∀ k, θ (k + 1) = θ k - η • (V (k + 1) + lam • θ k))
    {θ_star g_star : E} (hθ_lim : Tendsto θ atTop (𝓝 θ_star))
    (hL : HasGradientAt L g_star θ_star) (hg_lim : Tendsto g atTop (𝓝 g_star)) :
    IsSubdiffKKT L (dualSeminorm K) lam θ_star := by
  have hfeas := dualSeminorm_limit_le_inv_of_updates hK hlam ⟨η, hη₀, fun _ ↦ le_rfl⟩ (fun _ ↦ hη₁)
    (fun t ↦ dualSeminorm_le_one_of_mem_subdiff K (hv t)) hθ hθ_lim
  have h1mu : 0 < 1 - mu := sub_pos.mpr hmu₁
  have hV_lim : Tendsto (fun k ↦ V (k + 1)) atTop (𝓝 (-(lam • θ_star))) := by
    rw [show (fun k ↦ V (k + 1)) = fun k ↦ η⁻¹ • (θ k - θ (k + 1)) - lam • θ k from funext fun k ↦
      by rw [hθ k, sub_sub_cancel, inv_smul_smul₀ hη₀.ne', add_sub_cancel_right]]
    simpa [sub_self, smul_zero, zero_sub] using ((hθ_lim.sub (hθ_lim.comp
      (tendsto_add_atTop_nat 1))).const_smul η⁻¹).sub (hθ_lim.const_smul lam)
  have hM1_lim := (tendsto_ema_of_lt_one hmu₀ hmu₁ (a := M) (fun k ↦ by rw [hm k, smul_smul,
    mul_inv_cancel₀ h1mu.ne', one_smul]) (hg_lim.const_smul (1 - mu)⁻¹)).comp
    (tendsto_add_atTop_nat 1)
  have hinner_lim : ⟪-(lam • θ_star), (1 - mu)⁻¹ • g_star⟫_ℝ = K ((1 - mu)⁻¹ • g_star) :=
    tendsto_nhds_unique (hV_lim.inner hM1_lim) (((continuous_of_seminorm_finDim
      K).continuousAt.tendsto.comp hM1_lim).congr fun k ↦
      (norm_mem_subdiff_eq_and_inner K (hv k)).2.symm)
  rw [real_inner_smul_right, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr h1mu.le),
    mul_right_inj' (inv_pos.mpr h1mu).ne'] at hinner_lim
  have hR_eq : K g_star ≠ 0 → dualSeminorm K θ_star = 1 / lam := fun hKg ↦ le_antisymm hfeas
    ((div_le_iff₀' hlam).mpr (le_of_mul_le_mul_right (by
      have h1 := (le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hK (-θ_star) g_star)
      rw [dualSeminorm_neg] at h1
      nlinarith [hlam.le, show K g_star = lam * ⟪-θ_star, g_star⟫_ℝ by
        rw [← hinner_lim, ← smul_neg, real_inner_smul_left]])
      (lt_of_le_of_ne (apply_nonneg K g_star) (Ne.symm hKg))))
  refine ⟨hfeas, K g_star, apply_nonneg K g_star, ?_, fun g' hg' ↦ ?_⟩
  · by_cases hKg : K g_star = 0 <;> [simp [hKg]; rw [hR_eq hKg, sub_self, mul_zero]]
  · rw [(InnerProductSpace.toDual ℝ E).injective (hg'.hasFDerivAt.unique hL.hasFDerivAt)]
    by_cases hKg : K g_star = 0
    · rw [hKg, hK g_star hKg, neg_zero]
      obtain ⟨w, hw⟩ := nonempty_subdiff_dualSeminorm hK θ_star; exact ⟨w, hw, zero_smul ℝ w⟩
    · have hKg_pos : 0 < K g_star := lt_of_le_of_ne (apply_nonneg K g_star) (Ne.symm hKg)
      let y : E := (-(K g_star)⁻¹) • g_star
      refine ⟨y, ?_, by dsimp only; rw [smul_smul, mul_neg, mul_inv_cancel₀ hKg_pos.ne',
        neg_smul, one_smul]⟩
      rw [TauCeti.mem_subdifferential_coe_iff]; intro z; rw [innerBilin_apply, inner_sub_left]
      have hKy : K y = 1 := by simp [y, map_smul_eq_mul, inv_mul_cancel₀ hKg_pos.ne']
      have hθy : ⟪θ_star, y⟫_ℝ = dualSeminorm K θ_star := by
        rw [inner_neg_left, real_inner_smul_left] at hinner_lim
        rw [real_inner_smul_right, hR_eq hKg]
        field_simp [hKg_pos.ne', hlam.ne'] at hinner_lim ⊢; linarith
      linarith [((le_abs_self _).trans (abs_real_inner_le_dualSeminorm_mul hK z y)).trans_eq
        (by rw [hKy, mul_one])]
/-- Convergent iterates of blockwise Lion-`K` satisfy `IsSubdiffKKT` for the induced block-max
dual norm `max (dualSeminorm K_W) (dualSeminorm K_α) ≤ 1 / lam`. -/
theorem appxprop2_lionK_kkt {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ)
    (K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m))) (K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m)))
    (hKW : ∀ x, K_W x = 0 → x = 0) (hKα : ∀ x, K_α x = 0 → x = 0) (mu lam η : ℝ) (hmu₀ : 0 ≤ mu)
    (hmu₁ : mu < 1) (hlam : 0 < lam) (hη₀ : 0 < η) (hη₁ : η < 1 / lam)
    (W V_W M_W g_W : ℕ → EuclideanSpace ℝ (ιD × Fin m)) (α V_α M_α g_α : ℕ →
      EuclideanSpace ℝ (Fin m)) (hmW : ∀ k, M_W (k + 1) = mu • M_W k + g_W k)
    (hmα : ∀ k, M_α (k + 1) = mu • M_α k + g_α k) (hvW : ∀ k, V_W (k + 1) ∈ TauCeti.subdifferential
      (innerBilin (EuclideanSpace ℝ (ιD × Fin m))) (fun z ↦ (K_W z : EReal)) (M_W (k + 1)))
    (hvα : ∀ k, V_α (k + 1) ∈ TauCeti.subdifferential (innerBilin (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (K_α z : EReal)) (M_α (k + 1))) (hW : ∀ k, W (k + 1) = W k - η • (V_W (k + 1) +
      lam • W k)) (hα : ∀ k, α (k + 1) = α k - η • (V_α (k + 1) + lam • α k))
    {W_star : EuclideanSpace ℝ (ιD × Fin m)} {α_star : EuclideanSpace ℝ (Fin m)}
    {g_star : JointEuc ιD m} (hW_lim : Tendsto W atTop (𝓝 W_star))
    (hα_lim : Tendsto α atTop (𝓝 α_star)) (hL : HasGradientAt L g_star (packJoint W_star α_star))
    (hgW_lim : Tendsto g_W atTop (𝓝 (unpackJointW g_star))) (hgα_lim : Tendsto g_α atTop
      (𝓝 (unpackJointAlpha g_star))) : IsSubdiffKKT L (fun θ ↦ max (dualSeminorm K_W
      (unpackJointW θ)) (dualSeminorm K_α (unpackJointAlpha θ))) lam (packJoint W_star α_star) := by
  let packLM : EuclideanSpace ℝ (ιD × Fin m) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] JointEuc ιD m :=
    { toFun := fun p ↦ packJoint p.1 p.2, map_add' := fun _ _ ↦ (by ext (_ | _) <;> rfl),
      map_smul' := fun _ _ ↦ (by ext (_ | _) <;> rfl) }
  have hcont : Continuous (packLM : _ → _) := packLM.continuous_of_finiteDimensional
  have hkkt := lionK_kkt_of_tendsto L (jointSeminorm K_W K_α) (jointSeminorm_eq_zero_iff hKW hKα)
    mu lam η hmu₀ hmu₁ hlam hη₀ hη₁ (fun k ↦ packJoint (W k) (α k))
    (fun k ↦ packJoint (V_W k) (V_α k)) (fun k ↦ packJoint (M_W k) (M_α k))
    (fun k ↦ packJoint (g_W k) (g_α k)) (fun k ↦ by rw [hmW k, hmα k]; ext (_ | _) <;> rfl)
    (fun k ↦ (subdifferential_jointSeminorm_iff K_W K_α _ _ _ _).mpr ⟨hvW k, hvα k⟩)
    (fun k ↦ by rw [hW k, hα k]; ext (_ | _) <;> rfl)
    (hcont.continuousAt.tendsto.comp (hW_lim.prodMk_nhds hα_lim)) hL (packJoint_unpackJoint
      g_star ▸ hcont.continuousAt.tendsto.comp (hgW_lim.prodMk_nhds hgα_lim))
  simp_rw [← dualSeminorm_joint_eq_max hKW hKα]; exact hkkt
/-- Direct `C¹`-objective formulation of `appxprop2_lionK_kkt` driven by blockwise gradients
`unpackJointW (gradient L (packJoint (W k) (α k)))` and
`unpackJointAlpha (gradient L (packJoint (W k) (α k)))`. -/
theorem appxprop2_lionK_kkt_contDiff {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ)
    (hL : ContDiff ℝ 1 L) (K_W : Seminorm ℝ (EuclideanSpace ℝ (ιD × Fin m)))
    (K_α : Seminorm ℝ (EuclideanSpace ℝ (Fin m))) (hKW : ∀ x, K_W x = 0 → x = 0)
    (hKα : ∀ x, K_α x = 0 → x = 0) (mu lam η : ℝ) (hmu₀ : 0 ≤ mu) (hmu₁ : mu < 1)
    (hlam : 0 < lam) (hη₀ : 0 < η) (hη₁ : η < 1 / lam)
    (W V_W M_W : ℕ → EuclideanSpace ℝ (ιD × Fin m)) (α V_α M_α : ℕ → EuclideanSpace ℝ (Fin m))
    (hmW : ∀ k, M_W (k + 1) = mu • M_W k + unpackJointW (gradient L (packJoint (W k) (α k))))
    (hmα : ∀ k, M_α (k + 1) = mu • M_α k + unpackJointAlpha (gradient L (packJoint (W k) (α k))))
    (hvW : ∀ k, V_W (k + 1) ∈ TauCeti.subdifferential
      (innerBilin (EuclideanSpace ℝ (ιD × Fin m))) (fun z ↦ (K_W z : EReal)) (M_W (k + 1)))
    (hvα : ∀ k, V_α (k + 1) ∈ TauCeti.subdifferential (innerBilin (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (K_α z : EReal)) (M_α (k + 1)))
    (hW : ∀ k, W (k + 1) = W k - η • (V_W (k + 1) + lam • W k))
    (hα : ∀ k, α (k + 1) = α k - η • (V_α (k + 1) + lam • α k))
    {W_star : EuclideanSpace ℝ (ιD × Fin m)} {α_star : EuclideanSpace ℝ (Fin m)}
    (hW_lim : Tendsto W atTop (𝓝 W_star)) (hα_lim : Tendsto α atTop (𝓝 α_star)) :
    IsSubdiffKKT L (fun θ ↦ max (dualSeminorm K_W (unpackJointW θ))
      (dualSeminorm K_α (unpackJointAlpha θ))) lam (packJoint W_star α_star) := by
  let packLM : EuclideanSpace ℝ (ιD × Fin m) × EuclideanSpace ℝ (Fin m) →ₗ[ℝ] JointEuc ιD m :=
    { toFun := fun p ↦ packJoint p.1 p.2, map_add' := fun _ _ ↦ (by ext (_ | _) <;> rfl),
      map_smul' := fun _ _ ↦ (by ext (_ | _) <;> rfl) }
  have hcont_pack : Continuous (packLM : _ → _) := packLM.continuous_of_finiteDimensional
  have hθ_lim : Tendsto (fun k ↦ packJoint (W k) (α k)) atTop (𝓝 (packJoint W_star α_star)) :=
    hcont_pack.continuousAt.tendsto.comp (hW_lim.prodMk_nhds hα_lim)
  have hg_lim := (continuous_gradient_of_contDiff hL).continuousAt.tendsto.comp hθ_lim
  exact appxprop2_lionK_kkt L K_W K_α hKW hKα mu lam η hmu₀ hmu₁ hlam hη₀ hη₁ W V_W M_W
    (fun k ↦ unpackJointW (gradient L (packJoint (W k) (α k)))) α V_α M_α
    (fun k ↦ unpackJointAlpha (gradient L (packJoint (W k) (α k)))) hmW hmα hvW hvα hW hα
    hW_lim hα_lim
    (((hL.differentiable one_ne_zero).differentiableAt
      (x := packJoint W_star α_star)).hasGradientAt)
    (unpackJointW.continuous_of_finiteDimensional.continuousAt.tendsto.comp hg_lim)
    (unpackJointAlpha.continuous_of_finiteDimensional.continuousAt.tendsto.comp hg_lim)
/-- Convergent iterates of blockwise Muon satisfy `opRegNorm (W^*, α^*) ≤ 1 / lam` and
`IsSubdiffKKT` for `opRegNorm`. -/
theorem appxprop2_muon_kkt {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ) (mu lam η : ℝ)
    (hmu₀ : 0 ≤ mu) (hmu₁ : mu < 1) (hlam : 0 < lam) (hη₀ : 0 < η) (hη₁ : η < 1 / lam)
    (W V_W M_W g_W : ℕ → EuclideanSpace ℝ (ιD × Fin m)) (α V_α M_α g_α : ℕ →
      EuclideanSpace ℝ (Fin m)) (hmW : ∀ k, M_W (k + 1) = mu • M_W k + g_W k)
    (hmα : ∀ k, M_α (k + 1) = mu • M_α k + g_α k) (hvW : ∀ k, V_W (k + 1) ∈ TauCeti.subdifferential
      (innerBilin (EuclideanSpace ℝ (ιD × Fin m))) (fun z ↦ (nuclearSeminorm ιD m z : EReal))
      (M_W (k + 1))) (hvα : ∀ k, V_α (k + 1) ∈ TauCeti.subdifferential (innerBilin
      (EuclideanSpace ℝ (Fin m))) (fun z ↦ (l2Seminorm m z : EReal)) (M_α (k + 1)))
    (hW : ∀ k, W (k + 1) = W k - η • (V_W (k + 1) + lam • W k)) (hα : ∀ k, α (k + 1) = α k - η •
      (V_α (k + 1) + lam • α k)) {W_star : EuclideanSpace ℝ (ιD × Fin m)}
    {α_star : EuclideanSpace ℝ (Fin m)} {g_star : JointEuc ιD m} (hW_lim : Tendsto W atTop
      (𝓝 W_star)) (hα_lim : Tendsto α atTop (𝓝 α_star)) (hL : HasGradientAt L g_star
      (packJoint W_star α_star)) (hgW_lim : Tendsto g_W atTop (𝓝 (unpackJointW g_star)))
    (hgα_lim : Tendsto g_α atTop (𝓝 (unpackJointAlpha g_star))) :
    opRegNorm (eucToMat W_star, α_star.ofLp) ≤ 1 / lam ∧ IsSubdiffKKT L (fun θ ↦ opRegNorm
      (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp)) lam (packJoint W_star α_star) := by
  have hkkt := appxprop2_lionK_kkt L (nuclearSeminorm ιD m) (l2Seminorm m)
    (nuclearSeminorm_eq_zero_iff ιD m) (l2Seminorm_eq_zero_iff m) mu lam η hmu₀ hmu₁ hlam hη₀ hη₁
    W V_W M_W g_W α V_α M_α g_α hmW hmα hvW hvα hW hα hW_lim hα_lim hL hgW_lim hgα_lim
  simp_rw [← opRegNorm_eq_max_dualSeminorm] at hkkt; exact ⟨by simpa using hkkt.1, hkkt⟩
/-- Direct `C¹`-objective formulation of `appxprop2_muon_kkt` driven by blockwise gradients of
`L`. -/
theorem appxprop2_muon_kkt_contDiff {ιD : Type*} [Fintype ιD] {m : ℕ} (L : JointEuc ιD m → ℝ)
    (hL : ContDiff ℝ 1 L) (mu lam η : ℝ) (hmu₀ : 0 ≤ mu) (hmu₁ : mu < 1) (hlam : 0 < lam)
    (hη₀ : 0 < η) (hη₁ : η < 1 / lam)
    (W V_W M_W : ℕ → EuclideanSpace ℝ (ιD × Fin m)) (α V_α M_α : ℕ → EuclideanSpace ℝ (Fin m))
    (hmW : ∀ k, M_W (k + 1) = mu • M_W k + unpackJointW (gradient L (packJoint (W k) (α k))))
    (hmα : ∀ k, M_α (k + 1) = mu • M_α k + unpackJointAlpha (gradient L (packJoint (W k) (α k))))
    (hvW : ∀ k, V_W (k + 1) ∈ TauCeti.subdifferential
      (innerBilin (EuclideanSpace ℝ (ιD × Fin m))) (fun z ↦ (nuclearSeminorm ιD m z : EReal))
      (M_W (k + 1)))
    (hvα : ∀ k, V_α (k + 1) ∈ TauCeti.subdifferential (innerBilin (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (l2Seminorm m z : EReal)) (M_α (k + 1)))
    (hW : ∀ k, W (k + 1) = W k - η • (V_W (k + 1) + lam • W k))
    (hα : ∀ k, α (k + 1) = α k - η • (V_α (k + 1) + lam • α k))
    {W_star : EuclideanSpace ℝ (ιD × Fin m)} {α_star : EuclideanSpace ℝ (Fin m)}
    (hW_lim : Tendsto W atTop (𝓝 W_star)) (hα_lim : Tendsto α atTop (𝓝 α_star)) :
    opRegNorm (eucToMat W_star, α_star.ofLp) ≤ 1 / lam ∧ IsSubdiffKKT L (fun θ ↦ opRegNorm
      (eucToMat (unpackJointW θ), (unpackJointAlpha θ).ofLp)) lam (packJoint W_star α_star) := by
  have hkkt := appxprop2_lionK_kkt_contDiff L hL (nuclearSeminorm ιD m) (l2Seminorm m)
    (nuclearSeminorm_eq_zero_iff ιD m) (l2Seminorm_eq_zero_iff m) mu lam η hmu₀ hmu₁ hlam hη₀ hη₁
    W V_W M_W α V_α M_α hmW hmα hvW hvα hW hα hW_lim hα_lim
  simp_rw [← opRegNorm_eq_max_dualSeminorm] at hkkt; exact ⟨by simpa using hkkt.1, hkkt⟩
end Papers.arxiv_2605_09991
