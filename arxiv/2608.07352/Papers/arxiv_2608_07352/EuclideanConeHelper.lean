module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.EuclideanBallLowerBound
public import Mathlib.Order.WithBot

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Euclidean Cone Geometry and Truncated-Cone Helper (`clm:coneLBhelper`)

This module formalizes the Euclidean cone carrier `C_d^h`, the truncated-cone separation geometry,
and Claim `clm:coneLBhelper` from Section 3.2 (`sec:LB-cone`) of arXiv:2608.07352:

* `euclideanCone`, `coneGamma`, `truncatedCone`, `coneXL`, `coneXR`, `coneXO`, `coneXU`: the
  Euclidean cone $C_d^h$ ($0 < h \le \infty$), truncated cone $T_d$, and 4-point hidden gadget
  $H_{T_d} = \{x_L, x_R, x_O, x_U\}$.
* `isCompact_euclideanCone`: compactness of finite-height Euclidean cones $C_d^{h_0}$ ($h_0 \ge 0$).
* `cone_left_closer`, `cone_right_closer`, `cone_truncated_cap` and their scaled versions:
  Voronoi separation outside $T_d$ and spherical-cap containment inside $T_d$.
* `coneLBhelper_counterexample_dim_two`: public `0`-sorry counterexample showing that Claim
  `clm:coneLBhelper` fails at $d = 2$, because $\mathbb{S}^0 = \{-1, +1\}$ has only two points and
  the fair-coin $0$-query randomized algorithm guessing $(1, \pm 1)$ recovers $x_U$ with
  probability $1/2 \ge 1/10$ for every $u \in \mathbb{S}^0$ and every nearest-neighbor oracle.
* `cone_lb_helper` (Claim `clm:coneLBhelper`, sharp repair for $d \ge 3$): finding $x_U$ from
  nearest-neighbor queries in $T_d$ with probability at least $1/10$ requires
  $c_1 \exp(c_2 d)$ queries for all $d \ge 3$.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

/-! ### Cone Coordinates, Truncated Cone, and Separation Geometry -/

section ConeGeometry

/-- First (height) coordinate of `x : EuclideanSpace ℝ (Fin d)`. -/
def coneHeight {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < d then x ⟨0, h⟩ else 0

/-- Trailing `d - 1` coordinates of `x : EuclideanSpace ℝ (Fin d)`. -/
def coneTail {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d - 1)) :=
  WithLp.toLp 2 fun j : Fin (d - 1) ↦ x ⟨j.val + 1, by omega⟩

/-- Construct `(s, v) ∈ ℝ × ℝ^{d-1}` as a vector in `EuclideanSpace ℝ (Fin d)` (for `1 ≤ d`). -/
def coneVec {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if h : i.val = 0 then s else v ⟨i.val - 1, by omega⟩

@[simp]
theorem coneHeight_coneVec {d : ℕ} (hd : 1 ≤ d) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin (d - 1))) :
    coneHeight (coneVec (d := d) s v) = s := by
  have h0 : 0 < d := by omega
  simp [coneHeight, coneVec, h0]

@[simp]
theorem coneTail_coneVec {d : ℕ} (s : ℝ) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    coneTail (coneVec (d := d) s v) = v := by
  ext j
  simp [coneTail, coneVec]

theorem coneVec_coneHeight_coneTail {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    coneVec (coneHeight x) (coneTail x) = x := by
  ext i
  by_cases hi : i.val = 0
  · have h0 : 0 < d := by omega
    have hi0 : i = ⟨0, h0⟩ := Fin.ext hi
    simp [coneVec, coneHeight, h0, hi0]
  · simp only [coneVec, coneTail, hi, ↓reduceDIte, WithLp.ofLp_toLp]
    exact congrArg (fun k : Fin d ↦ x k) (Fin.ext (by dsimp; omega))

theorem coneVec_sub {d : ℕ} (s₁ s₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    coneVec (d := d) s₁ v₁ - coneVec (d := d) s₂ v₂ = coneVec (s₁ - s₂) (v₁ - v₂) := by
  ext i
  by_cases hi : i.val = 0 <;> simp [coneVec, hi]

theorem coneVec_smul {d : ℕ} (α s : ℝ) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    α • coneVec (d := d) s v = coneVec (α * s) (α • v) := by
  ext i
  by_cases hi : i.val = 0 <;> simp [coneVec, hi]

theorem coneHeight_smul {d : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coneHeight (α • x) = α * coneHeight x := by
  by_cases h : 0 < d <;> simp [coneHeight, h]

theorem coneHeight_zero {d : ℕ} : coneHeight (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  by_cases h : 0 < d <;> simp [coneHeight, h]

theorem coneTail_smul {d : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coneTail (α • x) = α • coneTail x := by
  ext j
  simp [coneTail]

theorem norm_sq_coneVec {d : ℕ} (hd : 1 ≤ d) (s : ℝ) (v : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖coneVec (d := d) s v‖ ^ 2 = s ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hd_eq : d = (d - 1) + 1 := by omega
  have hsum :
      ∑ i : Fin d, ‖(coneVec (d := d) s v) i‖ ^ 2 =
        ‖(coneVec (d := d) s v) ⟨0, by omega⟩‖ ^ 2 +
          ∑ j : Fin (d - 1), ‖(coneVec (d := d) s v) ⟨j.val + 1, by omega⟩‖ ^ 2 := by
    let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr hd_eq.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
    congr 1
  rw [hsum]
  simp only [coneVec, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp, ↓reduceDIte,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, add_tsub_cancel_right]

theorem norm_sq_coneVec_sub {d : ℕ} (hd : 1 ≤ d) (s₁ s₂ : ℝ)
    (v₁ v₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖coneVec (d := d) s₁ v₁ - coneVec (d := d) s₂ v₂‖ ^ 2 = (s₁ - s₂) ^ 2 + ‖v₁ - v₂‖ ^ 2 := by
  rw [coneVec_sub, norm_sq_coneVec hd]

theorem continuous_coneHeight {d : ℕ} : Continuous (coneHeight (d := d)) := by
  by_cases h : 0 < d
  · have : coneHeight (d := d) = fun x ↦ x ⟨0, h⟩ := by funext x; simp [coneHeight, h]
    rw [this]
    exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (⟨0, h⟩ : Fin d)
  · have : coneHeight (d := d) = fun _ ↦ (0 : ℝ) := by funext x; simp [coneHeight, h]
    rw [this]
    exact continuous_const

theorem continuous_coneTail {d : ℕ} : Continuous (coneTail (d := d)) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  exact continuous_pi fun j ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (⟨j.val + 1, by omega⟩ : Fin d)

theorem continuous_coneVec {d : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ coneVec (d := d) p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val = 0
  · simpa [hi] using continuous_fst
  · have hcomp :
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ p.2 ⟨i.val - 1, by omega⟩) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (d - 1) ↦ ℝ)
        (⟨i.val - 1, by omega⟩ : Fin (d - 1))).comp continuous_snd
    simpa [hi] using hcomp

/-- The Euclidean cone $C_d^h = \{(s, v) \in [0, h] \times \mathbb{R}^{d-1} : \|v\|_2 \le s\}$
for height `h : WithTop ℝ` ($0 < h \le \infty$). -/
def euclideanCone (d : ℕ) (h : WithTop ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ coneHeight x ∧ (coneHeight x : WithTop ℝ) ≤ h ∧ ‖coneTail x‖ ≤ coneHeight x}

theorem mem_euclideanCone {d : ℕ} {h : WithTop ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanCone d h ↔
      0 ≤ coneHeight x ∧ (coneHeight x : WithTop ℝ) ≤ h ∧ ‖coneTail x‖ ≤ coneHeight x := by
  rfl

/-- Every finite-height Euclidean cone $C_d^{h_0}$ ($h_0 \ge 0$) is compact. -/
theorem isCompact_euclideanCone {d : ℕ} {h₀ : ℝ} (hh₀ : 0 ≤ h₀) :
    IsCompact (euclideanCone d (h₀ : WithTop ℝ)) := by
  have hclosed : IsClosed (euclideanCone d (h₀ : WithTop ℝ)) := by
    have heq : euclideanCone d (h₀ : WithTop ℝ) =
        {x | (0 : ℝ) ≤ coneHeight x} ∩ {x | coneHeight x ≤ h₀} ∩
          {x | ‖coneTail x‖ ≤ coneHeight x} := by
      ext x
      simp only [euclideanCone, mem_ofPred_eq, mem_inter_iff, WithTop.coe_le_coe]
      tauto
    rw [heq]
    exact ((isClosed_le continuous_const continuous_coneHeight).inter
      (isClosed_le continuous_coneHeight continuous_const)).inter
      (isClosed_le continuous_coneTail.norm continuous_coneHeight)
  have hbdd : Bornology.IsBounded (euclideanCone d (h₀ : WithTop ℝ)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d))]
    refine ⟨Real.sqrt 2 * h₀, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hd : 1 ≤ d
    · have h1 : coneHeight x ≤ h₀ := WithTop.coe_le_coe.mp hx.2.1
      have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt 2 * h₀) ^ 2 := by
        rw [← coneVec_coneHeight_coneTail hd x, norm_sq_coneVec hd, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have htail_sq : ‖coneTail x‖ ^ 2 ≤ coneHeight x ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hx.2.2 2
        have hh_sq : coneHeight x ^ 2 ≤ h₀ ^ 2 :=
          pow_le_pow_left₀ hx.1 h1 2
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    · have hd0 : d = 0 := by omega
      subst hd0
      have : x = 0 := Subsingleton.elim _ _
      rw [this, norm_zero]
      positivity
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Truncation ratio $\gamma := 1 + \sqrt{2}$ (Section 3.2 of arXiv:2608.07352). -/
noncomputable def coneGamma : ℝ := 1 + Real.sqrt 2

theorem coneGamma_eq_one_add_sqrt_two : coneGamma = 1 + Real.sqrt 2 := by rfl

/-- Truncated cone
$T_d = \{(s, v) \in [1 - \gamma^{-1}, 1 + \gamma] \times \mathbb{R}^{d-1} : \|v\|_2 \le s\}$. -/
def truncatedCone (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 1 - coneGamma⁻¹ ≤ coneHeight x ∧ coneHeight x ≤ 1 + coneGamma ∧
    ‖coneTail x‖ ≤ coneHeight x}

theorem mem_truncatedCone {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ truncatedCone d ↔
      1 - coneGamma⁻¹ ≤ coneHeight x ∧ coneHeight x ≤ 1 + coneGamma ∧
        ‖coneTail x‖ ≤ coneHeight x := by
  rfl

/-- Left sentinel $x_L = (1 - \gamma^{-1}, 0)$ of the truncated cone gadget. -/
noncomputable def coneXL (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  coneVec (1 - coneGamma⁻¹) 0

/-- Right sentinel $x_R = (1 + \gamma, 0)$ of the truncated cone gadget. -/
noncomputable def coneXR (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  coneVec (1 + coneGamma) 0

/-- Center sentinel $x_O = (1, 0)$ of the truncated cone gadget. -/
noncomputable def coneXO (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  coneVec 1 0

/-- Hidden unit-ring point $x_U = (1, u)$ for $u \in \mathbb{S}^{d-2}$. -/
noncomputable def coneXU {d : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) : EuclideanSpace ℝ (Fin d) :=
  coneVec 1 (u : EuclideanSpace ℝ (Fin (d - 1)))

theorem coneHeight_coneXL {d : ℕ} (hd : 1 ≤ d) : coneHeight (coneXL d) = 1 - coneGamma⁻¹ := by
  exact coneHeight_coneVec hd _ _

theorem coneHeight_coneXR {d : ℕ} (hd : 1 ≤ d) : coneHeight (coneXR d) = 1 + coneGamma := by
  exact coneHeight_coneVec hd _ _

theorem coneHeight_coneXO {d : ℕ} (hd : 1 ≤ d) : coneHeight (coneXO d) = 1 := by
  exact coneHeight_coneVec hd _ _

theorem coneHeight_coneXU {d : ℕ} (hd : 1 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    coneHeight (coneXU u) = 1 := by
  exact coneHeight_coneVec hd _ _

theorem coneTail_coneXL {d : ℕ} : coneTail (coneXL d) = 0 := by exact coneTail_coneVec _ _

theorem coneTail_coneXR {d : ℕ} : coneTail (coneXR d) = 0 := by exact coneTail_coneVec _ _

theorem coneTail_coneXO {d : ℕ} : coneTail (coneXO d) = 0 := by exact coneTail_coneVec _ _

theorem coneTail_coneXU {d : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    coneTail (coneXU u) = (u : EuclideanSpace ℝ (Fin (d - 1))) := by
  exact coneTail_coneVec _ _

theorem continuous_coneXU {d : ℕ} : Continuous (coneXU (d := d)) := by
  exact continuous_coneVec.comp (continuous_const.prodMk continuous_subtype_val)

theorem coneGamma_pos : 0 < coneGamma := by
  dsimp only [coneGamma]
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem coneGamma_inv : coneGamma⁻¹ = Real.sqrt 2 - 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hprod : coneGamma * (Real.sqrt 2 - 1) = 1 := by
    dsimp only [coneGamma]; nlinarith
  exact inv_eq_of_mul_eq_one_right hprod

theorem one_sub_coneGamma_inv_pos : 0 < 1 - coneGamma⁻¹ := by
  rw [coneGamma_inv]
  have hsq : Real.sqrt 2 < 2 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 2 ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at this
  linarith

theorem coneXL_mem_truncatedCone {d : ℕ} (hd : 1 ≤ d) : coneXL d ∈ truncatedCone d := by
  refine ⟨?_, ?_, ?_⟩
  · simp [coneXL, hd]
  · simp only [coneXL, coneHeight_coneVec hd]
    rw [coneGamma_inv]; dsimp only [coneGamma]
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · simp only [coneXL, coneTail_coneVec, norm_zero, coneHeight_coneVec hd]
    exact one_sub_coneGamma_inv_pos.le

theorem coneXR_mem_truncatedCone {d : ℕ} (hd : 1 ≤ d) : coneXR d ∈ truncatedCone d := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coneXR, coneHeight_coneVec hd]
    rw [coneGamma_inv]; dsimp only [coneGamma]
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · simp [coneXR, hd]
  · simp only [coneXR, coneTail_coneVec, norm_zero, coneHeight_coneVec hd]
    linarith [coneGamma_pos]

theorem coneXO_mem_truncatedCone {d : ℕ} (hd : 1 ≤ d) : coneXO d ∈ truncatedCone d := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coneXO, coneHeight_coneVec hd]
    have : 0 < coneGamma⁻¹ := inv_pos.mpr coneGamma_pos
    linarith
  · simp only [coneXO, coneHeight_coneVec hd]
    linarith [coneGamma_pos]
  · simp [coneXO, hd]

theorem coneXU_mem_truncatedCone {d : ℕ} (hd : 1 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    coneXU u ∈ truncatedCone d := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [coneXU, coneHeight_coneVec hd]
    have : 0 < coneGamma⁻¹ := inv_pos.mpr coneGamma_pos
    linarith
  · simp only [coneXU, coneHeight_coneVec hd]
    linarith [coneGamma_pos]
  · simp only [coneXU, coneTail_coneVec, coneHeight_coneVec hd]
    exact (mem_sphere_zero_iff_norm.mp u.property).le

/-- Separation on the left gray region: any point `(s, v)` in the cone with `s < 1 - γ⁻¹` is
strictly closer to `x_L` than to `x_U`. -/
theorem cone_left_closer {d : ℕ} (hd : 1 ≤ d) {q : EuclideanSpace ℝ (Fin d)}
    (hv : ‖coneTail q‖ ≤ coneHeight q) (hs : coneHeight q < 1 - coneGamma⁻¹)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ‖q - coneXL d‖ < ‖q - coneXU u‖ := by
  have hsq_lt : ‖q - coneXL d‖ ^ 2 < ‖q - coneXU u‖ ^ 2 := by
    rw [← coneVec_coneHeight_coneTail hd q]
    dsimp only [coneXL, coneXU]
    rw [norm_sq_coneVec_sub hd, norm_sq_coneVec_sub hd, sub_zero, norm_sub_sq_real]
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin (d - 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hcs : ⟪coneTail q, (u : EuclideanSpace ℝ (Fin (d - 1)))⟫ ≤ coneHeight q := by
      have h1 := real_inner_le_norm (coneTail q) (u : EuclideanSpace ℝ (Fin (d - 1)))
      rw [hu1, mul_one] at h1
      exact h1.trans hv
    have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [coneGamma_inv] at hs ⊢
    rw [hu1, one_pow]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-- Separation on the right gray region: any point `(s, v)` in the cone with `1 + γ < s` is
strictly closer to `x_R` than to `x_U`. -/
theorem cone_right_closer {d : ℕ} (hd : 1 ≤ d) {q : EuclideanSpace ℝ (Fin d)}
    (hv : ‖coneTail q‖ ≤ coneHeight q) (hs : 1 + coneGamma < coneHeight q)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ‖q - coneXR d‖ < ‖q - coneXU u‖ := by
  have hsq_lt : ‖q - coneXR d‖ ^ 2 < ‖q - coneXU u‖ ^ 2 := by
    rw [← coneVec_coneHeight_coneTail hd q]
    dsimp only [coneXR, coneXU]
    rw [norm_sq_coneVec_sub hd, norm_sq_coneVec_sub hd, sub_zero, norm_sub_sq_real]
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin (d - 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hcs : ⟪coneTail q, (u : EuclideanSpace ℝ (Fin (d - 1)))⟫ ≤ coneHeight q := by
      have h1 := real_inner_le_norm (coneTail q) (u : EuclideanSpace ℝ (Fin (d - 1)))
      rw [hu1, mul_one] at h1
      exact h1.trans hv
    have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    dsimp only [coneGamma] at hs ⊢
    rw [hu1, one_pow]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-- Spherical-cap containment inside the truncated cone: if `q ∈ T_d` satisfies
`‖q - x_U‖ ≤ ‖q - x_O‖`, then `coneTail q ≠ 0` and
`1 / (2 * (1 + γ)) ≤ ⟪u, coneTail q⟫ / ‖coneTail q‖`. -/
theorem cone_truncated_cap {d : ℕ} (hd : 1 ≤ d) {q : EuclideanSpace ℝ (Fin d)}
    (hq : q ∈ truncatedCone d) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)
    (hle : ‖q - coneXU u‖ ≤ ‖q - coneXO d‖) :
    coneTail q ≠ 0 ∧
      1 / (2 * (1 + coneGamma)) ≤
        ⟪(u : EuclideanSpace ℝ (Fin (d - 1))), coneTail q⟫ / ‖coneTail q‖ := by
  have hsq : ‖q - coneXU u‖ ^ 2 ≤ ‖q - coneXO d‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [← coneVec_coneHeight_coneTail hd q] at hsq
  dsimp only [coneXU, coneXO] at hsq
  rw [norm_sq_coneVec_sub hd, norm_sq_coneVec_sub hd, sub_zero, norm_sub_sq_real] at hsq
  have hu1 : ‖(u : EuclideanSpace ℝ (Fin (d - 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  rw [hu1, one_pow] at hsq
  have hinner : (1 / 2 : ℝ) ≤ ⟪(u : EuclideanSpace ℝ (Fin (d - 1))), coneTail q⟫ := by
    rw [real_inner_comm]
    linarith
  have hv_pos : 0 < ‖coneTail q‖ := by
    have hcs := real_inner_le_norm (u : EuclideanSpace ℝ (Fin (d - 1))) (coneTail q)
    rw [hu1, one_mul] at hcs
    linarith
  have hv_ne : coneTail q ≠ 0 := norm_pos_iff.mp hv_pos
  refine ⟨hv_ne, ?_⟩
  have hv_le : ‖coneTail q‖ ≤ 1 + coneGamma := hq.2.2.trans hq.2.1
  have h1g_pos : 0 < 1 + coneGamma := by linarith [coneGamma_pos]
  rw [div_le_div_iff₀ (by positivity) hv_pos]
  nlinarith

/-- Scaled separation on `α • T_d` (`α > 0`). -/
theorem cone_scaled_left_closer {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {q : EuclideanSpace ℝ (Fin d)} (hv : ‖coneTail q‖ ≤ coneHeight q)
    (hs : coneHeight q < α * (1 - coneGamma⁻¹))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ‖q - α • coneXL d‖ < ‖q - α • coneXU u‖ := by
  have h1 : ‖α⁻¹ • q - coneXL d‖ < ‖α⁻¹ • q - coneXU u‖ := by
    refine cone_left_closer hd ?_ ?_ u
    · rw [coneTail_smul, coneHeight_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hα.le)
    · rw [coneHeight_smul, inv_mul_lt_iff₀ hα]
      exact hs
  have hscale : ∀ x : EuclideanSpace ℝ (Fin d), ‖q - α • x‖ = α * ‖α⁻¹ • q - x‖ := fun x ↦ by
    have : q - α • x = α • (α⁻¹ • q - x) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg hα.le]
  rw [hscale, hscale]
  exact mul_lt_mul_of_pos_left h1 hα

/-- Scaled separation on the right of `α • T_d` (`α > 0`). -/
theorem cone_scaled_right_closer {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {q : EuclideanSpace ℝ (Fin d)} (hv : ‖coneTail q‖ ≤ coneHeight q)
    (hs : α * (1 + coneGamma) < coneHeight q)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :
    ‖q - α • coneXR d‖ < ‖q - α • coneXU u‖ := by
  have h1 : ‖α⁻¹ • q - coneXR d‖ < ‖α⁻¹ • q - coneXU u‖ := by
    refine cone_right_closer hd ?_ ?_ u
    · rw [coneTail_smul, coneHeight_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hα.le)
    · rw [coneHeight_smul, lt_inv_mul_iff₀ hα]
      exact hs
  have hscale : ∀ x : EuclideanSpace ℝ (Fin d), ‖q - α • x‖ = α * ‖α⁻¹ • q - x‖ := fun x ↦ by
    have : q - α • x = α • (α⁻¹ • q - x) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg hα.le]
  rw [hscale, hscale]
  exact mul_lt_mul_of_pos_left h1 hα

/-- Scaled spherical-cap containment on `α • T_d` (`α > 0`). -/
theorem cone_scaled_cap {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {q : EuclideanSpace ℝ (Fin d)} (hv : ‖coneTail q‖ ≤ coneHeight q)
    (hlo : α * (1 - coneGamma⁻¹) ≤ coneHeight q) (hhi : coneHeight q ≤ α * (1 + coneGamma))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)
    (hle : ‖q - α • coneXU u‖ ≤ ‖q - α • coneXO d‖) :
    coneTail q ≠ 0 ∧
      1 / (2 * (1 + coneGamma)) ≤
        ⟪(u : EuclideanSpace ℝ (Fin (d - 1))), coneTail q⟫ / ‖coneTail q‖ := by
  have hq' : α⁻¹ • q ∈ truncatedCone d := by
    refine ⟨?_, ?_, ?_⟩
    · rw [coneHeight_smul, le_inv_mul_iff₀ hα]; exact hlo
    · rw [coneHeight_smul, inv_mul_le_iff₀ hα]; exact hhi
    · rw [coneTail_smul, coneHeight_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
      exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hα.le)
  have hle' : ‖α⁻¹ • q - coneXU u‖ ≤ ‖α⁻¹ • q - coneXO d‖ := by
    have hscale : ∀ x : EuclideanSpace ℝ (Fin d), ‖q - α • x‖ = α * ‖α⁻¹ • q - x‖ := fun x ↦ by
      have : q - α • x = α • (α⁻¹ • q - x) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg hα.le]
    rw [hscale, hscale] at hle
    exact le_of_mul_le_mul_left hle hα
  obtain ⟨hne', hcap'⟩ := cone_truncated_cap hd hq' u hle'
  rw [coneTail_smul] at hne' hcap'
  have hne : coneTail q ≠ 0 := fun h ↦ hne' (by simp [h])
  refine ⟨hne, ?_⟩
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
    mul_div_mul_left _ _ (inv_ne_zero hα.ne')] at hcap'
  exact hcap'

end ConeGeometry

/-! ### Claim `clm:coneLBhelper`: Counterexample at `d = 2` and Sharp Repair for `d ≥ 3` -/

section ConeLBHelper

/-- **Case-1 Counterexample to Claim `clm:coneLBhelper` at `d = 2`**:
At `d = 2`, the $(d - 2)$-sphere $\mathbb{S}^0 = \{-1, +1\} \subset \mathbb{R}^1$ has only two
points. Consequently, the fair-coin $0$-query randomized algorithm that outputs $(1, +1)$ or
$(1, -1)$ with probability $1/2$ each is measurable, makes $M = 0$ queries, and recovers $x_U$ with
probability $1/2 \ge 1/10$ for **every** $u \in \mathbb{S}^0$ and **every** nearest-neighbor oracle
on $T_2$ (which cannot satisfy $c_1 \exp(2 c_2) \le 0$ for any $c_1, c_2 > 0$). Also witnesses
existence of a valid nearest-neighbor oracle for every $u \in \mathbb{S}^0$. -/
theorem coneLBhelper_counterexample_dim_two :
    ∃ (R : RandomizedQueryAlg Bool (truncatedCone 2) (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2))),
      R.IsMeasurable ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
        ∃ o : truncatedCone 2 → EuclideanSpace ℝ (Fin 2),
          IsNearestNeighborMap (truncatedCone 2) {coneXL 2, coneXR 2, coneXO 2, coneXU u} o) ∧
      (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (o : truncatedCone 2 → EuclideanSpace ℝ (Fin 2)),
        IsNearestNeighborMap (truncatedCone 2) {coneXL 2, coneXR 2, coneXO 2, coneXU u} o →
        R.QueryBound o 0 ∧
        ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | (R.alg ω).Outputs o (coneXU u)}) ∧
      (∀ c₁ > (0 : ℝ), ∀ c₂ > (0 : ℝ), ¬ c₁ * Real.exp (c₂ * (2 : ℝ)) ≤ (0 : ℝ)) := by
  let uPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0⟩
  let uNeg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-EuclideanSpace.single 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_neg]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0⟩
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  let R : RandomizedQueryAlg Bool (truncatedCone 2) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) :=
    { prob := μ
      isProbabilityMeasure := hμ_prob
      step := fun b _ ↦ Sum.inl (if b then coneXU uPos else coneXU uNeg) }
  have hR_meas : R.IsMeasurable := by
    rw [RandomizedQueryAlg.isMeasurable_iff]
    exact (measurable_of_countable
      (fun b : Bool ↦ (Sum.inl (if b then coneXU uPos else coneXU uNeg) :
        EuclideanSpace ℝ (Fin 2) ⊕ FinSeq (truncatedCone 2)))).comp measurable_fst
  refine ⟨R, hR_meas, fun u ↦ ?_, fun u o _ ↦ ?_, fun c₁ hc₁ c₂ _ hle ↦ ?_⟩
  · classical
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![coneXL 2, coneXR 2, coneXO 2, coneXU u]
    refine ⟨fun q ↦ nearestOfFin (by omega : 0 < 4) pts q.1,
      isNearestNeighborMap_iff_norm.mpr fun q ↦ ⟨?_, fun h hh ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := nearestOfFin_mem (by omega : 0 < 4) pts q.1
      rw [← hi]
      fin_cases i <;> simp [pts]
    · simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact nearestOfFin_le (by omega) pts q.1 0
      · exact nearestOfFin_le (by omega) pts q.1 1
      · exact nearestOfFin_le (by omega) pts q.1 2
      · exact nearestOfFin_le (by omega) pts q.1 3
  · constructor
    · refine RandomizedQueryAlg.queryBound_iff.mpr fun b ↦
        AdaptiveQueryAlg.queryBound_iff.mpr fun t ↦ ?_
      have h0 : ((R.alg b).run o 0).2.2 = some (if b then coneXU uPos else coneXU uNeg) := by
        rw [AdaptiveQueryAlg.run_zero, RandomizedQueryAlg.alg_step]
      rw [AdaptiveQueryAlg.run_eq_of_isSome_le h0 (Nat.zero_le t), AdaptiveQueryAlg.run_zero,
        RandomizedQueryAlg.alg_step]
      simp [R, FinSeq.empty_fst]
    · have hu_dich : u = uPos ∨ u = uNeg := by
        have hsq : ((u : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 = 1 := by
          have h1 := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin 1))
          rw [mem_sphere_zero_iff_norm.mp u.property, one_pow, Fin.sum_univ_one,
            Real.norm_eq_abs, sq_abs] at h1
          exact h1.symm
        rcases sq_eq_one_iff.mp hsq with hpos | hneg
        · exact Or.inl (Subtype.ext (by ext i; fin_cases i; simp [uPos, hpos]))
        · exact Or.inr (Subtype.ext (by ext i; fin_cases i; simp [uNeg, hneg]))
      have hhalf_ge : ENNReal.ofReal (1 / 10 : ℝ) ≤ (1 / 2 : ℝ≥0∞) := by
        calc
          ENNReal.ofReal (1 / 10 : ℝ) ≤ ENNReal.ofReal (1 / 2 : ℝ) :=
            ENNReal.ofReal_le_ofReal (by norm_num)
          _ = (1 / 2 : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      rcases hu_dich with rfl | rfl
      · have hsub : ({true} : Set Bool) ⊆ {ω | (R.alg ω).Outputs o (coneXU uPos)} := by
          intro b hb
          rw [mem_singleton_iff] at hb
          subst hb
          exact AdaptiveQueryAlg.outputs_iff.mpr ⟨0, by
            rw [AdaptiveQueryAlg.run_zero, RandomizedQueryAlg.alg_step]; rfl⟩
        calc
          ENNReal.ofReal (1 / 10 : ℝ) ≤ (1 / 2 : ℝ≥0∞) := hhalf_ge
          _ ≤ μ {true} := by
            simp only [μ, add_apply, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem
                (mem_singleton _), Pi.one_apply, mul_one]
            exact le_self_add
          _ ≤ R.prob {ω | (R.alg ω).Outputs o (coneXU uPos)} := measure_mono hsub
      · have hsub : ({false} : Set Bool) ⊆ {ω | (R.alg ω).Outputs o (coneXU uNeg)} := by
          intro b hb
          rw [mem_singleton_iff] at hb
          subst hb
          exact AdaptiveQueryAlg.outputs_iff.mpr ⟨0, by
            rw [AdaptiveQueryAlg.run_zero, RandomizedQueryAlg.alg_step]; rfl⟩
        calc
          ENNReal.ofReal (1 / 10 : ℝ) ≤ (1 / 2 : ℝ≥0∞) := hhalf_ge
          _ ≤ μ {false} := by
            simp only [μ, add_apply, smul_apply, smul_eq_mul,
              Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem
                (mem_singleton _), Pi.one_apply, mul_one]
            exact le_add_self
          _ ≤ R.prob {ω | (R.alg ω).Outputs o (coneXU uNeg)} := measure_mono hsub
  · have hpos : 0 < c₁ * Real.exp (c₂ * (2 : ℝ)) := mul_pos hc₁ (Real.exp_pos _)
    linarith

/-- **Sharp Repair of Claim `clm:coneLBhelper` (`d ≥ 3`)**:
There exist constants `c₁, c₂ > 0` such that for every dimension `d ≥ 3`, every measurable
randomized adaptive algorithm using nearest-neighbor queries in `T_d` that finds `x_U` with
probability at least `1 / 10` in `M` queries satisfies `c₁ * exp(c₂ * d) ≤ M`. -/
theorem cone_lb_helper :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
      ∀ (d : ℕ), 3 ≤ d →
        ∀ {Ω : Type*} [MeasurableSpace Ω]
          (R : RandomizedQueryAlg Ω (truncatedCone d) (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)))
          (M : ℕ),
          R.IsMeasurable →
          (∀ (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)
            (o : truncatedCone d → EuclideanSpace ℝ (Fin d)),
            IsNearestNeighborMap (truncatedCone d)
              {coneXL d, coneXR d, coneXO d, coneXU u} o →
            R.QueryBound o M ∧
            ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | (R.alg ω).Outputs o (coneXU u)}) →
          c₁ * Real.exp (c₂ * (d : ℝ)) ≤ (M : ℝ) := by
  classical
  set τ : ℝ := 1 / (2 * (1 + coneGamma))
  have hτ0 : 0 < τ := by
    have := coneGamma_pos; dsimp only [τ]; positivity
  have hτ1 : τ < 1 := by
    have := coneGamma_pos; dsimp only [τ]
    rw [div_lt_one (by positivity)]; linarith
  have h1τ2_pos : 0 < 1 - τ ^ 2 := by nlinarith
  have h1τ2_lt1 : 1 - τ ^ 2 < 1 := by nlinarith
  set c₀ : ℝ := (1 - τ ^ 2)⁻¹
  have hc₀_gt1 : 1 < c₀ := one_lt_inv₀ h1τ2_pos |>.mpr h1τ2_lt1
  set cτ : ℝ := sphericalCapConst τ
  have hcτ_pos : 0 < cτ := sphericalCapConst_pos hτ0
  set c₁ : ℝ := 1 / (10 * cτ * c₀)
  set c₂ : ℝ := (1 / 2 : ℝ) * Real.log c₀
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := mul_pos (by norm_num) (Real.log_pos hc₀_gt1)
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun d hd Ω _ R M hR hrec ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin d)
  let E' := EuclideanSpace ℝ (Fin (d - 1))
  let K : Set E := truncatedCone d
  have _ : IsProbabilityMeasure R.prob := R.isProbabilityMeasure
  have hd1 : 1 ≤ d := by omega
  have hd' : 2 ≤ d - 1 := by omega
  have _ : Nontrivial E' := by
    have : Nontrivial (Fin (d - 1)) := Fin.nontrivial_iff_two_le.mpr hd'
    exact inferInstance
  let ν : Measure (Metric.sphere (0 : E') 1) := TauCeti.Probability.uniformSphereMeasure E'
  have _ : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hAtomless : ∀ a : Metric.sphere (0 : E') 1, ν {a} = 0 := fun a ↦
    uniformSphereMeasure_singleton_eq_zero (by rw [finrank_euclideanSpace_fin]; exact hd') a
  let fixPts : Fin 3 → E := ![coneXL d, coneXR d, coneXO d]
  let baseOracle : K → E := fun q ↦ nearestOfFin (by omega : 0 < 3) fixPts (q : E)
  let blockOf : K → Option (Fin 1) := fun _ ↦ some 0
  let Hits : Fin 1 → K → Metric.sphere (0 : E') 1 → Prop := fun _ q a ↦
    ‖(q : E) - coneXU a‖ < ‖(q : E) - baseOracle q‖
  let hitAns : Fin 1 → Metric.sphere (0 : E') 1 → E := fun _ a ↦ coneXU a
  let o : (Fin 1 → Metric.sphere (0 : E') 1) → K → E := blockOracle baseOracle blockOf Hits hitAns
  have ho_nn : ∀ u : Fin 1 → Metric.sphere (0 : E') 1,
      IsNearestNeighborMap K {coneXL d, coneXR d, coneXO d, coneXU (u 0)} (o u) := fun u ↦ by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ?_
    have hfix_sub : ∀ j : Fin 3,
        fixPts j ∈ ({coneXL d, coneXR d, coneXO d, coneXU (u 0)} : Set E) :=
      fun j ↦ by fin_cases j <;> simp [fixPts]
    by_cases hhit : Hits 0 q (u 0)
    · have hoq : o u q = coneXU (u 0) := by simp [o, blockOracle_eq, blockOf, hhit, hitAns]
      rw [hoq]
      refine ⟨by simp, fun h hh ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact hhit.le.trans (nearestOfFin_le (by omega) fixPts (q : E) 0)
      · exact hhit.le.trans (nearestOfFin_le (by omega) fixPts (q : E) 1)
      · exact hhit.le.trans (nearestOfFin_le (by omega) fixPts (q : E) 2)
      · exact le_rfl
    · have hoq : o u q = baseOracle q := by simp [o, blockOracle_eq, blockOf, hhit]
      rw [hoq]
      obtain ⟨j₀, hj₀⟩ := nearestOfFin_mem (by omega) fixPts (q : E)
      refine ⟨by change nearestOfFin _ _ _ ∈ _; rw [← hj₀]; exact hfix_sub j₀, fun h hh ↦ ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at hh
      rcases hh with rfl | rfl | rfl | rfl
      · exact nearestOfFin_le (by omega) fixPts (q : E) 0
      · exact nearestOfFin_le (by omega) fixPts (q : E) 1
      · exact nearestOfFin_le (by omega) fixPts (q : E) 2
      · exact le_of_not_gt hhit
  have hbase_meas : Measurable baseOracle :=
    (measurable_nearestOfFin (by omega) fixPts).comp measurable_subtype_coe
  have hconeXU_meas : Measurable (coneXU (d := d)) :=
    continuous_coneVec.measurable.comp (measurable_const.prodMk measurable_subtype_coe)
  have hHits_meas : ∀ i : Fin 1,
      MeasurableSet {z : K × Metric.sphere (0 : E') 1 | Hits i z.1 z.2} := fun _ ↦
    measurableSet_lt
      (((measurable_subtype_coe.comp measurable_fst).sub
        (hconeXU_meas.comp measurable_snd)).norm)
      (((measurable_subtype_coe.comp measurable_fst).sub (hbase_meas.comp measurable_fst)).norm)
  have hHit_slice_meas : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      MeasurableSet {a : Metric.sphere (0 : E') 1 | Hits i q a} := fun _ q _ ↦
    measurableSet_lt ((measurable_const.sub hconeXU_meas).norm) measurable_const
  have ho_meas : Measurable (Function.uncurry o) := by
    have hcond : MeasurableSet {z : (Fin 1 → Metric.sphere (0 : E') 1) × K | Hits 0 z.2 (z.1 0)} :=
      measurableSet_lt
        (((measurable_subtype_coe.comp measurable_snd).sub
          (hconeXU_meas.comp ((measurable_pi_apply 0).comp measurable_fst))).norm)
        (((measurable_subtype_coe.comp measurable_snd).sub (hbase_meas.comp measurable_snd)).norm)
    have heq : Function.uncurry o = fun z ↦
        if Hits 0 z.2 (z.1 0) then coneXU (z.1 0) else baseOracle z.2 := by
      funext ⟨u, q⟩
      simp [Function.uncurry, o, blockOracle_eq, blockOf, hitAns]
    rw [heq]
    exact Measurable.ite hcond
      (hconeXU_meas.comp ((measurable_pi_apply 0).comp measurable_fst))
      (hbase_meas.comp measurable_snd)
  set pCap : ℝ := cτ * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2)
  have hpCap_pos : 0 < pCap := by positivity
  have hHitProb : ∀ (i : Fin 1) (q : K), blockOf q = some i →
      ν {a : Metric.sphere (0 : E') 1 | Hits i q a} ≤ ENNReal.ofReal pCap := by
    intro _ q _
    by_cases hv0 : coneTail (q : E) = 0
    · have hemp : {a : Metric.sphere (0 : E') 1 | Hits 0 q a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, Hits, mem_empty_iff_false, iff_false, not_lt]
        have hle_O : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - coneXO d‖ :=
          nearestOfFin_le (by omega) fixPts (q : E) 2
        by_contra hlt
        push Not at hlt
        exact (cone_truncated_cap hd1 q.property a (lt_of_lt_of_le hlt hle_O).le).1 hv0
      rw [hemp, measure_empty]
      exact zero_le
    · have hsub : {a : Metric.sphere (0 : E') 1 | Hits 0 q a} ⊆
          {a : Metric.sphere (0 : E') 1 |
            τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} := by
        intro a ha
        have hle_O : ‖(q : E) - baseOracle q‖ ≤ ‖(q : E) - coneXO d‖ :=
          nearestOfFin_le (by omega) fixPts (q : E) 2
        exact (cone_truncated_cap hd1 q.property a (lt_of_lt_of_le ha hle_O).le).2
      have hcap := spherical_cap_uniform_bound hd' hτ0 hτ1.le hv0
      have hsqrt_le : Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ 1 := by
        have hd1' : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        calc
          Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr hd1')
          _ = 1 := Real.sqrt_one
      have hcap' : (ν {a : Metric.sphere (0 : E') 1 |
          τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal ≤ pCap := by
        calc
          (ν {a : Metric.sphere (0 : E') 1 |
              τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal
              ≤ cτ * Real.sqrt (1 / ((d - 1 : ℕ) : ℝ)) *
                  (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) := hcap
          _ ≤ cτ * 1 * (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) := by gcongr
          _ = pCap := by dsimp only [pCap]; ring
      calc
        ν {a : Metric.sphere (0 : E') 1 | Hits 0 q a}
            ≤ ν {a : Metric.sphere (0 : E') 1 |
                τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖} := measure_mono hsub
        _ = ENNReal.ofReal (ν {a : Metric.sphere (0 : E') 1 |
              τ ≤ ⟪(a : E'), coneTail (q : E)⟫ / ‖coneTail (q : E)‖}).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal pCap := ENNReal.ofReal_le_ofReal hcap'
  have hrec_u : ∀ u : Fin 1 → Metric.sphere (0 : E') 1,
      R.QueryBound (o u) M ∧
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R.prob {ω | (R.alg ω).Outputs (o u) (coneXU (u 0))} :=
    fun u ↦ hrec (u 0) (o u) (ho_nn u)
  -- Wrap `R` into `FinSeq`-returning `R'` (`out ↦ FinSeq.singleton out`) to reuse
  -- `measurableSet_recovery_param` and `neverHit_recovery_measure_zero` cleanly!
  let R' : RandomizedQueryAlg Ω K E (FinSeq E) :=
    { prob := R.prob
      isProbabilityMeasure := R.isProbabilityMeasure
      step := fun ω hist ↦ match R.step ω hist with
        | .inl out => Sum.inl (FinSeq.singleton out)
        | .inr batch => Sum.inr batch }
  have hR'_meas : R'.IsMeasurable := by
    have hsing : Measurable (FinSeq.singleton (α := E)) := by
      have hmk : Measurable fun f : Fin 1 → E ↦ (⟨1, f⟩ : FinSeq E) :=
        fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs 1
      exact hmk.comp (Measurable.of_eval fun _ ↦ measurable_id)
    have hmap : Measurable (Sum.map (FinSeq.singleton (α := E)) (id : FinSeq K → FinSeq K)) :=
      (measurable_inl.comp hsing).sumElim (measurable_inr.comp measurable_id)
    have heq : Function.uncurry R'.step =
        (Sum.map (FinSeq.singleton (α := E)) (id : FinSeq K → FinSeq K)) ∘
          Function.uncurry R.step := by
      funext ⟨ω, hist⟩
      dsimp only [Function.uncurry, Function.comp_apply, R']
      cases R.step ω hist <;> rfl
    rw [RandomizedQueryAlg.isMeasurable_iff, heq]
    exact hmap.comp (RandomizedQueryAlg.isMeasurable_iff.mp hR)
  have hrun_rel : ∀ ω (o' : K → E) t,
      ((R'.alg ω).run o' t).1 = ((R.alg ω).run o' t).1 ∧
      ((R'.alg ω).run o' t).2.2 = ((R.alg ω).run o' t).2.2.map FinSeq.singleton := by
    intro ω o' t
    induction t with
    | zero =>
      rw [AdaptiveQueryAlg.run_zero, AdaptiveQueryAlg.run_zero, RandomizedQueryAlg.alg_step,
        RandomizedQueryAlg.alg_step]
      dsimp only [R']
      cases R.step ω FinSeq.empty <;> simp
    | succ t ih =>
      rw [AdaptiveQueryAlg.run_succ, AdaptiveQueryAlg.run_succ]
      rcases h1 : (R.alg ω).run o' t with ⟨hist, r, res⟩
      rcases h2 : (R'.alg ω).run o' t with ⟨hist', r', res'⟩
      rw [h1, h2] at ih
      dsimp only at ih
      rcases ih with ⟨rfl, rfl⟩
      cases res with
      | some out => simp
      | none =>
        dsimp only [Option.map]
        simp only [RandomizedQueryAlg.alg_step, R']
        cases R.step ω hist' with
        | inl out => exact ⟨rfl, rfl⟩
        | inr batch =>
          dsimp only
          cases R.step ω (FinSeq.append hist' (batch.map fun q ↦ (q, o' q))) <;>
            exact ⟨rfl, rfl⟩
  have hqb' : ∀ u, R'.QueryBound (o u) M := fun u ↦
    RandomizedQueryAlg.queryBound_iff.mpr fun ω ↦ AdaptiveQueryAlg.queryBound_iff.mpr fun t ↦ by
      rw [(hrun_rel ω (o u) t).1]
      exact (AdaptiveQueryAlg.queryBound_iff.mp
        ((RandomizedQueryAlg.queryBound_iff.mp (hrec_u u).1) ω)) t
  let Hsing : (Fin 1 → Metric.sphere (0 : E') 1) → FinSeq E :=
    fun u ↦ FinSeq.singleton (coneXU (u 0))
  have hHsing_meas : Measurable Hsing := by
    have hmk : Measurable fun f : Fin 1 → E ↦ (⟨1, f⟩ : FinSeq E) :=
      fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs 1
    exact hmk.comp (Measurable.of_eval fun _ ↦ hconeXU_meas.comp (measurable_pi_apply 0))
  let S : Set (Ω × (Fin 1 → Metric.sphere (0 : E') 1)) := {z | ∃ out : FinSeq E,
    (R'.alg z.1).Outputs (o z.2) out ∧ out.toSet = (Hsing z.2).toSet}
  have hS_meas : MeasurableSet S :=
    measurableSet_recovery_param R' hR'_meas ho_meas hHsing_meas hqb'
  have hsucc_u : ∀ u : Fin 1 → Metric.sphere (0 : E') 1,
      ENNReal.ofReal (1 / 10 : ℝ) ≤ R'.prob {ω | (ω, u) ∈ S} := by
    intro u
    refine (hrec_u u).2.trans (measure_mono fun ω hω ↦ ?_)
    obtain ⟨t, ht⟩ := AdaptiveQueryAlg.outputs_iff.mp hω
    refine ⟨FinSeq.singleton (coneXU (u 0)), AdaptiveQueryAlg.outputs_iff.mpr ⟨t, ?_⟩, rfl⟩
    rw [(hrun_rel ω (o u) t).2, ht]
    rfl
  have hdet : ∀ ω : Ω,
      Measure.pi (fun _ : Fin 1 ↦ ν) {u : Fin 1 → Metric.sphere (0 : E') 1 | (ω, u) ∈ S} ≤
        ENNReal.ofReal ((M : ℝ) * pCap) := by
    intro ω
    have hstep_meas : Measurable (R'.alg ω).step := by
      rw [RandomizedQueryAlg.alg_step]
      exact (RandomizedQueryAlg.isMeasurable_iff.mp hR'_meas).comp
        (measurable_const.prodMk measurable_id)
    have hblk_meas : ∀ i : Fin 1, MeasurableSet {q : K | blockOf q = some i} := fun i ↦ by
      fin_cases i; simp [blockOf]
    have hhitAns_meas : ∀ i : Fin 1, Measurable (hitAns i) := fun _ ↦ hconeXU_meas
    obtain ⟨hHitAll_meas, hNotMem_meas⟩ :=
      measurable_hitAll_and_notMem hstep_meas hbase_meas hblk_meas hHits_meas hhitAns_meas
    let Eω := {u : Fin 1 → Metric.sphere (0 : E') 1 | (ω, u) ∈ S}
    let HitAll := {u : Fin 1 → Metric.sphere (0 : E') 1 |
      Finset.univ ⊆ simHitSet (R'.alg ω) baseOracle blockOf Hits hitAns u M initSimState}
    have hEω_meas : MeasurableSet Eω := hS_meas.preimage (measurable_const.prodMk measurable_id)
    let u₀ : Metric.sphere (0 : E') 1 :=
      ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm]
        exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (d - 1))).1 ⟨0, by omega⟩⟩
    have hHitAll_m : MeasurableSet HitAll := by
      have h := hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
      simpa only [Finset.compl_empty, mergeBlocks_empty] using h
    have hpin_inj : Function.Injective (coneXU (d := d)) := fun a₁ a₂ h ↦ by
      have ht := congrArg coneTail h
      simp only [coneXU, coneTail_coneVec] at ht
      exact Subtype.ext ht
    have hnever : Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) = 0 := by
      refine neverHit_recovery_measure_zero ν hAtomless (R'.alg ω) baseOracle blockOf Hits hitAns
        (fun _ a ↦ coneXU a) (fun _ ↦ hpin_inj) M (hEω_meas.diff hHitAll_m) ?_ (hNotMem_meas M)
      intro u ⟨huE, huNot⟩
      obtain ⟨out, hout, hset⟩ := huE
      have hqb := (RandomizedQueryAlg.queryBound_iff.mp (hqb' u)) ω
      have hfin := finalOutput_simRun_eq_some_of_outputs hqb hout
      refine ⟨⟨out, hfin, fun i ↦ ?_⟩, huNot⟩
      fin_cases i
      rw [hset]
      simp [Hsing, FinSeq.toSet_singleton]
    have hpascal := pascal_hitAll_bound ν (R'.alg ω) baseOracle blockOf Hits hitAns hpCap_pos.le
      hHit_slice_meas hHitProb hHitAll_meas M ∅ (fun _ ↦ u₀) initSimState
    simp only [Finset.compl_empty, Finset.card_empty, Nat.sub_zero, mergeBlocks_empty,
      Nat.choose_one_right, pow_one] at hpascal
    have hsub : Eω ⊆ HitAll ∪ (Eω \ HitAll) := fun u hu ↦ by
      by_cases h : u ∈ HitAll
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩
    calc
      Measure.pi (fun _ : Fin 1 ↦ ν) Eω
          ≤ Measure.pi (fun _ : Fin 1 ↦ ν) (HitAll ∪ (Eω \ HitAll)) := measure_mono hsub
      _ ≤ Measure.pi (fun _ : Fin 1 ↦ ν) HitAll +
            Measure.pi (fun _ : Fin 1 ↦ ν) (Eω \ HitAll) := measure_union_le _ _
      _ = Measure.pi (fun _ : Fin 1 ↦ ν) HitAll := by rw [hnever, add_zero]
      _ ≤ ENNReal.ofReal ((M : ℝ) * pCap) := hpascal
  have hyao := yao_lower_bound (P := R'.prob) (μ := Measure.pi fun _ : Fin 1 ↦ ν)
    hS_meas hsucc_u hdet
  have hp_le : (1 / 10 : ℝ) ≤ (M : ℝ) * pCap :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hyao
  -- Convert `pCap = cτ * (1 - τ^2)^((d-1)/2) = cτ * c₀^(-(d-1)/2)` to `c₁ * exp(c₂ * d) ≤ M`.
  have hexp_eq : Real.exp (c₂ * (d : ℝ)) = c₀ ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    congr 1
    dsimp only [c₂]; ring
  have hc₀_pos : 0 < c₀ := by linarith
  have hpow_rel : (1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) * c₀ ^ ((d : ℝ) / 2) ≤ c₀ := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
    rw [hd_sub]
    have h1 : (1 - τ ^ 2) ^ (((d : ℝ) - 1) / 2) = c₀ ^ (-(((d : ℝ) - 1) / 2)) := by
      dsimp only [c₀]
      rw [Real.inv_rpow h1τ2_pos.le, Real.rpow_neg h1τ2_pos.le, inv_inv]
    rw [h1, ← Real.rpow_add hc₀_pos]
    have hexp_half : -(((d : ℝ) - 1) / 2) + (d : ℝ) / 2 = 1 / 2 := by ring
    rw [hexp_half]
    calc
      c₀ ^ ((1 : ℝ) / 2) ≤ c₀ ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hc₀_gt1.le (by norm_num)
      _ = c₀ := Real.rpow_one c₀
  rw [hexp_eq]
  have h1 : (1 / 10 : ℝ) * c₀ ^ ((d : ℝ) / 2) ≤ (M : ℝ) * (cτ * c₀) := by
    calc
      (1 / 10 : ℝ) * c₀ ^ ((d : ℝ) / 2)
          ≤ ((M : ℝ) * pCap) * c₀ ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = (M : ℝ) * cτ * ((1 - τ ^ 2) ^ (((d - 1 : ℕ) : ℝ) / 2) * c₀ ^ ((d : ℝ) / 2)) := by
            dsimp only [pCap]; ring
      _ ≤ (M : ℝ) * cτ * c₀ := mul_le_mul_of_nonneg_left hpow_rel (by positivity)
      _ = (M : ℝ) * (cτ * c₀) := by ring
  dsimp only [c₁]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

end ConeLBHelper

end Papers.arxiv_2608_07352
