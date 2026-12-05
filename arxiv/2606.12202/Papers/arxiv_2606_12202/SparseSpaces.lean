module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 2: Sparse Metric Spaces, Sparsity Orders, and Quasi-Sparse Spaces

This module formalizes the foundational results of Section 2 (`\label{spaces}`, lines 150–383) of
William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse ends*
(`arXiv:2606.12202v1`):

* Basic properties of `sparsityDistSet` and `sparsityFunc`, and basepoint independence of
  `IsSparseAtInfinityAt`, `lowerSparsityOrder`, `upperSparsityOrder`, and `HasSparsityOrderAt`.
* Coarse embeddings, coarse equivalences, quasi-isometries, and Proposition 2.5 (`\label{qi-invar}`:
  quasi-isometry invariance of sparsity order at infinity).
* Sparse skeletons, Proposition 2.6 (`\label{qs}`: three-way equivalence characterizing
  quasi-sparse spaces), unbounded subspace permanence, and finitely sparse partitions.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

universe u

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-! ### Basic Properties of `sparsityDistSet` and `sparsityFunc` (`sparse.tex:153–162`) -/

/-- Larger exclusion radii give smaller pairwise distance sets (`sparse.tex:155–158`). -/
theorem sparsityDistSet_anti {x₀ : X} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    sparsityDistSet x₀ R₂ ⊆ sparsityDistSet x₀ R₁ := by
  intro d hd
  rw [mem_sparsityDistSet_iff] at hd ⊢
  rcases hd with ⟨x, y, hx, hy, hxy, rfl⟩
  exact ⟨x, y, fun h ↦ hx (Metric.ball_subset_ball hR h),
    fun h ↦ hy (Metric.ball_subset_ball hR h), hxy, rfl⟩

/-- The set `sparsityDistSet x₀ R` of pairwise distances is bounded below by `0`. -/
theorem bddBelow_sparsityDistSet (x₀ : X) (R : ℝ) :
    BddBelow (sparsityDistSet x₀ R) := by
  refine ⟨0, fun d hd ↦ ?_⟩
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, y, -, -, -, rfl⟩
  exact dist_nonneg

/-- The sparsity profile function $s(R)$ is always nonnegative (`sparse.tex:153–156`). -/
theorem sparsityFunc_nonneg (x₀ : X) (R : ℝ) :
    0 ≤ sparsityFunc x₀ R := by
  rw [sparsityFunc_def]
  refine Real.sInf_nonneg fun d hd ↦ ?_
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, y, -, -, -, rfl⟩
  exact dist_nonneg

/-- The sparsity profile function $s(R)$ is nondecreasing on radii where the complement of
$B(x_0, R)$ contains at least two distinct points (`sparse.tex:158`). -/
theorem sparsityFunc_mono {x₀ : X} {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂)
    (hne : (sparsityDistSet x₀ R₂).Nonempty) :
    sparsityFunc x₀ R₁ ≤ sparsityFunc x₀ R₂ := by
  rw [sparsityFunc_def, sparsityFunc_def]
  exact csInf_le_csInf (bddBelow_sparsityDistSet x₀ R₁) hne (sparsityDistSet_anti hR)

/-- Any two distinct points $x, y \notin B(x_0, R)$ have $s(R) \le d(x, y)$
(`sparse.tex:155`). -/
theorem le_dist_of_not_mem_ball {x₀ x y : X} {R : ℝ}
    (hx : x ∉ Metric.ball x₀ R) (hy : y ∉ Metric.ball x₀ R) (hxy : x ≠ y) :
    sparsityFunc x₀ R ≤ dist x y := by
  rw [sparsityFunc_def]
  exact csInf_le (bddBelow_sparsityDistSet x₀ R)
    (mem_sparsityDistSet_iff.mpr ⟨x, y, hx, hy, hxy, rfl⟩)

/-- Triangle-inequality ball inclusion $B(x_2, R) \subseteq B(x_1, R + d(x_1, x_2))$ used for
basepoint independence (`sparse.tex:161–162`). -/
theorem ball_subset_ball_add_dist (x₁ x₂ : X) (R : ℝ) :
    Metric.ball x₂ R ⊆ Metric.ball x₁ (R + dist x₁ x₂) := by
  intro x hx
  rw [Metric.mem_ball] at hx ⊢
  linarith [dist_triangle x x₂ x₁, dist_comm x₂ x₁]

/-- Inclusion of pairwise distance sets under basepoint change (`sparse.tex:161–162`). -/
theorem sparsityDistSet_add_dist_subset (x₁ x₂ : X) (R : ℝ) :
    sparsityDistSet x₁ (R + dist x₁ x₂) ⊆ sparsityDistSet x₂ R := by
  intro d hd
  rw [mem_sparsityDistSet_iff] at hd ⊢
  rcases hd with ⟨x, y, hx, hy, hxy, rfl⟩
  exact ⟨x, y, fun h ↦ hx (ball_subset_ball_add_dist x₁ x₂ R h),
    fun h ↦ hy (ball_subset_ball_add_dist x₁ x₂ R h), hxy, rfl⟩

/-- Basepoint comparison $s_{x_2}(R) \le s_{x_1}(R + d(x_1, x_2))$ (`sparse.tex:161–162`). -/
theorem sparsityFunc_le_sparsityFunc_add_dist {x₁ x₂ : X} {R : ℝ}
    (hne : (sparsityDistSet x₁ (R + dist x₁ x₂)).Nonempty) :
    sparsityFunc x₂ R ≤ sparsityFunc x₁ (R + dist x₁ x₂) := by
  rw [sparsityFunc_def, sparsityFunc_def]
  exact csInf_le_csInf (bddBelow_sparsityDistSet x₂ R) hne
    (sparsityDistSet_add_dist_subset x₁ x₂ R)

/-- Basepoint independence of `IsSparseAtInfinityAt` (`sparse.tex:160–162`). -/
theorem IsSparseAtInfinityAt.of_basepoint {x₁ : X} (h : IsSparseAtInfinityAt x₁) (x₂ : X) :
    IsSparseAtInfinityAt x₂ := by
  rw [isSparseAtInfinityAt_iff] at h ⊢
  have hne₂ : ∀ R : ℝ, (sparsityDistSet x₂ R).Nonempty := fun R ↦
    (h.1 (R + dist x₁ x₂)).mono (sparsityDistSet_add_dist_subset x₁ x₂ R)
  refine ⟨hne₂, ?_⟩
  have hle : ∀ R : ℝ, sparsityFunc x₁ (R + -dist x₂ x₁) ≤ sparsityFunc x₂ R := by
    intro R
    have hsub := sparsityFunc_le_sparsityFunc_add_dist (x₁ := x₂) (x₂ := x₁)
      (R := R + -dist x₂ x₁) (by simpa only [neg_add_cancel_right] using hne₂ R)
    simpa only [neg_add_cancel_right] using hsub
  exact tendsto_atTop_mono hle
    (h.2.comp (tendsto_atTop_add_const_right atTop (-dist x₂ x₁) tendsto_id))

/-- Basepoint invariance equivalence for `IsSparseAtInfinityAt` (`sparse.tex:160–162`). -/
theorem isSparseAtInfinityAt_iff_of_basepoint (x₁ x₂ : X) :
    IsSparseAtInfinityAt x₁ ↔ IsSparseAtInfinityAt x₂ :=
  ⟨fun h ↦ h.of_basepoint x₂, fun h ↦ h.of_basepoint x₁⟩

/-- If $X$ is sparse at infinity, it is sparse at infinity relative to every basepoint $x_0 \in X$
(`sparse.tex:160–162`). -/
theorem IsSparseAtInfinity.isSparseAtInfinityAt (h : IsSparseAtInfinity X) (x₀ : X) :
    IsSparseAtInfinityAt x₀ := by
  rw [isSparseAtInfinity_iff] at h
  rcases h with ⟨x₁, hx₁⟩
  exact hx₁.of_basepoint x₀

/-- A space sparse at infinity is nonempty. -/
theorem IsSparseAtInfinity.nonempty (h : IsSparseAtInfinity X) : Nonempty X := by
  rw [isSparseAtInfinity_iff] at h
  rcases h with ⟨x₀, -⟩
  exact ⟨x₀⟩

/-- A space sparse at infinity is unbounded (`sparse.tex:152`). -/
theorem IsSparseAtInfinity.not_boundedSpace (h : IsSparseAtInfinity X) :
    ¬BoundedSpace X := by
  intro hb
  rw [isSparseAtInfinity_iff] at h
  rcases h with ⟨x₀, hx₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hb.bounded_univ
  have hsub : (univ : Set X) ⊆ Metric.ball x₀ (R + 1) := by
    intro x _
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (hR (mem_univ x) (mem_univ x₀)) (lt_add_one R)
  rcases hx₀.1 (R + 1) with ⟨d, hd⟩
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, -, hx, -, -, -⟩
  exact hx (hsub (mem_univ x))

/-! ### Asymptotic Order Comparison and Basepoint Independence (`sparse.tex:164–174`) -/

/-- Relative to any sparse basepoint $x_0$, the logarithmic sparsity ratio
$\frac{\log s(R)}{\log R}$ is eventually nonnegative. -/
theorem IsSparseAtInfinityAt.eventually_sparsityRatio_nonneg {x₀ : X}
    (hx₀ : IsSparseAtInfinityAt x₀) :
    ∀ᶠ R in atTop, 0 ≤ sparsityRatio x₀ R := by
  rw [isSparseAtInfinityAt_iff] at hx₀
  filter_upwards [eventually_gt_atTop (1 : ℝ), hx₀.2.eventually_ge_atTop (1 : ℝ)] with R hR hs
  rw [sparsityRatio_def]
  exact div_nonneg (Real.log_nonneg hs) (Real.log_pos hR).le

/-- Asymptotic inequality on `sparsityRatio` induced by a linear-scale bound
$s_Y(R) \le C s_X(A R + B)$ (`sparse.tex:161–162, 287`). -/
private theorem eventually_sparsityRatio_le_of_sparsityFunc_le
    {x₀ : X} {y₀ : Y} (hx₀ : IsSparseAtInfinityAt x₀) (hy₀ : IsSparseAtInfinityAt y₀)
    {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hle : ∀ᶠ R in atTop, sparsityFunc y₀ R ≤ C * sparsityFunc x₀ (A * R + B))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, sparsityRatio y₀ R ≤ (1 + ε) * sparsityRatio x₀ (A * R + B) + ε := by
  rw [isSparseAtInfinityAt_iff] at hx₀ hy₀
  have hAtend : Tendsto (fun R : ℝ ↦ A * R + B) atTop atTop :=
    (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
  let M : ℝ := A + |B| + 1
  have hM1 : 1 < M := by
    dsimp [M]
    linarith [abs_nonneg B]
  have hMpos : 0 < M := zero_lt_one.trans hM1
  let K : ℝ := max (|Real.log C| / ε + 1) (|Real.log M| / ε + 1)
  filter_upwards [eventually_ge_atTop (max 2 (Real.exp K)),
    hle, hy₀.2.eventually_ge_atTop (1 : ℝ),
    hAtend.eventually (eventually_gt_atTop (1 : ℝ)),
    hAtend.eventually (hx₀.2.eventually_ge_atTop (1 : ℝ))] with R hR hfunc hy1 hAR1 hx1
  have hR2 : (2 : ℝ) ≤ R := le_of_max_le_left hR
  have hR1 : (1 : ℝ) < R := by linarith
  have hRpos : 0 < R := zero_lt_one.trans hR1
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hRexp : Real.exp K ≤ R := le_of_max_le_right hR
  have hKlog : K ≤ Real.log R := by
    calc
      K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos K) hRexp
  have hC_eps : Real.log C / Real.log R ≤ ε := by
    rw [div_le_iff₀ hlogR]
    have h1 : |Real.log C| / ε + 1 ≤ Real.log R := (le_max_left _ _).trans hKlog
    have h2 : |Real.log C| ≤ ε * Real.log R := by
      have := (div_le_iff₀ hε).mp (by linarith : |Real.log C| / ε ≤ Real.log R)
      linarith
    exact (le_abs_self (Real.log C)).trans h2
  have hM_eps : Real.log M / Real.log R ≤ ε := by
    rw [div_le_iff₀ hlogR]
    have h1 : |Real.log M| / ε + 1 ≤ Real.log R := (le_max_right _ _).trans hKlog
    have h2 : |Real.log M| ≤ ε * Real.log R := by
      have := (div_le_iff₀ hε).mp (by linarith : |Real.log M| / ε ≤ Real.log R)
      linarith
    exact (le_abs_self (Real.log M)).trans h2
  have hARpos : 0 < A * R + B := zero_lt_one.trans hAR1
  have hlogAR : 0 < Real.log (A * R + B) := Real.log_pos hAR1
  have hBR : B ≤ |B| * R :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) hR1.le)
  have hAR_le : A * R + B ≤ M * R := by
    dsimp [M]
    linarith
  have hlogAR_le : Real.log (A * R + B) ≤ Real.log M + Real.log R := by
    calc
      Real.log (A * R + B) ≤ Real.log (M * R) := Real.log_le_log hARpos hAR_le
      _ = Real.log M + Real.log R := Real.log_mul hMpos.ne' hRpos.ne'
  have hdivAR : Real.log (A * R + B) / Real.log R ≤ 1 + ε := by
    calc
      Real.log (A * R + B) / Real.log R ≤ (Real.log M + Real.log R) / Real.log R :=
        div_le_div_of_nonneg_right hlogAR_le hlogR.le
      _ = Real.log M / Real.log R + 1 := by rw [add_div, div_self hlogR.ne']
      _ ≤ 1 + ε := by linarith
  have hypos : 0 < sparsityFunc y₀ R := zero_lt_one.trans_le hy1
  have hxpos : 0 < sparsityFunc x₀ (A * R + B) := zero_lt_one.trans_le hx1
  have hlog_func :
      Real.log (sparsityFunc y₀ R) ≤
        Real.log C + Real.log (sparsityFunc x₀ (A * R + B)) := by
    calc
      Real.log (sparsityFunc y₀ R) ≤
          Real.log (C * sparsityFunc x₀ (A * R + B)) := Real.log_le_log hypos hfunc
      _ = Real.log C + Real.log (sparsityFunc x₀ (A * R + B)) :=
        Real.log_mul hC.ne' hxpos.ne'
  have hratio_nonneg : 0 ≤ sparsityRatio x₀ (A * R + B) := by
    rw [sparsityRatio_def]
    exact div_nonneg (Real.log_nonneg hx1) hlogAR.le
  have hrewrite :
      Real.log (sparsityFunc x₀ (A * R + B)) / Real.log R =
        sparsityRatio x₀ (A * R + B) * (Real.log (A * R + B) / Real.log R) := by
    rw [sparsityRatio_def, div_mul_div_cancel₀ hlogAR.ne']
  rw [sparsityRatio_def]
  calc
    Real.log (sparsityFunc y₀ R) / Real.log R
      ≤ (Real.log C + Real.log (sparsityFunc x₀ (A * R + B))) / Real.log R :=
      div_le_div_of_nonneg_right hlog_func hlogR.le
    _ = Real.log C / Real.log R +
          sparsityRatio x₀ (A * R + B) * (Real.log (A * R + B) / Real.log R) := by
      rw [add_div, hrewrite]
    _ ≤ ε + sparsityRatio x₀ (A * R + B) * (1 + ε) :=
      add_le_add hC_eps (mul_le_mul_of_nonneg_left hdivAR hratio_nonneg)
    _ = (1 + ε) * sparsityRatio x₀ (A * R + B) + ε := by ring

/-- Upper sparsity order comparison under $s_Y(R) \le C s_X(A R + B)$. -/
theorem upperSparsityOrder_le_of_sparsityFunc_le
    {x₀ : X} {y₀ : Y} (hx₀ : IsSparseAtInfinityAt x₀) (hy₀ : IsSparseAtInfinityAt y₀)
    {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hle : ∀ᶠ R in atTop, sparsityFunc y₀ R ≤ C * sparsityFunc x₀ (A * R + B)) :
    upperSparsityOrder y₀ ≤ upperSparsityOrder x₀ := by
  rw [upperSparsityOrder_def, upperSparsityOrder_def, limsup_le_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact (not_lt_bot hc).elim
  | top => exact Eventually.of_forall fun R ↦ EReal.coe_lt_top (sparsityRatio y₀ R)
  | coe r =>
    have h0x : (0 : EReal) ≤ limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop := by
      rw [← limsup_const (f := (atTop : Filter ℝ)) (b := (0 : EReal))]
      exact limsup_le_limsup (hx₀.eventually_sparsityRatio_nonneg.mono fun R hR ↦ by
        exact_mod_cast hR)
    obtain ⟨r', hr'0, hlt_r', hr'_lt⟩ :
        ∃ r' : ℝ, 0 ≤ r' ∧
          limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop < (r' : EReal) ∧ r' < r := by
      generalize hlim : limsup (fun R : ℝ ↦ (sparsityRatio x₀ R : EReal)) atTop = a at hc h0x
      induction a using EReal.rec with
      | bot => exact (not_le_of_gt EReal.bot_lt_zero h0x).elim
      | top => exact (not_top_lt hc).elim
      | coe s =>
        have hs0 : 0 ≤ s := by exact_mod_cast h0x
        have hsr : s < r := by exact_mod_cast hc
        refine ⟨(s + r) / 2, by linarith, ?_, by linarith⟩
        exact_mod_cast (by linarith : s < (s + r) / 2)
    let ε : ℝ := (r - r') / (2 * (r' + 1))
    have hε : 0 < ε := div_pos (sub_pos.mpr hr'_lt) (by linarith)
    have hAtend : Tendsto (fun R : ℝ ↦ A * R + B) atTop atTop :=
      (tendsto_id.const_mul_atTop hA).atTop_add tendsto_const_nhds
    have hlt_ev : ∀ᶠ S in atTop, sparsityRatio x₀ S < r' := by
      filter_upwards [eventually_lt_of_limsup_lt hlt_r'] with S hS
      exact_mod_cast hS
    filter_upwards [eventually_sparsityRatio_le_of_sparsityFunc_le hx₀ hy₀ hA hC hle hε,
      hAtend.eventually hlt_ev] with R hR1 hR2
    have hbound : (1 + ε) * r' + ε < r := by
      have hpos : 0 < r' + 1 := by linarith
      dsimp [ε]
      have : (r - r') / (2 * (r' + 1)) * (r' + 1) = (r - r') / 2 := by
        field_simp [hpos.ne']
      linarith
    have hR_lt : sparsityRatio y₀ R < r := by
      calc
        sparsityRatio y₀ R ≤ (1 + ε) * sparsityRatio x₀ (A * R + B) + ε := hR1
        _ < (1 + ε) * r' + ε := by nlinarith
        _ < r := hbound
    exact_mod_cast hR_lt

/-- Lower sparsity order comparison under $s_Y(R) \le C s_X(A R + B)$. -/
theorem lowerSparsityOrder_le_of_sparsityFunc_le
    {x₀ : X} {y₀ : Y} (hx₀ : IsSparseAtInfinityAt x₀) (hy₀ : IsSparseAtInfinityAt y₀)
    {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hle : ∀ᶠ R in atTop, sparsityFunc y₀ R ≤ C * sparsityFunc x₀ (A * R + B)) :
    lowerSparsityOrder y₀ ≤ lowerSparsityOrder x₀ := by
  rw [lowerSparsityOrder_def, lowerSparsityOrder_def, le_liminf_iff]
  intro c hc
  induction c using EReal.rec with
  | bot => exact Eventually.of_forall fun R ↦ EReal.bot_lt_coe (sparsityRatio x₀ R)
  | top => exact (not_top_lt hc).elim
  | coe r =>
    by_cases hr : r < 0
    · filter_upwards [hx₀.eventually_sparsityRatio_nonneg] with R hR
      have : r < sparsityRatio x₀ R := hr.trans_le hR
      exact_mod_cast this
    · push Not at hr
      obtain ⟨r', hrr', hr'_lt⟩ :
          ∃ r' : ℝ, r < r' ∧
            (r' : EReal) < liminf (fun R : ℝ ↦ (sparsityRatio y₀ R : EReal)) atTop := by
        generalize hlim : liminf (fun R : ℝ ↦ (sparsityRatio y₀ R : EReal)) atTop = a at hc
        induction a using EReal.rec with
        | bot => exact (not_lt_bot hc).elim
        | top => exact ⟨r + 1, lt_add_one r, EReal.coe_lt_top (r + 1)⟩
        | coe s =>
          have hrs : r < s := by exact_mod_cast hc
          refine ⟨(r + s) / 2, by linarith, ?_⟩
          exact_mod_cast (by linarith : (r + s) / 2 < s)
      let ε : ℝ := (r' - r) / (2 * (r + 1))
      have hε : 0 < ε := div_pos (sub_pos.mpr hrr') (by linarith)
      have hgt_ev : ∀ᶠ R in atTop, r' < sparsityRatio y₀ R := by
        filter_upwards [eventually_lt_of_lt_liminf hr'_lt] with R hR
        exact_mod_cast hR
      have hcomb : ∀ᶠ R in atTop, r < sparsityRatio x₀ (A * R + B) := by
        filter_upwards [hgt_ev,
          eventually_sparsityRatio_le_of_sparsityFunc_le hx₀ hy₀ hA hC hle hε] with R hR1 hR2
        have hpos : 0 < r + 1 := by linarith
        have hbound : (1 + ε) * r + ε < r' := by
          dsimp [ε]
          have : (r' - r) / (2 * (r + 1)) * (r + 1) = (r' - r) / 2 := by
            field_simp [hpos.ne']
          linarith
        have : (1 + ε) * r + ε < (1 + ε) * sparsityRatio x₀ (A * R + B) + ε :=
          hbound.trans (hR1.trans_le hR2)
        nlinarith
      have hInv : Tendsto (fun S : ℝ ↦ (S - B) / A) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro R₀
        refine ⟨A * R₀ + B, fun S hS ↦ ?_⟩
        rw [le_div_iff₀ hA]
        linarith
      filter_upwards [hInv.eventually hcomb] with S hS
      have hAS : A * ((S - B) / A) + B = S := by
        rw [mul_div_cancel₀ _ hA.ne', sub_add_cancel]
      rw [hAS] at hS
      exact_mod_cast hS

/-- Basepoint independence of `lowerSparsityOrder` (`sparse.tex:174`). -/
theorem lowerSparsityOrder_eq_of_isSparseAtInfinity (hX : IsSparseAtInfinity X) (x₁ x₂ : X) :
    lowerSparsityOrder x₁ = lowerSparsityOrder x₂ := by
  have hx₁ := hX.isSparseAtInfinityAt x₁
  have hx₂ := hX.isSparseAtInfinityAt x₂
  refine le_antisymm ?_ ?_
  · refine lowerSparsityOrder_le_of_sparsityFunc_le hx₂ hx₁ (A := 1) (B := dist x₂ x₁) (C := 1)
      zero_lt_one zero_lt_one ?_
    exact Eventually.of_forall fun R ↦ by
      simpa only [one_mul] using
        sparsityFunc_le_sparsityFunc_add_dist ((isSparseAtInfinityAt_iff.mp hx₂).1 _)
  · refine lowerSparsityOrder_le_of_sparsityFunc_le hx₁ hx₂ (A := 1) (B := dist x₁ x₂) (C := 1)
      zero_lt_one zero_lt_one ?_
    exact Eventually.of_forall fun R ↦ by
      simpa only [one_mul] using
        sparsityFunc_le_sparsityFunc_add_dist ((isSparseAtInfinityAt_iff.mp hx₁).1 _)

/-- Basepoint independence of `upperSparsityOrder` (`sparse.tex:174`). -/
theorem upperSparsityOrder_eq_of_isSparseAtInfinity (hX : IsSparseAtInfinity X) (x₁ x₂ : X) :
    upperSparsityOrder x₁ = upperSparsityOrder x₂ := by
  have hx₁ := hX.isSparseAtInfinityAt x₁
  have hx₂ := hX.isSparseAtInfinityAt x₂
  refine le_antisymm ?_ ?_
  · refine upperSparsityOrder_le_of_sparsityFunc_le hx₂ hx₁ (A := 1) (B := dist x₂ x₁) (C := 1)
      zero_lt_one zero_lt_one ?_
    exact Eventually.of_forall fun R ↦ by
      simpa only [one_mul] using
        sparsityFunc_le_sparsityFunc_add_dist ((isSparseAtInfinityAt_iff.mp hx₂).1 _)
  · refine upperSparsityOrder_le_of_sparsityFunc_le hx₁ hx₂ (A := 1) (B := dist x₁ x₂) (C := 1)
      zero_lt_one zero_lt_one ?_
    exact Eventually.of_forall fun R ↦ by
      simpa only [one_mul] using
        sparsityFunc_le_sparsityFunc_add_dist ((isSparseAtInfinityAt_iff.mp hx₁).1 _)

/-- If $(X, x_0)$ has sparsity order $\sigma$, then $\underline{\sigma}(X) = \sigma$
(`sparse.tex:170–172`). -/
theorem HasSparsityOrderAt.lowerSparsityOrder_eq {x₀ : X} {σ : ℝ}
    (h : HasSparsityOrderAt x₀ σ) :
    lowerSparsityOrder x₀ = (σ : EReal) := by
  rw [hasSparsityOrderAt_iff, ← EReal.tendsto_coe] at h
  rw [lowerSparsityOrder_def]
  exact h.liminf_eq

/-- If $(X, x_0)$ has sparsity order $\sigma$, then $\overline{\sigma}(X) = \sigma$
(`sparse.tex:170–172`). -/
theorem HasSparsityOrderAt.upperSparsityOrder_eq {x₀ : X} {σ : ℝ}
    (h : HasSparsityOrderAt x₀ σ) :
    upperSparsityOrder x₀ = (σ : EReal) := by
  rw [hasSparsityOrderAt_iff, ← EReal.tendsto_coe] at h
  rw [upperSparsityOrder_def]
  exact h.limsup_eq

/-- Characterization of `HasSparsityOrderAt x₀ σ` by $\underline{\sigma}(X) = \sigma$ and
$\overline{\sigma}(X) = \sigma$ (`sparse.tex:170–172`). -/
theorem hasSparsityOrderAt_iff_lower_and_upper {x₀ : X} {σ : ℝ} :
    HasSparsityOrderAt x₀ σ ↔
      lowerSparsityOrder x₀ = (σ : EReal) ∧ upperSparsityOrder x₀ = (σ : EReal) := by
  refine ⟨fun h ↦ ⟨h.lowerSparsityOrder_eq, h.upperSparsityOrder_eq⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [hasSparsityOrderAt_iff, ← EReal.tendsto_coe]
  rw [lowerSparsityOrder_def] at h1
  rw [upperSparsityOrder_def] at h2
  exact tendsto_of_liminf_eq_limsup h1 h2

/-- Basepoint independence of `HasSparsityOrderAt` (`sparse.tex:174`). -/
theorem hasSparsityOrderAt_iff_of_isSparseAtInfinity (hX : IsSparseAtInfinity X)
    (x₁ x₂ : X) (σ : ℝ) :
    HasSparsityOrderAt x₁ σ ↔ HasSparsityOrderAt x₂ σ := by
  rw [hasSparsityOrderAt_iff_lower_and_upper, hasSparsityOrderAt_iff_lower_and_upper,
    lowerSparsityOrder_eq_of_isSparseAtInfinity hX x₁ x₂,
    upperSparsityOrder_eq_of_isSparseAtInfinity hX x₁ x₂]

/-- Existence at a single basepoint suffices for `HasSparsityOrder X σ` (`sparse.tex:170–174`). -/
theorem hasSparsityOrder_iff_exists (σ : ℝ) :
    HasSparsityOrder X σ ↔ IsSparseAtInfinity X ∧ ∃ x₀ : X, HasSparsityOrderAt x₀ σ := by
  rw [hasSparsityOrder_iff]
  refine ⟨fun ⟨hX, hall⟩ ↦ ⟨hX, by obtain ⟨x₀⟩ := hX.nonempty; exact ⟨x₀, hall x₀⟩⟩,
    fun ⟨hX, ⟨x₀, hx₀⟩⟩ ↦ ⟨hX, fun x ↦
      (hasSparsityOrderAt_iff_of_isSparseAtInfinity hX x₀ x σ).mp hx₀⟩⟩

/-! ### Coarse Embeddings, Quasi-Isometries, and Proposition 2.5 (`sparse.tex:253–317`) -/

/-- Every quasi-isometric embedding is a metric coarse embedding (`sparse.tex:263–266`). -/
theorem Metric.IsQuasiIsometricEmbedding.isCoarseEmbeddingMetric
    {L C : ℝ} {φ : X → Y} (hf : _root_.Metric.IsQuasiIsometricEmbedding L C φ) :
    IsCoarseEmbeddingMetric φ := by
  rw [isCoarseEmbeddingMetric_def]
  refine ⟨fun t ↦ max 0 (L⁻¹ * t - C), fun t ↦ L * max 0 t + C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    exact max_le_max le_rfl
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hf.pos.le)) C)
  · intro a _ b _ hab
    exact add_le_add_left
      (mul_le_mul_of_nonneg_left (max_le_max (le_refl (0 : ℝ)) hab) hf.pos.le) C
  · intro t _
    exact le_max_left 0 _
  · intro t _
    exact add_nonneg (mul_nonneg hf.pos.le (le_max_left 0 t)) hf.nonneg
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨L * (b + C), fun t ht ↦ le_trans ?_ (le_max_right 0 (L⁻¹ * t - C))⟩
    have : b + C ≤ L⁻¹ * t := by
      calc
        b + C = L⁻¹ * (L * (b + C)) := by rw [inv_mul_cancel_left₀ hf.pos.ne']
        _ ≤ L⁻¹ * t := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hf.pos.le)
    linarith
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 ((b - C) / L), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_left 0 _).trans ht
    have htb : (b - C) / L ≤ t := (le_max_right 0 _).trans ht
    rw [max_eq_right ht0]
    have : b - C ≤ t * L := (div_le_iff₀ hf.pos).mp htb
    linarith
  · intro x x'
    refine ⟨max_le dist_nonneg (hf.le_dist x x'), ?_⟩
    dsimp only
    rw [max_eq_right dist_nonneg]
    exact hf.dist_le x x'

/-- Every quasi-isometry is a metric coarse equivalence (`sparse.tex:266–268`). -/
theorem Metric.IsQuasiIsometry.isCoarseEquivalenceMetric
    {L C : ℝ} {φ : X → Y} (hf : _root_.Metric.IsQuasiIsometry L C φ) :
    IsCoarseEquivalenceMetric φ := by
  rw [isCoarseEquivalenceMetric_iff]
  refine ⟨Metric.IsQuasiIsometricEmbedding.isCoarseEmbeddingMetric hf.isQuasiIsometricEmbedding,
    C, hf.isQuasiIsometricEmbedding.nonneg, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf.exists_dist_le y
  exact ⟨x, by rwa [dist_comm]⟩

/-- The image of a sparse metric space under a coarse embedding is sparse (`sparse.tex:270–272`). -/
theorem IsCoarseEmbeddingMetric.isSparseAtInfinity_range {φ : X → Y}
    (hφ : IsCoarseEmbeddingMetric φ) (hX : IsSparseAtInfinity X) :
    IsSparseAtInfinity (range φ) := by
  rw [isSparseAtInfinity_iff] at hX ⊢
  rcases hX with ⟨x₀, hx₀⟩
  rw [isSparseAtInfinityAt_iff] at hx₀
  rw [isCoarseEmbeddingMetric_def] at hφ
  rcases hφ with ⟨ρ_minus, ρ_plus, hmono_m, hmono_p, -, -, htend_m, -, hdist⟩
  let y₀ : range φ := ⟨φ x₀, mem_range_self x₀⟩
  refine ⟨y₀, ?_⟩
  rw [isSparseAtInfinityAt_iff]
  obtain ⟨r₀, hr₀⟩ := tendsto_atTop_atTop.mp htend_m 1
  let r₁ : ℝ := max 0 r₀
  have hr₁_nonneg : 0 ≤ r₁ := le_max_left 0 r₀
  have hρ_r₁ : 1 ≤ ρ_minus r₁ := hr₀ r₁ (le_max_right 0 r₀)
  have hne : ∀ R : ℝ, (sparsityDistSet y₀ R).Nonempty := by
    intro R
    obtain ⟨R_m, hR_m⟩ := tendsto_atTop_atTop.mp htend_m (max R 1)
    obtain ⟨R_s, hR_s⟩ := tendsto_atTop_atTop.mp hx₀.2 r₁
    let R' : ℝ := max 0 (max R_m R_s)
    have hR'0 : 0 ≤ R' := le_max_left 0 _
    have hR'm : R_m ≤ R' := (le_max_left R_m R_s).trans (le_max_right 0 _)
    have hR's : R_s ≤ R' := (le_max_right R_m R_s).trans (le_max_right 0 _)
    have hρR' : max R 1 ≤ ρ_minus R' := hR_m R' hR'm
    have hsR' : r₁ ≤ sparsityFunc x₀ R' := hR_s R' hR's
    rcases hx₀.1 R' with ⟨d, hd⟩
    rw [mem_sparsityDistSet_iff] at hd
    rcases hd with ⟨a, b, ha, hb, hab, rfl⟩
    have ha_dist : R' ≤ dist a x₀ := by simpa only [Metric.mem_ball, not_lt] using ha
    have hb_dist : R' ≤ dist b x₀ := by simpa only [Metric.mem_ball, not_lt] using hb
    have hab_dist : r₁ ≤ dist a b := hsR'.trans (le_dist_of_not_mem_ball ha hb hab)
    let u : range φ := ⟨φ a, mem_range_self a⟩
    let v : range φ := ⟨φ b, mem_range_self b⟩
    have hu : u ∉ Metric.ball y₀ R := by
      rw [Metric.mem_ball, Subtype.dist_eq, not_lt]
      calc
        R ≤ max R 1 := le_max_left R 1
        _ ≤ ρ_minus R' := hρR'
        _ ≤ ρ_minus (dist a x₀) := hmono_m hR'0 dist_nonneg ha_dist
        _ ≤ dist (φ a) (φ x₀) := (hdist a x₀).1
    have hv : v ∉ Metric.ball y₀ R := by
      rw [Metric.mem_ball, Subtype.dist_eq, not_lt]
      calc
        R ≤ max R 1 := le_max_left R 1
        _ ≤ ρ_minus R' := hρR'
        _ ≤ ρ_minus (dist b x₀) := hmono_m hR'0 dist_nonneg hb_dist
        _ ≤ dist (φ b) (φ x₀) := (hdist b x₀).1
    have huv_dist : 1 ≤ dist u v := by
      rw [Subtype.dist_eq]
      calc
        (1 : ℝ) ≤ ρ_minus r₁ := hρ_r₁
        _ ≤ ρ_minus (dist a b) := hmono_m hr₁_nonneg dist_nonneg hab_dist
        _ ≤ dist (φ a) (φ b) := (hdist a b).1
    have huv : u ≠ v := by
      intro h
      rw [h, dist_self] at huv_dist
      linarith
    exact ⟨dist u v, mem_sparsityDistSet_iff.mpr ⟨u, v, hu, hv, huv, rfl⟩⟩
  refine ⟨hne, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨T₀, hT₀⟩ := tendsto_atTop_atTop.mp htend_m M
  let T : ℝ := max 0 T₀
  have hT0 : 0 ≤ T := le_max_left 0 T₀
  have hρT : M ≤ ρ_minus T := hT₀ T (le_max_right 0 T₀)
  obtain ⟨R₀, hR₀⟩ := tendsto_atTop_atTop.mp hx₀.2 T
  let R₁ : ℝ := max 0 R₀
  have hR₁0 : 0 ≤ R₁ := le_max_left 0 R₀
  have hsR₁ : T ≤ sparsityFunc x₀ R₁ := hR₀ R₁ (le_max_right 0 R₀)
  refine ⟨ρ_plus R₁ + 1, fun R hR ↦ ?_⟩
  rw [sparsityFunc_def]
  refine le_csInf (hne R) fun d hd ↦ ?_
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨⟨_, ⟨a, rfl⟩⟩, ⟨_, ⟨b, rfl⟩⟩, ha, hb, hab, rfl⟩
  have hab' : a ≠ b := fun h ↦ hab (Subtype.ext (congrArg φ h))
  have ha' : a ∉ Metric.ball x₀ R₁ := by
    intro hlt
    rw [Metric.mem_ball] at hlt
    have h1 : dist (φ a) (φ x₀) ≤ ρ_plus R₁ :=
      ((hdist a x₀).2).trans (hmono_p dist_nonneg hR₁0 hlt.le)
    rw [Metric.mem_ball, Subtype.dist_eq, not_lt] at ha
    linarith
  have hb' : b ∉ Metric.ball x₀ R₁ := by
    intro hlt
    rw [Metric.mem_ball] at hlt
    have h1 : dist (φ b) (φ x₀) ≤ ρ_plus R₁ :=
      ((hdist b x₀).2).trans (hmono_p dist_nonneg hR₁0 hlt.le)
    rw [Metric.mem_ball, Subtype.dist_eq, not_lt] at hb
    linarith
  have hab_dist : T ≤ dist a b := hsR₁.trans (le_dist_of_not_mem_ball ha' hb' hab')
  rw [Subtype.dist_eq]
  calc
    M ≤ ρ_minus T := hρT
    _ ≤ ρ_minus (dist a b) := hmono_m hT0 dist_nonneg hab_dist
    _ ≤ dist (φ a) (φ b) := (hdist a b).1

/-- The image of a sparse metric space under a quasi-isometric embedding is sparse
(`sparse.tex:270–271`). -/
theorem Metric.IsQuasiIsometricEmbedding.isSparseAtInfinity_range
    {L C : ℝ} {φ : X → Y} (hf : _root_.Metric.IsQuasiIsometricEmbedding L C φ)
    (hX : IsSparseAtInfinity X) :
    IsSparseAtInfinity (range φ) :=
  (Metric.IsQuasiIsometricEmbedding.isCoarseEmbeddingMetric hf).isSparseAtInfinity_range hX

/-- The image of a sparse metric space under a quasi-isometry is sparse (`sparse.tex:270–271`). -/
theorem Metric.IsQuasiIsometry.isSparseAtInfinity_range
    {L C : ℝ} {φ : X → Y} (hf : _root_.Metric.IsQuasiIsometry L C φ)
    (hX : IsSparseAtInfinity X) :
    IsSparseAtInfinity (range φ) :=
  Metric.IsQuasiIsometricEmbedding.isSparseAtInfinity_range hf.isQuasiIsometricEmbedding hX

/-- Asymptotic sparsity profile inequality $s_Y(R / D) \le D s_X(R)$ for $D = L + 1$ under a
$(L, C)$-quasi-isometric embedding (`sparse.tex:285–288`). -/
theorem eventually_sparsityFunc_div_le_of_isQuasiIsometricEmbedding
    {L C : ℝ} {φ : X → Y} (hφ : Metric.IsQuasiIsometricEmbedding L C φ)
    {x₀ : X} (hx₀ : IsSparseAtInfinityAt x₀) (y₀ : Y) :
    ∀ᶠ R in atTop, sparsityFunc y₀ (R / (L + 1)) ≤ (L + 1) * sparsityFunc x₀ R := by
  let D : ℝ := L + 1
  have hL1 : 1 ≤ L := hφ.one_le
  have hLpos : 0 < L := hφ.pos
  have hDpos : 0 < D := by dsimp [D]; linarith
  have hLDpos : 0 < L * D := mul_pos hLpos hDpos
  rw [isSparseAtInfinityAt_iff] at hx₀
  filter_upwards [eventually_ge_atTop (L * D * (C + dist (φ x₀) y₀)),
    hx₀.2.eventually_ge_atTop (max C (L * C + 1))] with R hR1 hR2
  rw [← div_le_iff₀' hDpos, sparsityFunc_def x₀ R]
  refine le_csInf (hx₀.1 R) fun d hd ↦ ?_
  rw [div_le_iff₀' hDpos]
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨x, x', hx, hx', hxx', rfl⟩
  have hdist_ge : max C (L * C + 1) ≤ dist x x' :=
    hR2.trans (le_dist_of_not_mem_ball hx hx' hxx')
  have hC_le : C ≤ dist x x' := (le_max_left C _).trans hdist_ge
  have hLC_le : L * C + 1 ≤ dist x x' := (le_max_right C _).trans hdist_ge
  have hφ_le : dist (φ x) (φ x') ≤ D * dist x x' := by
    have := hφ.dist_le x x'
    dsimp [D]
    linarith
  have hφ_ne : φ x ≠ φ x' := by
    intro hEq
    have hlow := hφ.le_dist x x'
    rw [hEq, dist_self] at hlow
    have h1 : L * C + 1 ≤ L * C := by
      calc
        L * C + 1 ≤ dist x x' := hLC_le
        _ = L * (L⁻¹ * dist x x') := by rw [mul_inv_cancel_left₀ hLpos.ne']
        _ ≤ L * C := mul_le_mul_of_nonneg_left (by linarith) hLpos.le
    linarith
  have hkey : R / D + C + dist (φ x₀) y₀ ≤ L⁻¹ * R := by
    refine le_of_mul_le_mul_left ?_ hLDpos
    have h1 : L * D * (R / D) = L * R := by
      calc
        L * D * (R / D) = L * (D * (R / D)) := by ring
        _ = L * R := by rw [mul_div_cancel₀ R hDpos.ne']
    have h2 : L * D * (L⁻¹ * R) = D * R := by
      calc
        L * D * (L⁻¹ * R) = (L * L⁻¹) * (D * R) := by ring
        _ = D * R := by rw [mul_inv_cancel₀ hLpos.ne', one_mul]
    have h3 : L * D * (R / D + C + dist (φ x₀) y₀) =
        L * D * (R / D) + L * D * (C + dist (φ x₀) y₀) := by ring
    dsimp [D] at h2 ⊢
    linarith
  have hnot_ball : ∀ {z : X}, z ∉ Metric.ball x₀ R → φ z ∉ Metric.ball y₀ (R / D) := by
    intro z hz
    rw [Metric.mem_ball, not_lt] at hz ⊢
    have hR_le : L⁻¹ * R ≤ L⁻¹ * dist z x₀ :=
      mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hLpos.le)
    have hlow := hφ.le_dist z x₀
    have htri := dist_triangle (φ z) y₀ (φ x₀)
    rw [dist_comm y₀ (φ x₀)] at htri
    linarith
  exact (le_dist_of_not_mem_ball (hnot_ball hx) (hnot_ball hx') hφ_ne).trans hφ_le

/-- Under a quasi-isometric embedding $\varphi : X \to Y$ between sparse spaces,
$\overline{\sigma}(Y) \le \overline{\sigma}(X)$ (`sparse.tex:290–296`). -/
theorem upperSparsityOrder_le_of_isQuasiIsometricEmbedding
    {L C : ℝ} {φ : X → Y} (hφ : Metric.IsQuasiIsometricEmbedding L C φ)
    {x₀ : X} {y₀ : Y} (hx₀ : IsSparseAtInfinityAt x₀) (hy₀ : IsSparseAtInfinityAt y₀) :
    upperSparsityOrder y₀ ≤ upperSparsityOrder x₀ := by
  let D : ℝ := L + 1
  have hD : 0 < D := by dsimp [D]; linarith [hφ.one_le]
  have hDtend : Tendsto (fun R : ℝ ↦ D * R) atTop atTop :=
    tendsto_id.const_mul_atTop hD
  refine upperSparsityOrder_le_of_sparsityFunc_le hx₀ hy₀ (A := D) (B := 0) (C := D) hD hD ?_
  filter_upwards [hDtend.eventually
    (eventually_sparsityFunc_div_le_of_isQuasiIsometricEmbedding hφ hx₀ y₀)] with R hR
  simpa only [D, mul_div_cancel_left₀ R hD.ne', add_zero] using hR

/-- Under a quasi-isometric embedding $\varphi : X \to Y$ between sparse spaces,
$\underline{\sigma}(Y) \le \underline{\sigma}(X)$ (`sparse.tex:300–311`). -/
theorem lowerSparsityOrder_le_of_isQuasiIsometricEmbedding
    {L C : ℝ} {φ : X → Y} (hφ : Metric.IsQuasiIsometricEmbedding L C φ)
    {x₀ : X} {y₀ : Y} (hx₀ : IsSparseAtInfinityAt x₀) (hy₀ : IsSparseAtInfinityAt y₀) :
    lowerSparsityOrder y₀ ≤ lowerSparsityOrder x₀ := by
  let D : ℝ := L + 1
  have hD : 0 < D := by dsimp [D]; linarith [hφ.one_le]
  have hDtend : Tendsto (fun R : ℝ ↦ D * R) atTop atTop :=
    tendsto_id.const_mul_atTop hD
  refine lowerSparsityOrder_le_of_sparsityFunc_le hx₀ hy₀ (A := D) (B := 0) (C := D) hD hD ?_
  filter_upwards [hDtend.eventually
    (eventually_sparsityFunc_div_le_of_isQuasiIsometricEmbedding hφ hx₀ y₀)] with R hR
  simpa only [D, mul_div_cancel_left₀ R hD.ne', add_zero] using hR

/-- Quasi-isometric sparse spaces have equal lower sparsity order (`sparse.tex:274–316`). -/
theorem lowerSparsityOrder_eq_of_isQuasiIsometric
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y)
    (hXY : Metric.IsQuasiIsometric X Y) (x₀ : X) (y₀ : Y) :
    lowerSparsityOrder x₀ = lowerSparsityOrder y₀ := by
  have hx₀ := hX.isSparseAtInfinityAt x₀
  have hy₀ := hY.isSparseAtInfinityAt y₀
  rcases Metric.isQuasiIsometric_iff.mp hXY with ⟨L₁, C₁, φ, hφ⟩
  rcases Metric.isQuasiIsometric_iff.mp hXY.symm with ⟨L₂, C₂, ψ, hψ⟩
  exact le_antisymm
    (lowerSparsityOrder_le_of_isQuasiIsometricEmbedding hψ.isQuasiIsometricEmbedding hy₀ hx₀)
    (lowerSparsityOrder_le_of_isQuasiIsometricEmbedding hφ.isQuasiIsometricEmbedding hx₀ hy₀)

/-- Quasi-isometric sparse spaces have equal upper sparsity order (`sparse.tex:274–316`). -/
theorem upperSparsityOrder_eq_of_isQuasiIsometric
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y)
    (hXY : Metric.IsQuasiIsometric X Y) (x₀ : X) (y₀ : Y) :
    upperSparsityOrder x₀ = upperSparsityOrder y₀ := by
  have hx₀ := hX.isSparseAtInfinityAt x₀
  have hy₀ := hY.isSparseAtInfinityAt y₀
  rcases Metric.isQuasiIsometric_iff.mp hXY with ⟨L₁, C₁, φ, hφ⟩
  rcases Metric.isQuasiIsometric_iff.mp hXY.symm with ⟨L₂, C₂, ψ, hψ⟩
  exact le_antisymm
    (upperSparsityOrder_le_of_isQuasiIsometricEmbedding hψ.isQuasiIsometricEmbedding hy₀ hx₀)
    (upperSparsityOrder_le_of_isQuasiIsometricEmbedding hφ.isQuasiIsometricEmbedding hx₀ hy₀)

/-- **Proposition 2.5** (`\label{qi-invar}`, `sparse.tex:274–278`):
If metric spaces $X$ and $Y$ are sparse at infinity and quasi-isometric and $\sigma(X)$ exists,
then $\sigma(Y)$ exists and $\sigma(Y) = \sigma(X)$. -/
theorem proposition_2_5_qi_invar
    (hX : IsSparseAtInfinity X) (hY : IsSparseAtInfinity Y)
    (hXY : Metric.IsQuasiIsometric X Y) {σ : ℝ} (hσ : HasSparsityOrder X σ) :
    HasSparsityOrder Y σ := by
  rw [hasSparsityOrder_iff] at hσ ⊢
  obtain ⟨x₀⟩ := hX.nonempty
  have hx₀ := hσ.2 x₀
  rw [hasSparsityOrderAt_iff_lower_and_upper] at hx₀
  refine ⟨hY, fun y₀ ↦ ?_⟩
  rw [hasSparsityOrderAt_iff_lower_and_upper,
    ← lowerSparsityOrder_eq_of_isQuasiIsometric hX hY hXY x₀ y₀,
    ← upperSparsityOrder_eq_of_isQuasiIsometric hX hY hXY x₀ y₀]
  exact hx₀

/-! ### Sparse Skeletons, Proposition 2.6, Subspaces, and Finitely Sparse Spaces
(`sparse.tex:326–383`) -/

/-- The subspace inclusion `S → X` of a sparse skeleton is a `(1, A)`-quasi-isometry
(`sparse.tex:327–331`). -/
theorem IsSparseSkeleton.exists_isQuasiIsometry_subtypeVal {S : Set X}
    (hS : IsSparseSkeleton S) :
    ∃ A ≥ (0 : ℝ), Metric.IsQuasiIsometry 1 A (Subtype.val : S → X) := by
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨-, A, hA, hcov⟩
  refine ⟨A, hA, ?_⟩
  rw [Metric.isQuasiIsometry_iff]
  refine ⟨isometry_subtype_coe.isQuasiIsometricEmbedding.mono le_rfl hA, fun x ↦ ?_⟩
  rcases hcov x with ⟨s, hs, hxs⟩
  exact ⟨⟨s, hs⟩, by rwa [dist_comm]⟩

/-- A sparse skeleton $S \subseteq X$ is quasi-isometric to the ambient space $X$
(`sparse.tex:327–331`). -/
theorem IsSparseSkeleton.isQuasiIsometric_ambient {S : Set X} (hS : IsSparseSkeleton S) :
    Metric.IsQuasiIsometric S X := by
  rcases hS.exists_isQuasiIsometry_subtypeVal with ⟨A, -, hqi⟩
  exact hqi.isQuasiIsometric

/-- Any two sparse skeletons of a metric space $X$ are quasi-isometric (`sparse.tex:330–331`). -/
theorem IsSparseSkeleton.isQuasiIsometric {S₁ S₂ : Set X}
    (hS₁ : IsSparseSkeleton S₁) (hS₂ : IsSparseSkeleton S₂) :
    Metric.IsQuasiIsometric S₁ S₂ :=
  hS₁.isQuasiIsometric_ambient.trans hS₂.isQuasiIsometric_ambient.symm

/-- **Remark 2.8** (`sparse.tex:357–362`): Any two sparse skeletons of a quasi-sparse metric space
have equal lower sparsity order at infinity. -/
theorem lowerSparsityOrder_eq_of_isSparseSkeleton {S₁ S₂ : Set X}
    (hS₁ : IsSparseSkeleton S₁) (hS₂ : IsSparseSkeleton S₂) (x₁ : S₁) (x₂ : S₂) :
    lowerSparsityOrder x₁ = lowerSparsityOrder x₂ :=
  lowerSparsityOrder_eq_of_isQuasiIsometric
    (isSparseSkeleton_iff.mp hS₁).1 (isSparseSkeleton_iff.mp hS₂).1
    (hS₁.isQuasiIsometric hS₂) x₁ x₂

/-- **Remark 2.8** (`sparse.tex:357–362`): Any two sparse skeletons of a quasi-sparse metric space
have equal upper sparsity order at infinity. -/
theorem upperSparsityOrder_eq_of_isSparseSkeleton {S₁ S₂ : Set X}
    (hS₁ : IsSparseSkeleton S₁) (hS₂ : IsSparseSkeleton S₂) (x₁ : S₁) (x₂ : S₂) :
    upperSparsityOrder x₁ = upperSparsityOrder x₂ :=
  upperSparsityOrder_eq_of_isQuasiIsometric
    (isSparseSkeleton_iff.mp hS₁).1 (isSparseSkeleton_iff.mp hS₂).1
    (hS₁.isQuasiIsometric hS₂) x₁ x₂

/-- **Remark 2.8** (`sparse.tex:357–362`): For any two sparse skeletons $S_1, S_2$ of a quasi-sparse
metric space, $S_1$ has sparsity order $\sigma$ if and only if $S_2$ has sparsity order $\sigma$. -/
theorem hasSparsityOrder_iff_of_isSparseSkeleton {S₁ S₂ : Set X}
    (hS₁ : IsSparseSkeleton S₁) (hS₂ : IsSparseSkeleton S₂) (σ : ℝ) :
    HasSparsityOrder S₁ σ ↔ HasSparsityOrder S₂ σ :=
  ⟨proposition_2_5_qi_invar (isSparseSkeleton_iff.mp hS₁).1 (isSparseSkeleton_iff.mp hS₂).1
    (hS₁.isQuasiIsometric hS₂),
   proposition_2_5_qi_invar (isSparseSkeleton_iff.mp hS₂).1 (isSparseSkeleton_iff.mp hS₁).1
    (hS₂.isQuasiIsometric hS₁)⟩

/-- If $\varphi : Y \to X$ is a metric coarse equivalence from a sparse space $Y$, then
$\varphi(Y)$ is a sparse skeleton of $X$ (`sparse.tex:343–345`). -/
theorem IsCoarseEquivalenceMetric.isSparseSkeleton_range {φ : Y → X}
    (hφ : IsCoarseEquivalenceMetric φ) (hY : IsSparseAtInfinity Y) :
    IsSparseSkeleton (range φ) := by
  rw [isCoarseEquivalenceMetric_iff] at hφ
  rw [isSparseSkeleton_iff]
  refine ⟨hφ.1.isSparseAtInfinity_range hY, ?_⟩
  rcases hφ.2 with ⟨A, hA, hcov⟩
  refine ⟨A, hA, fun x ↦ ?_⟩
  rcases hcov x with ⟨y, hy⟩
  exact ⟨φ y, mem_range_self y, hy⟩

/-- Any space coarsely equivalent via `IsCoarseEquivalenceMetric` to a sparse space is
quasi-sparse (`sparse.tex:342–346`). -/
theorem IsCoarseEquivalenceMetric.isQuasiSparse {φ : Y → X}
    (hφ : IsCoarseEquivalenceMetric φ) (hY : IsSparseAtInfinity Y) :
    IsQuasiSparse X :=
  isQuasiSparse_iff.mpr ⟨range φ, hφ.isSparseSkeleton_range hY⟩

/-- Any space quasi-isometric to a sparse space is quasi-sparse (`sparse.tex:337–346`). -/
theorem isQuasiSparse_of_isQuasiIsometric
    (hY : IsSparseAtInfinity Y) (hXY : Metric.IsQuasiIsometric X Y) :
    IsQuasiSparse X := by
  rcases Metric.isQuasiIsometric_iff.mp hXY.symm with ⟨L, C, φ, hφ⟩
  exact (Metric.IsQuasiIsometry.isCoarseEquivalenceMetric hφ).isQuasiSparse hY

/-- Equivalence between (1) and (3) of Proposition 2.6 (`\label{qs}`, `sparse.tex:333–346`). -/
theorem isQuasiSparse_iff_exists_isCoarseEquivalenceMetric {Z : Type u} [MetricSpace Z] :
    IsQuasiSparse Z ↔
      ∃ (Y : Type u) (_ : MetricSpace Y) (φ : Y → Z),
        IsSparseAtInfinity Y ∧ IsCoarseEquivalenceMetric φ := by
  refine ⟨fun h ↦ ?_, fun ⟨Y, _, φ, hY, hφ⟩ ↦ hφ.isQuasiSparse hY⟩
  rw [isQuasiSparse_iff] at h
  rcases h with ⟨S, hS⟩
  rcases hS.exists_isQuasiIsometry_subtypeVal with ⟨A, -, hqi⟩
  exact ⟨S, inferInstance, Subtype.val, (isSparseSkeleton_iff.mp hS).1,
    Metric.IsQuasiIsometry.isCoarseEquivalenceMetric hqi⟩

/-- Equivalence between (2) and (3) of Proposition 2.6 (`\label{qs}`, `sparse.tex:333–346`). -/
theorem isQuasiSparse_iff_exists_isQuasiIsometric {Z : Type u} [MetricSpace Z] :
    IsQuasiSparse Z ↔
      ∃ (Y : Type u) (_ : MetricSpace Y),
        IsSparseAtInfinity Y ∧ Metric.IsQuasiIsometric Z Y := by
  refine ⟨fun h ↦ ?_, fun ⟨Y, _, hY, hZY⟩ ↦ isQuasiSparse_of_isQuasiIsometric hY hZY⟩
  rw [isQuasiSparse_iff] at h
  rcases h with ⟨S, hS⟩
  exact ⟨S, inferInstance, (isSparseSkeleton_iff.mp hS).1, hS.isQuasiIsometric_ambient.symm⟩

/-- **Proposition 2.6** (`\label{qs}`, `sparse.tex:333–346`):
For a metric space $Z$, the following are equivalent:
(1) $Z$ is coarsely equivalent to a sparse space;
(2) $Z$ is quasi-isometric to a sparse space;
(3) $Z$ has a sparse skeleton (i.e., $Z$ is quasi-sparse). -/
theorem proposition_2_6_qs (Z : Type u) [MetricSpace Z] :
    List.TFAE
      [∃ (Y : Type u) (_ : MetricSpace Y) (φ : Y → Z),
        IsSparseAtInfinity Y ∧ IsCoarseEquivalenceMetric φ,
       ∃ (Y : Type u) (_ : MetricSpace Y),
        IsSparseAtInfinity Y ∧ Metric.IsQuasiIsometric Z Y,
       IsQuasiSparse Z] := by
  tfae_have 1 ↔ 3 := isQuasiSparse_iff_exists_isCoarseEquivalenceMetric.symm
  tfae_have 2 ↔ 3 := isQuasiSparse_iff_exists_isQuasiIsometric.symm
  tfae_finish

/-- An unbounded subspace of a sparse metric space is sparse (`sparse.tex:353–354`). -/
theorem IsSparseAtInfinity.subtype_of_not_isBounded {S : Set X}
    (hX : IsSparseAtInfinity X) (hS : ¬Bornology.IsBounded S) :
    IsSparseAtInfinity S := by
  have hSno : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hS Bornology.isBounded_empty
  rcases hSno with ⟨x₀, hx₀S⟩
  let s₀ : S := ⟨x₀, hx₀S⟩
  have hx₀ := hX.isSparseAtInfinityAt x₀
  rw [isSparseAtInfinityAt_iff] at hx₀
  rw [isSparseAtInfinity_iff]
  refine ⟨s₀, ?_⟩
  rw [isSparseAtInfinityAt_iff]
  have hnot_sub_ball : ∀ r : ℝ, ∃ s : S, r ≤ dist s s₀ := by
    intro r
    by_contra! hall
    apply hS
    rw [Metric.isBounded_iff]
    refine ⟨2 * max r 0, fun a ha b hb ↦ ?_⟩
    have ha' : dist (⟨a, ha⟩ : S) s₀ < r := hall ⟨a, ha⟩
    have hb' : dist (⟨b, hb⟩ : S) s₀ < r := hall ⟨b, hb⟩
    rw [Subtype.dist_eq] at ha' hb'
    have htri := dist_triangle a x₀ b
    rw [dist_comm x₀ b] at htri
    linarith [le_max_left r 0]
  have hne : ∀ R : ℝ, (sparsityDistSet s₀ R).Nonempty := by
    intro R
    obtain ⟨s₁, hs₁⟩ := hnot_sub_ball (max R 0 + 1)
    obtain ⟨s₂, hs₂⟩ := hnot_sub_ball (max R (dist s₁ s₀) + 1)
    have hs₁_ball : s₁ ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, not_lt]
      linarith [le_max_left R 0]
    have hs₂_ball : s₂ ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, not_lt]
      linarith [le_max_left R (dist s₁ s₀)]
    have hne₁₂ : s₁ ≠ s₂ := by
      intro hEq
      rw [hEq] at hs₂
      linarith [le_max_right R (dist s₂ s₀)]
    exact ⟨dist s₁ s₂, mem_sparsityDistSet_iff.mpr ⟨s₁, s₂, hs₁_ball, hs₂_ball, hne₁₂, rfl⟩⟩
  refine ⟨hne, ?_⟩
  have hsub : ∀ R : ℝ, sparsityDistSet s₀ R ⊆ sparsityDistSet x₀ R := by
    intro R d hd
    rw [mem_sparsityDistSet_iff] at hd ⊢
    rcases hd with ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a.1, b.1, ha, hb, fun h ↦ hab (Subtype.ext h), rfl⟩
  have hle : ∀ R : ℝ, sparsityFunc x₀ R ≤ sparsityFunc s₀ R := fun R ↦ by
    rw [sparsityFunc_def, sparsityFunc_def]
    exact csInf_le_csInf (bddBelow_sparsityDistSet x₀ R) (hne R) (hsub R)
  exact tendsto_atTop_mono hle hx₀.2

/-- An unbounded subspace of a quasi-sparse metric space is quasi-sparse (`sparse.tex:354–355`). -/
theorem IsQuasiSparse.subtype_of_not_isBounded {T : Set X}
    (hX : IsQuasiSparse X) (hT : ¬Bornology.IsBounded T) :
    IsQuasiSparse T := by
  rw [isQuasiSparse_iff] at hX
  rcases hX with ⟨S, hS⟩
  rw [isSparseSkeleton_iff] at hS
  rcases hS with ⟨hS_sparse, A, hA, hcov⟩
  let S₀ : Set S := {s : S | ∃ t : T, dist (t : X) (s : X) ≤ A}
  have hS₀_unbdd : ¬Bornology.IsBounded S₀ := by
    intro hb
    apply hT
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    rw [Metric.isBounded_iff]
    refine ⟨C + 2 * A, fun a ha b hb ↦ ?_⟩
    rcases hcov a with ⟨sa, hsa, hasa⟩
    rcases hcov b with ⟨sb, hsb, hbsb⟩
    have hsa₀ : (⟨sa, hsa⟩ : S) ∈ S₀ := ⟨⟨a, ha⟩, hasa⟩
    have hsb₀ : (⟨sb, hsb⟩ : S) ∈ S₀ := ⟨⟨b, hb⟩, hbsb⟩
    have hss : dist sa sb ≤ C := hC hsa₀ hsb₀
    have htri₁ := dist_triangle a sa b
    have htri₂ := dist_triangle sa sb b
    rw [dist_comm sb b] at htri₂
    linarith
  have hS₀_sparse : IsSparseAtInfinity S₀ := hS_sparse.subtype_of_not_isBounded hS₀_unbdd
  choose φ hφ using fun s : S₀ ↦ s.2
  have hqi : Metric.IsQuasiIsometry 1 (2 * A) φ := by
    rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨⟨le_rfl, by linarith, fun s₁ s₂ ↦ ?_⟩, fun t ↦ ?_⟩
    · have h₁ : dist (φ s₁ : X) (s₁.1 : X) ≤ A := hφ s₁
      have h₂ : dist (φ s₂ : X) (s₂.1 : X) ≤ A := hφ s₂
      have hss : dist s₁ s₂ = dist (s₁.1 : X) (s₂.1 : X) := rfl
      have hφφ : dist (φ s₁) (φ s₂) = dist (φ s₁ : X) (φ s₂ : X) := rfl
      rw [hss, hφφ, inv_one, one_mul]
      have htri₁ := dist_triangle (s₁.1 : X) (φ s₁ : X) (s₂.1 : X)
      have htri₂ := dist_triangle (φ s₁ : X) (φ s₂ : X) (s₂.1 : X)
      have htri₃ := dist_triangle (φ s₁ : X) (s₁.1 : X) (φ s₂ : X)
      have htri₄ := dist_triangle (s₁.1 : X) (s₂.1 : X) (φ s₂ : X)
      rw [dist_comm (s₁.1 : X) (φ s₁ : X)] at htri₁
      rw [dist_comm (s₂.1 : X) (φ s₂ : X)] at htri₄
      constructor <;> linarith
    · rcases hcov t.1 with ⟨s, hs, hts⟩
      let s₀ : S₀ := ⟨⟨s, hs⟩, ⟨t, hts⟩⟩
      refine ⟨s₀, ?_⟩
      have h₁ : dist (φ s₀ : X) s ≤ A := hφ s₀
      have htri := dist_triangle (φ s₀ : X) s t.1
      rw [dist_comm s t.1] at htri
      rw [Subtype.dist_eq]
      linarith
  exact isQuasiSparse_of_isQuasiIsometric hS₀_sparse hqi.isQuasiIsometric.symm

/-- Given a finitely sparse partition $X = \bigsqcup_{n=0}^\infty X_n$ and representatives
$x_n \in X_n$, the set of representatives is sparse at infinity (`sparse.tex:375–378`). -/
theorem isSparseAtInfinity_range_of_finitelySparse_part
    {X_part : ℕ → Set X}
    (hdisj : Pairwise (fun m n ↦ Disjoint (X_part m) (X_part n)))
    (hsep : ∀ R : ℝ, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, n ≠ m → N ≤ n + m →
      ∀ x ∈ X_part n, ∀ y ∈ X_part m, R ≤ dist x y)
    {x : ℕ → X} (hx : ∀ n, x n ∈ X_part n) :
    IsSparseAtInfinity (range x) := by
  have hinj : Function.Injective x := by
    intro m n hmn
    by_contra hne
    exact (hdisj hne).le_bot ⟨hx m, hmn ▸ hx n⟩
  let s₀ : range x := ⟨x 0, mem_range_self 0⟩
  rw [isSparseAtInfinity_iff]
  refine ⟨s₀, ?_⟩
  rw [isSparseAtInfinityAt_iff]
  have hne : ∀ R : ℝ, (sparsityDistSet s₀ R).Nonempty := by
    intro R
    obtain ⟨N, hN⟩ := hsep R
    let n : ℕ := max N 1
    let m : ℕ := max N 1 + 1
    have hn0 : n ≠ 0 := by omega
    have hm0 : m ≠ 0 := by omega
    have hnm : n ≠ m := by omega
    have hRn : R ≤ dist (x n) (x 0) := hN hn0 (by omega) (x n) (hx n) (x 0) (hx 0)
    have hRm : R ≤ dist (x m) (x 0) := hN hm0 (by omega) (x m) (hx m) (x 0) (hx 0)
    let u : range x := ⟨x n, mem_range_self n⟩
    let v : range x := ⟨x m, mem_range_self m⟩
    have hu : u ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, Subtype.dist_eq, not_lt]
      exact hRn
    have hv : v ∉ Metric.ball s₀ R := by
      rw [Metric.mem_ball, Subtype.dist_eq, not_lt]
      exact hRm
    have huv : u ≠ v := fun h ↦ hnm (hinj (congrArg Subtype.val h))
    exact ⟨dist u v, mem_sparsityDistSet_iff.mpr ⟨u, v, hu, hv, huv, rfl⟩⟩
  refine ⟨hne, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := hsep M
  let B : ℝ := ((Finset.range N).sum fun k ↦ dist (x k) (x 0)) + 1
  refine ⟨B, fun R hR ↦ ?_⟩
  rw [sparsityFunc_def]
  refine le_csInf (hne R) fun d hd ↦ ?_
  rw [mem_sparsityDistSet_iff] at hd
  rcases hd with ⟨⟨_, ⟨n, rfl⟩⟩, ⟨_, ⟨m, rfl⟩⟩, hn_ball, -, hnm_sub, rfl⟩
  have hnm : n ≠ m := fun h ↦ hnm_sub (Subtype.ext (congrArg x h))
  have hNn : N ≤ n := by
    by_contra! hlt
    have hdist_le : dist (x n) (x 0) ≤ (Finset.range N).sum fun k ↦ dist (x k) (x 0) :=
      Finset.single_le_sum (fun k _ ↦ dist_nonneg) (Finset.mem_range.mpr hlt)
    rw [Metric.mem_ball, Subtype.dist_eq, not_lt] at hn_ball
    dsimp [B] at hR
    linarith
  rw [Subtype.dist_eq]
  exact hN hnm (by omega) (x n) (hx n) (x m) (hx m)

/-- If $X$ has a finitely sparse partition into sets of uniformly bounded diameter, then $X$ is
quasi-sparse (`sparse.tex:376–378`). -/
theorem isQuasiSparse_of_uniformlyBounded_finitelySparse
    {X_part : ℕ → Set X}
    (hne : ∀ n, (X_part n).Nonempty)
    (hdisj : Pairwise (fun m n ↦ Disjoint (X_part m) (X_part n)))
    (hcov : (⋃ n, X_part n) = univ)
    (hsep : ∀ R : ℝ, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, n ≠ m → N ≤ n + m →
      ∀ x ∈ X_part n, ∀ y ∈ X_part m, R ≤ dist x y)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hdiam : ∀ n, ∀ x ∈ X_part n, ∀ y ∈ X_part n, dist x y ≤ D) :
    IsQuasiSparse X := by
  choose x hx using hne
  rw [isQuasiSparse_iff]
  refine ⟨range x, ?_⟩
  rw [isSparseSkeleton_iff]
  refine ⟨isSparseAtInfinity_range_of_finitelySparse_part hdisj hsep hx, D, hD0, fun z ↦ ?_⟩
  have hz : z ∈ ⋃ n, X_part n := hcov.symm ▸ mem_univ z
  rcases mem_iUnion.mp hz with ⟨n, hzn⟩
  exact ⟨x n, mem_range_self n, hdiam n z hzn (x n) (hx n)⟩

/-- If $X$ has a finitely sparse partition into singletons, then $X$ is sparse at infinity
(`sparse.tex:375–376`). -/
theorem isSparseAtInfinity_of_singleton_finitelySparse
    {X_part : ℕ → Set X}
    (hne : ∀ n, (X_part n).Nonempty)
    (hsub : ∀ n, (X_part n).Subsingleton)
    (hdisj : Pairwise (fun m n ↦ Disjoint (X_part m) (X_part n)))
    (hcov : (⋃ n, X_part n) = univ)
    (hsep : ∀ R : ℝ, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, n ≠ m → N ≤ n + m →
      ∀ x ∈ X_part n, ∀ y ∈ X_part m, R ≤ dist x y) :
    IsSparseAtInfinity X := by
  choose x hx using hne
  have hrange : range x = univ := by
    ext z
    refine ⟨fun _ ↦ mem_univ z, fun _ ↦ ?_⟩
    have hz : z ∈ ⋃ n, X_part n := hcov.symm ▸ mem_univ z
    rcases mem_iUnion.mp hz with ⟨n, hzn⟩
    exact ⟨n, hsub n (hx n) hzn⟩
  have hsparse := isSparseAtInfinity_range_of_finitelySparse_part hdisj hsep hx
  let e : range x ≃ᵢ X :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hrange.symm ▸ mem_univ z⟩
      left_inv := fun s ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := isometry_subtype_coe }
  have hrange_e : range e = univ := Equiv.range_eq_univ e.toEquiv
  have hsparse_univ : IsSparseAtInfinity (range e) :=
    Metric.IsQuasiIsometry.isSparseAtInfinity_range e.isQuasiIsometry hsparse
  rcases isSparseAtInfinity_iff.mp hsparse_univ with ⟨y₀, hy₀⟩
  rw [isSparseAtInfinity_iff]
  refine ⟨y₀.1, ?_⟩
  rw [isSparseAtInfinityAt_iff] at hy₀ ⊢
  have hset : ∀ R : ℝ, sparsityDistSet y₀ R = sparsityDistSet y₀.1 R := by
    intro R
    ext d
    rw [mem_sparsityDistSet_iff, mem_sparsityDistSet_iff]
    refine ⟨fun ⟨a, b, ha, hb, hab, hd⟩ ↦
      ⟨a.1, b.1, ha, hb, fun h ↦ hab (Subtype.ext h), hd⟩,
      fun ⟨a, b, ha, hb, hab, hd⟩ ↦
        ⟨⟨a, hrange_e.symm ▸ mem_univ a⟩, ⟨b, hrange_e.symm ▸ mem_univ b⟩,
          ha, hb, fun h ↦ hab (congrArg Subtype.val h), hd⟩⟩
  have hfunc : sparsityFunc y₀ = sparsityFunc y₀.1 := by
    ext R
    rw [sparsityFunc_def, sparsityFunc_def, hset R]
  refine ⟨fun R ↦ (hset R) ▸ hy₀.1 R, hfunc ▸ hy₀.2⟩

end Papers.arxiv_2606_12202
