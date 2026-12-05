module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Boris S. Mordukhovich, Michel
   A. Thera, "Inexact Proximal Point and Tseng Algorithms with Nonsummable Errors to Solve
   Monotone Inclusions", arXiv:2606.01536, https://arxiv.org/abs/2606.01536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.CompactRContinuity

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Preliminaries for Tikhonov-Regularized IPPA and ITA

This module develops the Hilbert-space Tikhonov-regularization machinery and geometric-contraction
`limsup` bounds shared by the Inexact Proximal Point Algorithm (IPPA) and Inexact Tseng Algorithm
(ITA) in `Inexact_PPA.tex` (Section 2, and common
estimates in Sections 3–4).

## Main declarations

- `Papers.arxiv_2606_01536.tikhonovOp`, `tikhonovOp_def`, `mem_tikhonovOp_iff`:
  the Tikhonov-regularized operator $\widetilde{A} = A + \varepsilon I$.
- `Papers.arxiv_2606_01536.isMaximalMonotone_tikhonovOp`,
  `Papers.arxiv_2606_01536.isSetStronglyMonotone_tikhonovOp`,
  `Papers.arxiv_2606_01536.contractingWith_resolvent_tikhonovOp`:
  maximal monotonicity, $\varepsilon$-strong monotonicity, and resolvent contraction of
  $\widetilde{A}$.
- `Papers.arxiv_2606_01536.tikhonovZero`, `tikhonovZero_def`,
  `mem_zeroSet_tikhonovOp_iff`, `tikhonovZero_mem_zeroSet`, `neg_smul_tikhonovZero_mem`,
  `eq_tikhonovZero_of_mem_zeroSet`, `isFixedPt_resolvent_tikhonovOp_iff`, `norm_tikhonovZero_le`:
  existence, uniqueness, resolvent fixed-point characterization, and minimal-norm bound for the
  Tikhonov zero $x^*$.
- `Papers.arxiv_2606_01536.norm_sub_le_of_contraction`,
  `Papers.arxiv_2606_01536.isBoundedUnder_norm_sub_of_contraction`,
  `Papers.arxiv_2606_01536.limsup_norm_sub_le_of_contraction`,
  `Papers.arxiv_2606_01536.limsup_infDist_le_of_approx`:
  geometric contraction and asymptotic `limsup` distance bounds under bounded nonsummable errors.

## Source correspondence

Anchored to `Inexact_PPA.tex` (`arXiv:2606.01536`):
- Section 2, Definitions `\label{rdef}`,
  Proposition `\label{localc}`, Theorems `\label{compact}`, `\label{compact1}` (re-used directly
  from `PaperLib.Optimization.PairMonotonicity.RContinuity` and `CompactRContinuity`).
- Tikhonov regularization $\widetilde{A} = A + \varepsilon I$ and minimal-norm bound (`[L1]`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2606_01536

section TikhonovOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Tikhonov-regularized operator $\widetilde{A} = A + \varepsilon I$. -/
def tikhonovOp (A : H → Set H) (ε : ℝ) : H → Set H :=
  MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun x ↦ ε • x)

/-- Definitional unfolding of `Papers.arxiv_2606_01536.tikhonovOp`. -/
theorem tikhonovOp_def (A : H → Set H) (ε : ℝ) :
    tikhonovOp A ε = MonotoneOperator.opAdd A (MonotoneOperator.ofFun fun x ↦ ε • x) := rfl

/-- Membership characterization for `Papers.arxiv_2606_01536.tikhonovOp`. -/
@[simp, grind =]
theorem mem_tikhonovOp_iff {A : H → Set H} {ε : ℝ} {x u : H} :
    u ∈ tikhonovOp A ε x ↔ ∃ v ∈ A x, v + ε • x = u := by
  simp only [tikhonovOp_def, MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff]
  constructor
  · rintro ⟨v, hv, _, rfl, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, ε • x, rfl, rfl⟩

/-- `x` is a zero of `tikhonovOp A ε` if and only if `-(ε • x) ∈ A x`. -/
theorem mem_zeroSet_tikhonovOp_iff {A : H → Set H} {ε : ℝ} {x : H} :
    x ∈ MonotoneOperator.zeroSet (tikhonovOp A ε) ↔ -(ε • x) ∈ A x := by
  simp only [MonotoneOperator.mem_zeroSet_iff, mem_tikhonovOp_iff]
  constructor
  · rintro ⟨v, hv, h0⟩
    have hveq : v = -(ε • x) := eq_neg_of_add_eq_zero_left h0
    exact hveq ▸ hv
  · intro hx
    exact ⟨-(ε • x), hx, neg_add_cancel _⟩

/-- If `A` is monotone, then `tikhonovOp A ε` is `ε`-strongly monotone. -/
theorem isSetStronglyMonotone_tikhonovOp {A : H → Set H}
    (hA : MonotoneOperator.IsSetMonotone A) (ε : ℝ) :
    MonotoneOperator.IsSetStronglyMonotone ε (tikhonovOp A ε) := by
  intro x y u v hu hv
  rw [mem_tikhonovOp_iff] at hu hv
  rcases hu with ⟨u', hu', rfl⟩
  rcases hv with ⟨v', hv', rfl⟩
  have hmono := hA hu' hv'
  have hrew : (u' + ε • x) - (v' + ε • y) = (u' - v') + ε • (x - y) := by
    rw [smul_sub]; abel
  rw [hrew, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- If `A` is maximally monotone on a real Hilbert space and `0 ≤ ε`, then `tikhonovOp A ε`
is maximally monotone. -/
theorem isMaximalMonotone_tikhonovOp [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {ε : ℝ} (hε : 0 ≤ ε) :
    MonotoneOperator.IsMaximalMonotone (tikhonovOp A ε) := by
  have hS : ∀ x : H, 0 ≤ ⟪x, (ε • ContinuousLinearMap.id ℝ H) x⟫_ℝ := fun x ↦ by
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_nonneg hε (sq_nonneg _)
  have hmax := hA.add_continuousLinearMap hS
  have heq : MonotoneOperator.opAdd A
      (MonotoneOperator.ofFun (ε • ContinuousLinearMap.id ℝ H)) = tikhonovOp A ε := by
    funext x; ext u
    simp [tikhonovOp_def]
  exact heq ▸ hmax

/-- For maximally monotone `A` on a real Hilbert space and `γ, ε > 0`,
`resolvent (tikhonovOp A ε) γ` is a contraction with constant `(1 + γ * ε)⁻¹`. -/
theorem contractingWith_resolvent_tikhonovOp [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ContractingWith ⟨(1 + γ * ε)⁻¹, inv_nonneg.mpr (by positivity)⟩
      (MonotoneOperator.resolvent (tikhonovOp A ε) γ) :=
  (isMaximalMonotone_tikhonovOp hA hε.le).contractingWith_resolvent_of_isSetStronglyMonotone
    hγ hε (isSetStronglyMonotone_tikhonovOp hA.isSetMonotone ε)

/-- The unique solution $x^* = J_{\varepsilon^{-1} A}(0)$ to $0 \in (A + \varepsilon I)(x^*)$
for $\varepsilon > 0$. -/
noncomputable def tikhonovZero (A : H → Set H) (ε : ℝ) : H :=
  MonotoneOperator.resolvent A ε⁻¹ 0

/-- Definitional unfolding of `Papers.arxiv_2606_01536.tikhonovZero`. -/
theorem tikhonovZero_def (A : H → Set H) (ε : ℝ) :
    tikhonovZero A ε = MonotoneOperator.resolvent A ε⁻¹ 0 := rfl

/-- For maximally monotone `A` on a real Hilbert space and `0 < ε`, `tikhonovZero A ε` belongs
to `zeroSet (tikhonovOp A ε)`. -/
theorem tikhonovZero_mem_zeroSet [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {ε : ℝ} (hε : 0 < ε) :
    tikhonovZero A ε ∈ MonotoneOperator.zeroSet (tikhonovOp A ε) := by
  rw [tikhonovZero_def, mem_zeroSet_tikhonovOp_iff]
  have hmem := hA.sub_resolvent_mem (inv_pos.mpr hε) 0
  rwa [inv_inv, zero_sub, smul_neg] at hmem

/-- For maximally monotone `A` on a real Hilbert space and `0 < ε`, `-(ε • tikhonovZero A ε) ∈
A (tikhonovZero A ε)`. -/
theorem neg_smul_tikhonovZero_mem [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {ε : ℝ} (hε : 0 < ε) :
    -(ε • tikhonovZero A ε) ∈ A (tikhonovZero A ε) :=
  mem_zeroSet_tikhonovOp_iff.mp (tikhonovZero_mem_zeroSet hA hε)

/-- Uniqueness of the zero of `tikhonovOp A ε` for maximally monotone `A` and `0 < ε`. -/
theorem eq_tikhonovZero_of_mem_zeroSet [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {ε : ℝ} (hε : 0 < ε) {x : H}
    (hx : x ∈ MonotoneOperator.zeroSet (tikhonovOp A ε)) :
    x = tikhonovZero A ε := by
  have h1 := isSetStronglyMonotone_tikhonovOp hA.isSetMonotone ε
    (MonotoneOperator.mem_zeroSet_iff.mp hx)
    (MonotoneOperator.mem_zeroSet_iff.mp (tikhonovZero_mem_zeroSet hA hε))
  rw [sub_self, inner_zero_right] at h1
  have hnorm : ‖x - tikhonovZero A ε‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - tikhonovZero A ε)]))

/-- For maximally monotone `A` and `γ, ε > 0`, fixed points of `resolvent (tikhonovOp A ε) γ`
coincide with `tikhonovZero A ε`. -/
theorem isFixedPt_resolvent_tikhonovOp_iff [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {x : H} :
    MonotoneOperator.resolvent (tikhonovOp A ε) γ x = x ↔ x = tikhonovZero A ε := by
  rw [(isMaximalMonotone_tikhonovOp hA hε.le).isFixedPt_resolvent_iff hγ]
  exact ⟨eq_tikhonovZero_of_mem_zeroSet hA hε, fun h ↦ h ▸ tikhonovZero_mem_zeroSet hA hε⟩

/-- Tikhonov minimal-norm bound: `‖tikhonovZero A ε‖ ≤ ‖Metric.nearestPointProj (zeroSet A) 0‖`.
-/
theorem norm_tikhonovZero_le [CompleteSpace H] {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hS : (MonotoneOperator.zeroSet A).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ‖tikhonovZero A ε‖ ≤ ‖Metric.nearestPointProj (MonotoneOperator.zeroSet A) 0‖ :=
  PaperLib.MonotoneOperator.norm_le_norm_nearestPointProj_of_neg_smul_mem hA hS hε
    (neg_smul_tikhonovZero_mem hA hε)

end TikhonovOperator

section ContractionLimsup

variable {H : Type*} [NormedAddCommGroup H]

/-- Explicit geometric bound for sequences satisfying `‖w (k + 1) - xstar‖ ≤ κ * δ +
κ * ‖w k - xstar‖` with `0 ≤ κ < 1` and `0 ≤ δ`. -/
theorem norm_sub_le_of_contraction {w : ℕ → H} {xstar : H} {κ δ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 ≤ δ)
    (hrec : ∀ k : ℕ, ‖w (k + 1) - xstar‖ ≤ κ * δ + κ * ‖w k - xstar‖) :
    ∀ k : ℕ, ‖w k - xstar‖ ≤ κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) := by
  have h1m : 0 < 1 - κ := sub_pos.mpr hκ1
  intro k
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
      exact mul_nonneg hδ (div_nonneg hκ0 h1m.le)
  | succ k ih =>
      calc ‖w (k + 1) - xstar‖
          ≤ κ * δ + κ * ‖w k - xstar‖ := hrec k
        _ ≤ κ * δ + κ * (κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ))) :=
            add_le_add_right (mul_le_mul_of_nonneg_left ih hκ0) (κ * δ)
        _ = κ ^ (k + 1) * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) := by
            have hdiv : κ + κ * (κ / (1 - κ)) = κ / (1 - κ) := by
              field_simp [h1m.ne']
              ring
            calc κ * δ + κ * (κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)))
                = κ ^ (k + 1) * ‖w 0 - xstar‖ + δ * (κ + κ * (κ / (1 - κ))) := by
                  rw [pow_succ']; ring
              _ = κ ^ (k + 1) * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) := by rw [hdiv]

/-- Boundedness above at `atTop` of `‖w k - xstar‖` under a geometric contraction recurrence. -/
theorem isBoundedUnder_norm_sub_of_contraction {w : ℕ → H} {xstar : H} {κ δ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 ≤ δ)
    (hrec : ∀ k : ℕ, ‖w (k + 1) - xstar‖ ≤ κ * δ + κ * ‖w k - xstar‖) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖w k - xstar‖) := by
  refine ⟨‖w 0 - xstar‖ + δ * (κ / (1 - κ)), Filter.eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩⟩
  have hpow : κ ^ k ≤ 1 := pow_le_one₀ hκ0 hκ1.le
  calc ‖w k - xstar‖
      ≤ κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) :=
        norm_sub_le_of_contraction hκ0 hκ1 hδ hrec k
    _ ≤ 1 * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) _
    _ = ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) := by rw [one_mul]

/-- Asymptotic `limsup` bound `limsup_{k → ∞} ‖w k - xstar‖ ≤ δ * (κ / (1 - κ))`. -/
theorem limsup_norm_sub_le_of_contraction {w : ℕ → H} {xstar : H} {κ δ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hδ : 0 ≤ δ)
    (hrec : ∀ k : ℕ, ‖w (k + 1) - xstar‖ ≤ κ * δ + κ * ‖w k - xstar‖) :
    Filter.limsup (fun k ↦ ‖w k - xstar‖) Filter.atTop ≤ δ * (κ / (1 - κ)) := by
  have hbound : ∀ k : ℕ, ‖w k - xstar‖ ≤ κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)) :=
    norm_sub_le_of_contraction hκ0 hκ1 hδ hrec
  have hlim_rhs : Filter.Tendsto
      (fun k : ℕ ↦ κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ)))
      Filter.atTop (𝓝 (δ * (κ / (1 - κ)))) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖w 0 - xstar‖
    simpa only [zero_mul, zero_add] using hpow.add_const (δ * (κ / (1 - κ)))
  have hcof : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖w k - xstar‖) :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      (Filter.Frequently.of_forall fun _ ↦ norm_nonneg _)
  have hle : Filter.limsup (fun k ↦ ‖w k - xstar‖) Filter.atTop ≤
      Filter.limsup (fun k : ℕ ↦ κ ^ k * ‖w 0 - xstar‖ + δ * (κ / (1 - κ))) Filter.atTop :=
    Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound) hcof hlim_rhs.isBoundedUnder_le
  rwa [hlim_rhs.limsup_eq] at hle

/-- Triangle-inequality `limsup` bound for `Metric.infDist (x k) S` from an auxiliary sequence
`w k` with `‖x k - w k‖ ≤ δ` (`k ≥ 1`) and `limsup ‖w k - xstar‖ ≤ B_w`. -/
theorem limsup_infDist_le_of_approx {S : Set H} {x w : ℕ → H} {xstar : H}
    {δ Bw dstar : ℝ}
    (hxw : ∀ k ≥ 1, ‖x k - w k‖ ≤ δ)
    (hw_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ ‖w k - xstar‖))
    (hw_lim : Filter.limsup (fun k ↦ ‖w k - xstar‖) Filter.atTop ≤ Bw)
    (hd : Metric.infDist xstar S ≤ dstar) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k ↦ Metric.infDist (x k) S) ∧
      Filter.limsup (fun k ↦ Metric.infDist (x k) S) Filter.atTop ≤ δ + Bw + dstar := by
  have htri : ∀ k ≥ 1, Metric.infDist (x k) S ≤ ‖w k - xstar‖ + (δ + dstar) := fun k hk ↦ by
    calc Metric.infDist (x k) S
        ≤ Metric.infDist xstar S + dist (x k) xstar := Metric.infDist_le_infDist_add_dist
      _ ≤ dstar + ‖x k - xstar‖ := by
          rw [dist_eq_norm]
          exact add_le_add_left hd ‖x k - xstar‖
      _ ≤ dstar + (‖x k - w k‖ + ‖w k - xstar‖) := by
          gcongr
          simpa only [sub_add_sub_cancel] using norm_add_le (x k - w k) (w k - xstar)
      _ ≤ dstar + (δ + ‖w k - xstar‖) := by gcongr; exact hxw k hk
      _ = ‖w k - xstar‖ + (δ + dstar) := by ring
  obtain ⟨M, hM⟩ := hw_bdd
  have hM_ev : ∀ᶠ k : ℕ in Filter.atTop, ‖w k - xstar‖ ≤ M := hM
  have hbdd_dist : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ Metric.infDist (x k) S) := by
    refine ⟨M + (δ + dstar), ?_⟩
    change ∀ᶠ k : ℕ in Filter.atTop, Metric.infDist (x k) S ≤ M + (δ + dstar)
    filter_upwards [hM_ev, Filter.eventually_ge_atTop 1] with k hkM hk1
    linarith [htri k hk1, hkM]
  have hcof_dist : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k ↦ Metric.infDist (x k) S) :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      (Filter.Frequently.of_forall fun _ ↦ Metric.infDist_nonneg)
  have hlim_le : Filter.limsup (fun k ↦ Metric.infDist (x k) S) Filter.atTop ≤
      δ + Bw + dstar := by
    rw [Filter.limsup_le_iff hcof_dist hbdd_dist]
    intro b hb
    have hlt_w : Filter.limsup (fun k ↦ ‖w k - xstar‖) Filter.atTop < b - (δ + dstar) := by
      linarith
    have hev_w : ∀ᶠ k in Filter.atTop, ‖w k - xstar‖ < b - (δ + dstar) :=
      Filter.eventually_lt_of_limsup_lt hlt_w ⟨M, hM_ev⟩
    filter_upwards [hev_w, Filter.eventually_ge_atTop 1] with k hk_w hk1
    linarith [htri k hk1]
  exact ⟨hbdd_dist, hlim_le⟩

end ContractionLimsup

end Papers.arxiv_2606_01536
